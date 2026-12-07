# Formalization of `arXiv:2207.09033v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wanchaloem Wunkaew, Yuqing Liu, and Kirill V. Golubnichiy, *"Using the Newton-Raphson Method with Automatic Differentiation to Numerically Solve the Implied Volatility of Stock Options via the Binomial Model"* (`arXiv:2207.09033v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all declarations isolated in `namespace Papers.arxiv_2207_09033`.

## Formalization Notes

The note below records a mathematical statement discrepancy identified in the compiled LaTeX source `main.tex` of Wanchaloem Wunkaew, Yuqing Liu, and Kirill V. Golubnichiy, *"Using the Newton-Raphson Method with Automatic Differentiation to Numerically Solve the Implied Volatility of Stock Options via the Binomial Model"* (`arXiv:2207.09033v3`, submitted 2022-07-18, updated 2025-01-27), together with compiling counterexamples and sharp amended theorems in [`ErrataCounterexamples.lean`](Papers/arxiv_2207_09033/ErrataCounterexamples.lean).

---

### 1. Linearized Risk-Neutral Up-Weight in the Binomial Model

- **Source location**: `main.tex`, Section 2.1 (*Binomial Model*), lines 173–176 (`arXiv:2207.09033v3`).
- **Note**: With multiplicative step factors $u = e^{\sigma \sqrt{\delta t}}$ and $d = e^{-\sigma \sqrt{\delta t}}$ (`main.tex`, line 158), the single-step binomial option value is stated as
  $$C = e^{-r \delta t}\left(\left(\frac{1}{2} + \frac{r \sqrt{\delta t}}{2\sigma}\right) C^+ + \left(\frac{1}{2} - \frac{r \sqrt{\delta t}}{2\sigma}\right) C^-\right),$$
  which uses the first-order linearized weight $p = \frac{1}{2} + \frac{r \sqrt{\delta t}}{2\sigma}$ (`paperLinearUpProb`) rather than the Cox--Ross--Rubinstein risk-neutral probability $p_{\mathrm{CRR}} = \frac{e^{r \delta t} - d}{u - d}$ (`crrUpProb`):
  1. **Out-of-range probability**: When $r \sqrt{\delta t} > \sigma > 0$, $p > 1$, so $p \notin [0, 1]$.
  2. **Failure of the risk-neutral martingale property**: Even when $p \in (0, 1)$ (for instance at $r = 0$, where $p = 1/2$), the discounted expected stock price is $e^{-r \delta t}(p S_0 u + (1 - p) S_0 d) = S_0 \cosh(\sigma \sqrt{\delta t}) > S_0$ for $\sigma > 0, \delta t > 0$, so the discounted stock process is not a martingale and the resulting option price strictly exceeds the arbitrage-free CRR option price at $r = 0$.
  3. **Mismatch in continuous-time limit**: As $n \to \infty$ at $r = 0$, $p = 1/2$ remains fixed instead of approaching $\frac{1}{2} - \frac{1}{4}\sigma\sqrt{\delta t}$. Consequently, the upper-tail sum converges to $\Phi\bigl(\frac{\ln(S_0/K)}{\sigma \sqrt{T}}\bigr)$ rather than $\Phi(d_-)$, and the call price converges to $S_0 \Phi\bigl(\frac{\ln(S_0/K) + \sigma^2 T}{\sigma \sqrt{T}}\bigr) - K \Phi\bigl(\frac{\ln(S_0/K)}{\sigma \sqrt{T}}\bigr)$ (`paperLinearCallLimit`), which strictly exceeds the zero-rate Black--Scholes call price.
- **Compiling Lean counterexamples** (`Papers.arxiv_2207_09033`):
  - `erratum_paperLinearUpProb_gt_one`: at $r = 1/2$, $\sigma = 1/5$, $T = 1$, $n = 1$ ($\delta t = 1$), `paperLinearUpProb (1 / 2) (1 / 5) 1 = 7 / 4 ∉ Set.Icc 0 1`.
  - `erratum_paperLinearUpProb_not_martingale`: at $S_0 = 100$, $r = 0$, $T = 1$, $\sigma = 1/5$, $n = 1$, `paperLinearUpProb 0 (1 / 5) 1 = 1 / 2 ∈ Set.Ioo 0 1`, yet the discounted expected stock price equals $50(e^{1/5} + e^{-1/5}) \neq 100$, and `paperBinomCallPrice 1 100 100 0 1 (1 / 5) ≠ crrBinomCallPrice 1 100 100 0 1 (1 / 5)`.
  - `erratum_paperLinearTail_limit_ne_cdf_dMinus`: at $S_0 = K = 100$, $r = 0$, $T = 1$, $\sigma = 1/5$, for every odd step count $n = 2k + 1$, the linearized upper-tail sum equals $1/2$ identically, converging as $k \to \infty$ to $1/2 \neq \Phi(-1/10) = \text{cdf}(\mathcal{N}(0, 1))(d_-)$ (`cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1)`).
- **Formalized statement**: `repaired_crrUpProb_martingale_and_prob` (and `tendsto_crrBinomCallPrice` in [`BinomialConvergence.lean`](Papers/arxiv_2207_09033/BinomialConvergence.lean)), using `crrUpProb r σ (T / n)` under $|r| \sqrt{T / n} < \sigma$.

### Additional Retained Formula-Discrepancy Checks (Not in `arXiv:2207.09033v3`)

[`ErrataCounterexamples.lean`](Papers/arxiv_2207_09033/ErrataCounterexamples.lean) also retains `misprintedPaperD1`, `misprintedPaperD2`, `misprintedPaperA1`, `misprintedPaperA2`, their counterexamples (`erratum_misprintedPaperD2_ne_dMinus`, `erratum_misprintedPaperD1_ne_dPlus`, `erratum_misprintedBinomialWeights_not_prob`, `erratum_misprintedA1A2_ne_callPrice`, `erratum_misprintedCutoff_misses_itm`), and the repaired theorems (`repaired_dMinus_eq_dPlus_sub`, `repaired_crrBinomCallPrice_two_tail_formula`). These correspond to formulas from an earlier preprint version that were removed in `arXiv:2207.09033v3` `main.tex`.

## Source & Attribution

- **Title**: *Using the Newton-Raphson Method with Automatic Differentiation to Numerically Solve the Implied Volatility of Stock Options via the Binomial Model*
- **Author(s)**: Wanchaloem Wunkaew, Yuqing Liu, Kirill V. Golubnichiy
- **Copyright**: Copyright © 2022 Wanchaloem Wunkaew, Yuqing Liu, Kirill V. Golubnichiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09033 (`arXiv:2207.09033v3`); arXiv math.NA (submitted 2022-07-18, updated 2025-01-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Truthful Boundaries

- **Axiomatic basis**: All theorems in `Papers.arxiv_2207_09033` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.
- **Deductive mathematics formalized**:
  - Continuous-time Black--Scholes call/put pricing, analytical Greeks (`Δ`, `Γ`, `ν`, `Θ`), the Black--Scholes PDE (both general rate `r` and zero-rate `r = 0`), the Itô infinitesimal expected option increment rate and volatility-spread sign criterion, and existence and uniqueness of Black--Scholes implied volatility.
  - Multi-step Cox--Ross--Rubinstein (CRR) and linearized-probability binomial lattices (`N`-layer and the paper's 10-layer specialization), equivalence with discrete-time martingale value processes, in-the-money threshold two-tail decomposition, and zero-rate implied volatility underestimation.
  - Forward-mode automatic differentiation over `DualNumber ℝ` (`TrivSqZeroExt ℝ ℝ`), compositional chain rules (`IsDualDeriv`), directional kink derivatives, and exact volatility differentiation of multi-step binomial option prices.
  - Weak convergence of the standardized binomial model to the standard normal distribution via characteristic functions, convergence of the CRR model to Black--Scholes, and the continuous-time limit and zero-rate bias of the paper's linearized binomial model.
  - 1D forward-mode AD Newton--Raphson root-finding, local quadratic and Q-superlinear convergence of the 10-layer implied volatility solver (`x₀ = 0.2`, tolerance `10⁻⁵`, max iterations `100`), non-existence of real/arbitrage-free roots on out-of-range or below-intrinsic quotes, volatility reflection symmetry, and negative Newton iterates from positive initial guesses.
  - Compiling counterexamples and sharp amended theorems for the linearized-probability discrepancy in Section 2.1 (*Binomial Model*), plus additional formula-discrepancy checks in [`ErrataCounterexamples.lean`](Papers/arxiv_2207_09033/ErrataCounterexamples.lean) (see `## Formalization Notes`).
- **Scoped observational/future items**: Empirical numerical experiments on simulated Geometric Brownian Motion paths (Figures 1–3) and 38,270 historical US market option quotes (2017–2018 and 2020–2021, Figures 4–5) are empirical data studies rather than deductive proofs; their mathematical mechanisms (benchmark price mismatch, missing roots, negative Newton steps from `x₀ = 0.2`, and 90-day convergence) are captured by concrete formal witnesses in [`NumericalFindings.lean`](Papers/arxiv_2207_09033/NumericalFindings.lean). Prospective extensions to American options mentioned in the conclusion are outside the deductive scope of the paper.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2207.09033.lean`](Papers/arxiv_2207_09033/) | All sections | Root export importing all eight paper submodules |
| [`BlackScholes.lean`](Papers/arxiv_2207_09033/BlackScholes.lean) | Section 1 (*Introduction*), Section 2.2 | `callPrice_pde_maturity`, `callPrice_pde_maturity_zero_rate`, `callPrice_pde_calendar_zero_rate`, `geometricBrownianMotion_ito_decomp`, `isItoProcess_geometricBrownianMotion`, `bsExpectedIncrementRate`, `callValue_zero_rate_ito_decomp`, `bsExpectedIncrementRate_pos_iff`, `existsUnique_callPrice_impliedVol` |
| [`BinomialModel.lean`](Papers/arxiv_2207_09033/BinomialModel.lean) | Section 2.1, Section 2.2, Section 3.1, Sections 4–5 | `binomUp`, `binomDown`, `crrUpProb`, `paperLinearUpProb`, `latticeBackwardPrice`, `crrBinomCallPrice`, `paperBinomCallPrice`, `paperTenLayerCallPrice`, `crrCallPrice_eq_sub_tails`, `crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate`, `paperImpliedVol_lt_crrImpliedVol` |
| [`CrrImpliedVolatility.lean`](Papers/arxiv_2207_09033/CrrImpliedVolatility.lean) | Sections 2.1, 3.1, 3.3, 4 | `crrStepCallValue`, `crrSecantEval`, `monoOn_crrBinomCallPrice_vol`, `strictMonoOn_crrBinomCallPrice_vol_of_threshold_support`, `tendsto_crrBinomCallPrice_vol_atTop`, `tendsto_crrBinomCallPrice_vol_nhdsWithin_threshold`, `existsUnique_crrBinomImpliedVol`, `exists_r_pos_tenLayer_non_monotone` |
| [`AutomaticDifferentiation.lean`](Papers/arxiv_2207_09033/AutomaticDifferentiation.lean) | Section 2.1, Section 2.3.2, Section 3.1 | `dualConst`, `dualVar`, `dualInv`, `dualDiv`, `dualExp`, `dualSqrt`, `dualLog`, `dualMaxZero`, `dualCallPayoff`, `IsDualDeriv`, `adLatticeBackwardPrice`, `isDualDeriv_adCrrBinomCallPrice`, `isDualDeriv_adPaperBinomCallPrice` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2207_09033/ErrataCounterexamples.lean) | Section 2.1 (plus additional formula checks) | Counterexamples and repairs for the linearized probability (`erratum_paperLinearUpProb_gt_one`, `erratum_paperLinearUpProb_not_martingale`, `erratum_paperLinearTail_limit_ne_cdf_dMinus`), plus retained checks for `d₁`/`d₂` (`erratum_misprintedPaperD2_ne_dMinus`, `erratum_misprintedPaperD1_ne_dPlus`) and `A₁`/`A₂` (`erratum_misprintedBinomialWeights_not_prob`, `erratum_misprintedA1A2_ne_callPrice`, `erratum_misprintedCutoff_misses_itm`) |
| [`BinomialConvergence.lean`](Papers/arxiv_2207_09033/BinomialConvergence.lean) | Section 2.2, Sections 4–5 | `standardizedBinomialMap`, `tendstoInDistribution_standardizedBinomialMap`, `tendsto_crrBondTail`, `tendsto_crrStockTail`, `tendsto_crrBinomCallPrice`, `paperLinearCallLimit`, `tendsto_paperBinomCallPrice`, `blackScholesCall_lt_paperLinearCallLimit_zero_rate` |
| [`NewtonImpliedVolatility.lean`](Papers/arxiv_2207_09033/NewtonImpliedVolatility.lean) | Section 2.3.1, Section 3.1 | `adNewtonStep`, `adNewtonIter`, `adNewtonIter_eq_newtonIter`, `paperDefaultInitVol`, `paperDefaultTolerance`, `paperDefaultMaxIter`, `paperStoppingCriterion`, `paperTenLayerNewtonIter`, `existsUnique_paperTenLayerImpliedVol_zero_rate`, `tendsto_paperTenLayerNewtonIter`, `convergesQSuperlinearlyTo_paperTenLayerNewtonIter`, `tendsto_crrAdNewtonIter`, `eventually_paperStoppingCriterion` |
| [`NumericalFindings.lean`](Papers/arxiv_2207_09033/NumericalFindings.lean) | Sections 3.2–3.3, Sections 4–5 | `paperTenLayerCallPrice_100_100_0_1_ne_blackScholes`, `no_real_root_paperTenLayerCallPrice_of_lt_intrinsic`, `no_arbitrageFree_crr_root_of_lt_intrinsic`, `no_arbitrageFree_crr_root_of_ge_spot`, `exists_valid_bsCall_with_distinct_tenLayer_impliedVol`, `paperTenLayerCallPrice_neg_vol`, `paperTenLayerNewtonStep_zero_rate_pos_of_arbitrageFree`, `exists_positive_init_crr_newton_negative_step`, `exists_positive_init_tenLayer_newton_negative_step`, `exists_nontrivial_tenLayer_newton_convergence_witness` |
