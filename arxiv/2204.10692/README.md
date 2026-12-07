# Formalization of `arXiv:2204.10692v1`: Trinomial Models Based on Cubature Method on Wiener Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni, *"Constructing Trinomial Models Based on Cubature Method on Wiener Space: Applications to Pricing Financial Derivatives"* (`arXiv:2204.10692v1`, compiled source `Nohrouzianetal.tex`), four mathematical discrepancies were identified in Section 4. Genuine-carrier counterexamples and sharp mathematical repairs for all four items are formalized under standard Lean axioms in [`ConvergenceErrata.lean`](Papers/arxiv_2204_10692/ConvergenceErrata.lean) (alongside the positive path-space and option-pricing proofs in [`ContinuousCompactness.lean`](Papers/arxiv_2204_10692/ContinuousCompactness.lean) and [`PathConvergence.lean`](Papers/arxiv_2204_10692/PathConvergence.lean)).

### 1. Missing Boundedness Condition in Definition 2 (Section 4, lines 366–372)

* **Source statement (`Nohrouzianetal.tex:368-371`)**: Weak convergence of stochastic processes `{X_n}` on `C[0, T]` is stated as holding whenever `lim_{n → ∞} ∫ v(f) dP_n(f) = ∫ v(f) dP(f)` for *any continuous function* `v : C[0, T] → ℝ`, omitting boundedness of `v`.
* **Discrepancy and counterexample**: Even on the paper's own degree-5 cubature trinomial model (`c = 3`, `S₀ = 1`, `r = 0`, `σ = 1`, `T = 1`)—and for any positive parameters `S₀, σ, T > 0`, `c ≥ 1`—the continuous unbounded functional `v(f) = exp(f(T))` (`expTerminalFunctional`) is integrable under every `n`-step trinomial path measure `P_n`, yet is non-integrable under the limiting geometric Brownian motion law `P` (`∫ v dP_n → +∞` while the right-hand Lebesgue integral does not exist in `ℝ`). Proved in `erratum_unbounded_continuous_counterexample` and `erratum_unbounded_continuous_counterexample_general`.
* **Formalization**: Weak convergence in distribution is characterized via *bounded* continuous test functions `v : C(Set.Icc 0 T, ℝ) →ᵇ ℝ` (`erratum_definition2_repaired_iff`, `tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto`).

### 2. Modulus of Continuity Formula and Fixed-`δ` Probability Substitution (Section 4.2, lines 607–617)

* **Source statements (`Nohrouzianetal.tex:609-610, 613-616`)**:
  1. The modulus of continuity on `[0, T]` is written as `g(S^n, δ) = max{e^{u_n}, e^{m_n}, e^{d_n}} δ`.
  2. From (1), for fixed `δ`, `lim_{n → ∞} P{g(S^n, δ) ≥ ε}` is equated to `lim_{n → ∞} P{max{e^{u_n}, e^{m_n}, e^{d_n}} δ ≥ ε} = P{δ ≥ ε}`, yielding `0` whenever `0 < δ < ε`.
* **Discrepancies and counterexamples**:
  1. For both the log-linear embedding `trinomialPricePath` and the piecewise-linear embedding `trinomialLinearPricePath`, `g(S^n, δ)` scales with the initial spot `S₀` and the inverse step length `n / T`. At `S₀ = 100`, `r = 0`, `σ = 1`, `T = 1`, `c = 3`, `n = 1`, `δ = 1`, and the all-up path `w = fun _ ↦ stepUp`, `g(S^1, 1) ≥ 100 (e^{u_1} - 1) > max{e^{u_1}, e^{m_1}, e^{d_1}} * 1` (`erratum_modulus_formula_counterexample_pricePath` and `erratum_modulus_formula_counterexample_linearPricePath`).
  2. Consequently, for fixed `0 < δ ≤ T` and `ε > 0`, `P_inf {g(S^n, δ) ≥ ε} ≥ P_inf {|S^n(δ) - S₀| ≥ ε}`, whose `liminf` (and hence `limsup`) as `n → ∞` is strictly positive by Portmanteau weak convergence to geometric Brownian motion (`erratum_modulus_probability_substitution_false` at `δ = 1/2 < 1 = ε` and `erratum_modulus_probability_substitution_false_general`), giving a counterexample to `lim_{n → ∞} P{g(S^n, δ) ≥ ε} = P{δ ≥ ε} = 0`.
* **Formalization**: Condition `(C₂)` (`lim_{δ ↓ 0} limsup_{n → ∞} P_inf {g(S^n, δ) ≥ ε} = 0`) holds rigorously for both `trinomialPricePath` and `trinomialLinearPricePath` via Donsker's invariance principle, path-space Slutsky bounds, and Prokhorov tightness (`erratum_condition_C2_repaired`, `tendsto_limsup_modulusOfContinuity_trinomialPricePath`, `tendsto_limsup_modulusOfContinuity_trinomialLinearPricePath`).

### 3. Sign discrepancy in the Standardized Sum Expansion (Section 4.1, Step 3, line 544)

* **Source statement (`Nohrouzianetal.tex:544`)**: Substituting the mean formula `\eqref{mu}` into the numerator of `Z_n` prints `+ n (p_u - p_d)(u - d) / 2` in place of `- n (p_u - p_d)(u - d) / 2`.
* **Discrepancy and counterexample**: When `p_u ≠ p_d` and `u ≠ d`, line 544 disagrees with both the preceding line 543 and the succeeding line 548 (which uses the correct minus sign `- n(p_u - p_d)`). At `n = 1, u = 1, d = -1, p_u = 3/4, p_d = 1/4, X_1 = 1`, the true numerator is `1/2` whereas the printed numerator evaluates to `3/2` (`erratum_standardizedSum_sign_counterexample`). Note that at the paper's symmetric probabilities `p_u = p_d = 1/(2c)`, both formulas coincide numerically because `p_u - p_d = 0`.
* **Formalization**: Replacing `+` with `-` restores exact algebraic equality across all three lines for all `n`, `u > d`, and `p_u + p_d - (p_u - p_d)² > 0` (`erratum_standardizedSum_algebra_repaired`).

### 4. Log-Price Paths `f_w` vs. Stock-Price Paths `S^n` (Section 4.1, Step 2, lines 432–463 and 479)

* **Source statement (`Nohrouzianetal.tex:432-463, 479`)**: Step 2 defines `f_w ∈ C[0, T]` with `f_w(0) = ln S₀` and increments `ln(u_0), ln(m_0), ln(d_0)`, places the discrete measure `P_n` on `{f_w}`, and then introduces the limiting GBM stock price `S(t)` (`S(0) = S₀`) and writes `S^n(t)` for the process corresponding to `P_n`.
* **Discrepancy and counterexample**: Since `ln S₀ < S₀` for every `S₀ > 0` (`erratum_logPrice_vs_price_initial`), `f_w` represents the continuous *log-price* path converging to `ln S(t)` rather than a stock-price path starting at `S₀`.
* **Formalization**: Both the exponential log-linear stock-price path `trinomialPricePath = exp ∘ trinomialLogPricePath` and the piecewise-linear stock-price path `trinomialLinearPricePath` satisfy `S^n(0) = S₀` (`erratum_pricePath_initial_repaired`) and converge weakly in `C([0, T], ℝ)` to `gbmHorizonPath` (`tendstoInDistribution_trinomialPricePath`, `tendstoInDistribution_trinomialLinearPricePath`).

## Source & Attribution

- **Title**: *Constructing Trinomial Models Based on Cubature Method on Wiener Space: Applications to Pricing Financial Derivatives*
- **Author(s)**: Hossein Nohrouzian, Anatoliy Malyarenko, Ying Ni
- **Copyright**: Copyright © 2022 Hossein Nohrouzian, Anatoliy Malyarenko, Ying Ni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10692 (`arXiv:2204.10692v1`); arXiv q-fin.MF (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the compiled LaTeX source `Nohrouzianetal.tex` (`arXiv:2204.10692v1`) strictly within `namespace Papers.arxiv_2204_10692` and re-exported from [`Papers/arxiv_2204_10692.lean`](Papers/arxiv_2204_10692/).

All mathematical definitions, constructions, propositions, theorems, convergence proofs, arbitrage characterizations, backward dynamic programming algorithms, and Section 4 formalization notes repairs in `Nohrouzianetal.tex` are formalized with zero `sorry`s. Purely empirical MATLAB floating-point evaluations in Tables 2–7 and Figures 2–7 plots are outside formal theorem-proving scope, while the exact cubature parameters of Table 1 and recombining tree structure of Figure 1, closed-form pricing formulas, `O(h²)` / `O(h³)` martingale-residual rates underlying Table 6, and rigorous limit theorems underlying Tables 2–5, 7 and Figures 2–7 are proved.

## Module Architecture

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`CubatureWiener.lean`](Papers/arxiv_2204_10692/CubatureWiener.lean) | Section 2 | Degree-5 Wiener cubature weights `(1/6, 2/3, 1/6)` and trajectories, Gaussian/Brownian moment matching up to order 5, Stratonovich cubature ODEs, one-step European/futures prices, GBM expectation bridges for `TauCeti.BlackScholes`, and Black futures analytical formulas with put--call parity. |
| [`TrinomialTree.lean`](Papers/arxiv_2204_10692/TrinomialTree.lean) | Sections 3, 4, 6 | `c`-parameterized log-increments, multiplicative factors, step weights `p_u = p_d = 1/(2c)`, `p_m = 1 - 1/c`, Proposition 1 recombination (`u₀ d₀ = m₀²`), `2n + 1` lattice node prices, `(n+1)(n+2)/2` multinomial triples summing to `3^n`, and Figure 1 node checks. |
| [`TrinomialPricing.lean`](Papers/arxiv_2204_10692/TrinomialPricing.lean) | Sections 3, 5, 6 | Finite-horizon path measures on `Fin n → Fin 3`, `c = 1` Jarrow--Rudd binomial law reduction (`map_wordUpCount_trinomialMeasure_one`, Remark 2), Black's `r = 0` tree parameters, lattice-node European prices, and risk-neutral put--call parity. |
| [`RandomWalkCLT.lean`](Papers/arxiv_2204_10692/RandomWalkCLT.lean) | Sections 4.1, 6 | Infinite product probability space `P_inf c hc`, i.i.d. centered step increments, discrete log-return moments (`eq:mu`, `eq:sigma`), 1D CLT for `Z_n`, and terminal stock-price convergence to geometric Brownian motion. |
| [`ContinuousCompactness.lean`](Papers/arxiv_2204_10692/ContinuousCompactness.lean) | Section 4 | Uniform metric on `C([0, T], ℝ)`, path distributions, bounded-continuous Portmanteau characterization, natural projections, finite-dimensional laws, Prokhorov relative compactness, and Billingsley's modulus compactness theorem. |
| [`PathEmbeddings.lean`](Papers/arxiv_2204_10692/PathEmbeddings.lean) | Sections 3, 4.1, 6 | Exact `2n + 1` terminal price cardinality, continuous piecewise-linear log-price paths `f_w` with `3^n` distinct atoms, log-linear and piecewise-linear stock price embeddings (`S^n`), GBM paths, and Black `r = 0` paths. |
| [`MartingaleMeasure.lean`](Papers/arxiv_2204_10692/MartingaleMeasure.lean) | Sections 5, 6 | Coordinate filtration `trinomialFiltration`, mutual absolute continuity, discrete martingale conditions `(M₁)` and `(M₂)`, `IsEquivalentMartingaleMeasure` equivalence, explicit `p_m`-parameterized risk-neutral calibration, and `O(h²)` / `c = 3` `O(h³)` martingale-gap asymptotics. |
| [`AmericanOption.lean`](Papers/arxiv_2204_10692/AmericanOption.lean) | Section 6.1 | Backward dynamic programming `trinomialAmericanValue`, Snell-envelope optimal-stopping equivalence (`discountedAmericanValue`), non-dividend American call coincidence with European call, strict American put early-exercise witness, and concrete benchmarks. |
| [`PathConvergence.lean`](Papers/arxiv_2204_10692/PathConvergence.lean) | Sections 4, 6 | Functional Donsker weak convergence on `C([0, T], ℝ)` for log-linear and piecewise-linear trinomial price paths (`c ≥ 1`, `c = 3`, `c = 1`, Black `r = 0`), finite-dimensional convergence `(C₁)`, and Billingsley modulus tightness `(C₂)`. |
| [`ConvergenceErrata.lean`](Papers/arxiv_2204_10692/ConvergenceErrata.lean) | Section 4 | Genuine-carrier counterexamples and sharp mathematical repairs for four discrepancies in Section 4 (see `## Formalization Notes`). |
| [`BlackScholesConvergence.lean`](Papers/arxiv_2204_10692/BlackScholesConvergence.lean) | Sections 4–6 | 1D CDF convergence `P{Z_n ≤ z} → Φ(z)`, European call/put and Black futures price convergence to Black--Scholes / Black prices, FTAP I (`IsArbitrageFreeMarket`) characterization, `O(h √h)` small-`h` risk-neutral calibration, and calibrated non-dividend American call convergence. |

## Verification

Built and checked against Lean `v4.36.0` with zero `sorry`s, passing `lake build`, `runLinter --no-build` (including axiom audit reporting standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only), and `module-system`.
