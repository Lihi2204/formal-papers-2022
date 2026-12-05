# Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk

Formalization in Lean 4 of Hyong-Chol O, Dae-Song Choe, and Gyong-Dok Rim, *Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk* (`arXiv:2203.05719v1`).

## Overview

This formalization covers all definitions, model equations, analytical pricing formulas, monotonicity and boundary properties, and theorems of `arXiv:2203.05719v1` under standard Lean axioms:

1. **Vasicek Short-Rate Bond (`VasicekBond.lean`)**: Formalizes the Vasicek duration factor $\bar{B}(t, T)$, convexity/drift factor $\bar{A}(t, T)$ (both closed-form and integral representation `(2.4)`), default-free zero-coupon bond price $Z(r, t; T)$ (`(2.3)`), and verification of the Vasicek backward parabolic PDE `(2.2)`.
2. **Two-Factor Structural PDE and Numeraire Reduction (`TwoFactorPDE.lean`)**: Formalizes the two-factor structural PDE operator `(2.8)` / `(3.1)` on the solvency domain $\Sigma$, the numeraire-deflated variance $\sigma_x^2(t; T)$, and the exact numeraire change-of-variables theorem `(2.12)`–`(2.15)` / `(3.4)` reducing the two-spatial-variable PDE to the time-dependent Black-Scholes PDE.
3. **Reflected Lognormal Kernel (`ReflectedLognormal.lean`)**: Constructs the method-of-images reflected lognormal expectation operator solving the absorbing-barrier Black-Scholes PDE `(3.8)`–`(3.10)` via heat-kernel convolution and establishes terminal/initial convergence for bounded measurable payoffs continuous on $(B, \infty)$.
4. **Bivariate Normal CDF Evaluations (`ReflectedBivariate.lean`)**: Proves bivariate standard normal reflection identities and evaluates the reflected lognormal expectation operator in closed form on barrier indicators and composite survival-probability payoffs (`(2.17)`, `(3.12)`, `(3.15)`).
5. **Straight Defaultable Zero-Coupon Bond (`StraightBond.lean`)**: Formalizes the survival probability $W(x, t)$ (`(2.17)`–`(2.18)`), proves $W_x(x, t) > 0$ via the Gaussian Mills ratio, proves **Theorem 1** (`(2.19)`–`(2.20)` — PDE satisfaction, strict monotonicity in firm value $V$, and bounds $R Z < C < Z$), and verifies the special cases of **Remark 2**.
6. **Puttable and Callable Bonds with Credit Risk (`BondOptions.lean`)**: Proves existence and uniqueness of the early redemption threshold $L > B$, proves **Theorem 2** (`(3.12)`–`(3.13)` — closed-form pricing formula for the embedded bond put option solving `(3.1)`–`(3.3)`), proves **Theorem 3** (`(3.15)` — closed-form pricing formula for the embedded bond call option solving `(3.1)`–`(3.2)` and `(3.14)`), and establishes the price ordering `callableBondPrice ≤ straightBondPrice ≤ puttableBondPrice` from **Remarks 4 & 6**.
7. **Equation `(2.13)` Counterexample (`ErrataCounterexample.lean`)**: Provides a concrete non-degenerate counterexample verifying the cross-variation sign discrepancy in equation `(2.13)` (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv-2203.05719.lean`](Papers/arxiv_2203_05719/): Public umbrella module re-exporting all formalization modules.
- [`Papers/arxiv-2203.05719/VasicekBond.lean`](Papers/arxiv_2203_05719/VasicekBond.lean): Vasicek zero-coupon bond `vasicekBondPrice`, coefficients `vasicekA`/`vasicekB`, and PDE proof `vasicekBondPrice_solves_pde`.
- [`Papers/arxiv-2203.05719/TwoFactorPDE.lean`](Papers/arxiv_2203_05719/TwoFactorPDE.lean): Two-factor PDE operator `twoFactorBondPDE`, numeraire variance `numeraireVolSq`, and reduction theorem `twoFactorBondPDE_numeraire_transform`.
- [`Papers/arxiv-2203.05719/ReflectedLognormal.lean`](Papers/arxiv_2203_05719/ReflectedLognormal.lean): Method-of-images operator `reflectedLognormalExpectation`, PDE proof `reflectedLognormalExpectation_pde`, and convergence `tendsto_reflectedLognormalExpectation_zero`.
- [`Papers/arxiv-2203.05719/ReflectedBivariate.lean`](Papers/arxiv_2203_05719/ReflectedBivariate.lean): Bivariate normal identities and closed-form payoff evaluations `reflectedLognormalExpectation_putBarrierPayoff` and `reflectedLognormalExpectation_callBarrierPayoff`.
- [`Papers/arxiv-2203.05719/StraightBond.lean`](Papers/arxiv_2203_05719/StraightBond.lean): Survival probability `survivalProb`, straight bond price `straightBondPrice`, `theorem1`, and `remark2_*`.
- [`Papers/arxiv-2203.05719/BondOptions.lean`](Papers/arxiv_2203_05719/BondOptions.lean): Early redemption threshold `exists_unique_earlyRedemptionThreshold`, `bondPutOptionPrice`, `theorem2`, `bondCallOptionPrice`, `theorem3`, `puttableBondPrice`, and `callableBondPrice`.
- [`Papers/arxiv-2203.05719/ErrataCounterexample.lean`](Papers/arxiv_2203_05719/ErrataCounterexample.lean): Concrete counterexample `errata_eq213_unadjusted_pde_nonzero` for equation `(2.13)`.
- `## Formalization Notes`: Summary of the cross-variation sign discrepancy in equation `(2.13)`.

## Statement Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Assumption 1, eqs. `(2.1)`–`(2.4)` | `main.tex:109-123` | `vasicekB`, `vasicekA`, `vasicekBondPrice`, `vasicekPDE`, `vasicekA_eq_neg_integral`, `vasicekBondPrice_solves_pde` |
| Assumptions 2–7, eqs. `(2.5)`–`(2.16)` | `main.tex:125-196` | `twoFactorBondPDE`, `numeraireVolSq`, `integratedVar`, `structuralDomain`, `twoFactorBondPDE_numeraire_transform` |
| Survival probability `(2.15)`–`(2.18)` | `main.tex:190-215` | `survivalProb`, `survivalProb_solves_pde`, `deriv_survivalProb_x_pos`, `survivalProb_pos`, `survivalProb_lt_one`, `tendsto_survivalProb_atTop`, `tendsto_survivalProb_terminal` |
| **Theorem 1** (`(2.19)`–`(2.20)`) | `main.tex:221-229` | `straightBondPrice`, `theorem1` |
| Remark 2 (`R = 0`, `R = 1`, `W = 0`) | `main.tex:231` | `remark2_zero_recovery`, `remark2_full_recovery`, `remark2_certain_default` |
| Assumptions 8–9, early redemption `L > B` | `main.tex:241-273` | `optionStructuralDomain`, `exists_unique_earlyRedemptionThreshold`, `straightBondPrice_lt_exercise_iff`, `bondPutOption_terminal_eq` |
| **Theorem 2** (`(3.1)`–`(3.3)`, `(3.12)`–`(3.13)`) | `main.tex:244-327` | `bondPutOptionPrice`, `bondPutOptionPrice_barrier`, `tendsto_bondPutOptionPrice_terminal`, `theorem2` |
| Remark 4 (puttable bond price) | `main.tex:329` | `puttableBondPrice`, `callableBondPrice_le_straight_le_puttable` |
| Assumption 10, **Theorem 3** (`(3.14)`–`(3.15)`) | `main.tex:337-355` | `bondCallOption_terminal_eq`, `bondCallOptionPrice`, `bondCallOptionPrice_barrier`, `tendsto_bondCallOptionPrice_terminal`, `theorem3` |
| Remark 6 (callable bond price) | `main.tex:357` | `callableBondPrice`, `callableBondPrice_le_straight_le_puttable` |

## Verification

All Lean modules compile with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Cross-Variation Sign in Equation `(2.13)`

- **Source location**: `main.tex`, Section 2.2, equation `(2.13)` (line 183).
- **Statement in preprint**:
  $$\sigma_x^2(t; T) = s_r^2 \bar{B}^2(t, T) + s_V^2 - 2\rho s_r \bar{B}(t, T) s_V.$$
- **Note**:
  Under Assumption 1 (`(2.3)`–`(2.4)`), the default-free Vasicek zero-coupon bond $Z(r, t; T) = \exp(\bar{A}(t, T) - \bar{B}(t, T) r)$ satisfies
  $$\frac{Z_r}{Z} = -\bar{B}(t, T).$$
  Substituting the numeraire transformation $C(r, V, t) = Z(r, t; T)\, u(x, t)$ with $x = V / Z(r, t; T)$ (`(2.12)`) into the two-factor PDE `(2.8)` (`main.tex`, line 148), which carries the cross-derivative term $+2\rho s_r s_V V C_{rV}$, yields
  $$C_{rV} = +x \bar{B}(t, T)\, u_{xx}.$$
  Consequently, the cross-variation term in the transformed one-dimensional Black-Scholes PDE `(2.15)` has a **plus** sign:
  $$\sigma_x^2(t; T) = s_r^2 \bar{B}^2(t, T) + s_V^2 + 2\rho s_r \bar{B}(t, T) s_V.$$
- **Formalization**:
  - `Papers.arxiv_2203_05719.twoFactorBondPDE_paperUnadjusted_residual` (`Papers/arxiv-2203.05719/TwoFactorPDE.lean`) establishes the exact nonzero residual $2\rho s_r s_V \bar{B}(t, T) Z(r, t; T) x^2 u_{xx}$ when substituting a solution of the unadjusted equation `(2.13)` into `(2.8)`.
  - `Papers.arxiv_2203_05719.errata_eq213_unadjusted_pde_nonzero` (`Papers/arxiv-2203.05719/ErrataCounterexample.lean`) provides an explicit non-degenerate counterexample at $\theta = 1, \mu = 0, s_r = 1, s_V = 1, \rho = 1/2, T = 1$, $(r, V, t) = (0, 2, 0)$ where the unadjusted formula produces a strictly positive PDE residual.
  - `Papers.arxiv_2203_05719.numeraireVolSq`, `Papers.arxiv_2203_05719.twoFactorBondPDE_numeraire_transform`, and `Papers.arxiv_2203_05719.errata_eq213_corrected_pde_zero` formalize the corrected variance and prove exact satisfaction of the two-factor PDE `(2.8)` and `(3.1)`.

### Terminal Limit Hypothesis at the Early Redemption Threshold (`Theorems 2 & 3`)

- **Formalized declarations**: `tendsto_bondPutOptionPrice_terminal`, `tendsto_bondCallOptionPrice_terminal`, `theorem2`, and `theorem3` (`Papers/arxiv_2203.05719/BondOptions.lean`).
- **Note**: The terminal limit statements as $(V', t') \to (V, T_1^-)$ include the explicit hypothesis `V' ≠ L * vasicekBondPrice θ μ s_r r T₁ T`, excluding the single exercise-threshold point $V' = L Z(r, T_1; T)$ where the payoff `putBarrierPayoff` / `callBarrierPayoff` transitions across the indicator boundary `(B, L)` / `(L, ∞)`.

## Source & Attribution

- **Title**: *Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk*
- **Author(s)**: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim
- **Copyright**: Copyright © 2022 Hyong Chol O, Dae Song Choe, Gyong-Dok Rim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05719 (`arXiv:2203.05719v1`); arXiv q-fin.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
