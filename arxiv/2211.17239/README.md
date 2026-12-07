# Multilevel Parareal Algorithm with Averaging for Oscillatory Problems

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `version2.tex` (`arXiv:2211.17239v4`). Each entry includes a compiling Lean counterexample on genuine Parareal, ODE flow, multilevel recurrence, or complexity instances in [`ErrataCounterexamples.lean`](Papers/arxiv_2211_17239/ErrataCounterexamples.lean) together with the amended theorem.

### 1. Two-Level Bound with Non-Exact Fine Propagator (Theorem 3.3)

- **Source location**: `version2.tex`, lines 348–351.
- **Note**: Line 348 prints `‖u(T_n) - U_n^{k+1}‖` on the left-hand side, whereas the right-hand side and the proof (lines 413–420) bound the $k$-th iterate `‖u(T_n) - U_n^k‖`. (Line 350 also writes `(ΔT₁)^{p₁(k₁+1)}` where `k₁` denotes `k`.)
- **Counterexample**: `erratum_thm_3_3_counterexample` (`affineDecay_unitFlow_eq`) uses the exact time-1 flow of $u'(t) = (\log 3)(u(t) - 1)$ (`exactStep _ x = 3 * x - 2`), coarse propagator `G _ _ = 0`, fine propagator `F = exactStep`, `u₀ = 1`, `ΔT₁ = 1`, `C₁ = 3`, `C₂ = 0`, `C₃ = 1`, `c = 0`, `p₁ = 1`, `n = 2`, `k = 0`: all hypotheses hold, while `‖u(T_2) - U_2^{0+1}‖ = 3 > 2`.
- **Amended formalization**: `thm_3_3_two_level_nonexact_binomial`, `thm_3_3_two_level_nonexact`, and `thm_3_3_two_level_nonexact_of_le` in [`TwoLevelAndRecurrence.lean`](Papers/arxiv_2211_17239/TwoLevelAndRecurrence.lean).

### 2. Uniform-Coarsening Multilevel Corollary (Corollary 3.4.1)

- **Source location**: `version2.tex`, lines 484–498 (displayed bound on lines 489–498).
- **Note**: Three typographical mismatches appear in the displayed bound:
  1. Line 489 prints `‖u(T_n) - U_n^{k+1}‖` instead of `‖u(T_n) - U_n^k‖`.
  2. Lines 491, 494, and 497 print the level-1 step size `ΔT₁` instead of the coarsest-level step size `ΔT_{L-1}`.
  3. Line 494 omits the coarse-order exponent `p_c` in `C₁ T ΔT₁ / (1 - 1/N^{p_c + 1})`, which should be `C₁ T ΔT_{L-1}^{p_c} / (1 - 1/N^{p_c + 1})`.
  In addition, the Lean formalization adds the explicit non-degeneracy guard `1 ≤ p_c ∨ 1 ≤ k` so that the geometric-series denominator `1 - (1 / N)^{k p_c + k + p_c}` is strictly positive.
- **Counterexamples**:
  - `erratum_cor_3_5_verbatim_counterexample` constructs a 3-level hierarchy (`L = 3`, `N = 2`, `ΔT₀ = 1`, `ΔT₁ = 2`, `ΔT₂ = 4`, `E₀ _ x = x`, `G 1 _ x = x`, `G 2 _ x = -x + 1`, `u₀ = 0`, `C₁ = 1/32`, `C₂ = 0`, `C₃ = 1/64`, `c = 0`, `p_c = 2`, `k = 0`) where the displayed bound evaluates to `exp(4/7) / 3 < 1` while the error at `U_2^1` is `2`.
  - `erratum_cor_3_5_step_subscript_counterexample` isolates the `ΔT₁` vs. `ΔT_{L-1}` subscript mismatch even when `U_n^k` is used (`L = 3`, `N = 2`, `ΔT₀ = 1/8`, `ΔT₁ = 1/4`, `ΔT₂ = 1/2`, `T = 1`, `C₁ = C₂ = 0`, `C₃ = 1`, `p_c = 1`, `k = 0`, yielding `1/4 < 1/2`).
- **Amended formalization**: `cor_3_5_multilevel_uniform` and `cor_3_5_multilevel_uniform_simplified` in [`MultilevelConvergence.lean`](Papers/arxiv_2211_17239/MultilevelConvergence.lean).

### 3. Level-Zero Defect Exponent in Appendix A.2 (Lemma A.5)

- **Source location**: `version2.tex`, line 1356.
- **Note**: Line 1356 writes `δ₀ = c ΔT_{L-1}^{p_c + 1} / N^{(L-1)(p_c + 1) - 1}` with the coarse accuracy order `p_c`, whereas the conclusion (`c T ΔT₀^{p₀} ...`) and the proof (line 1371, using Lemma A.8 on line 1484) require the fine accuracy order `p₀`.
- **Counterexample**: `erratum_lemma_A5_counterexample` takes `L = 2`, `N = 2`, `p_c = 1`, `p₀ = 2`, `ΔT₁ = 1/2`, `T = 1`, `c = 1`, `C₁ = C₂ = 0`, giving `c T ΔT₀^{p₀} = 1/16 < 1/4 = δ₀ A₁`.
- **Amended formalization**: `lemma_A5_delta0_product_bound` in [`MultilevelConvergence.lean`](Papers/arxiv_2211_17239/MultilevelConvergence.lean).

### 4. Summed Multilevel Bound in Appendix A.2 (Lemma A.6)

- **Source location**: `version2.tex`, lines 1390 and 1393.
- **Note**: Line 1390 omits `^{p_c}` on `ΔT_{L-1}` in the `C₁` exponential, and line 1393 drops one factor of `ΔT_{L-1}`, printing `ΔT_{L-1}^{k p_c + k + p_c}` instead of `ΔT_{L-1}^{k p_c + k + p_c + 1}` (as follows from multiplying the `ΔT_{L-1}` factor on line 1406 by `ΔT_l^{k_l p_c + k_l + p_c}`). When `k_l` varies with `l` and `k = min_l k_l`, the monotonicity step from `(ΔT_l)^{k_l p_c + k_l + p_c}` to `(ΔT_l)^{k p_c + k + p_c}` also uses `ΔT_{L-1} ≤ 1` (not needed when `k_l = k` is constant), and both versions assume `1 ≤ p_c ∨ 1 ≤ k` so the geometric-series denominator `1 - (1 / N)^{k p_c + k + p_c}` is nonzero.
- **Counterexample**: `erratum_lemma_A6_counterexample` takes `L = 2`, `N = 3`, `p_c = 1`, `k = 0`, `ΔT₁ = 2`, `T = 6`, `C₁ = C₂ = 0`, `C₃ = 1`, where the claimed bound evaluates to `9 < 12 = E₁`.
- **Amended formalization**: `lemma_A6_sum_product_bound` (general `k_l` with `ΔT_{L-1} ≤ 1`) and `lemma_A6_sum_product_bound_uniform` (constant `k`, arbitrary `ΔT_{L-1} ≥ 0`) in [`MultilevelConvergence.lean`](Papers/arxiv_2211_17239/MultilevelConvergence.lean).

### 5. Single-Level Product Bound in Appendix A.2 (Lemma A.7)

- **Source location**: `version2.tex`, line 1427.
- **Note**: Line 1427 writes `1 - 1 / N^{L - 1 - l}` instead of `1 - 1 / N^{L - l}` in the `C₂ T` geometric-series sum; the `C₂ T / N^{L - 1 - l}` term in `E_l` adds to the `L - 1 - l` terms from `∏_{j=l+1}^{L-1} A_j` to give `L - l` terms in total.
- **Counterexample**: `erratum_lemma_A7_counterexample` takes `L = 2`, `l = 1`, `N = 2`, `k₁ = 0`, `p_c = 1`, `C₁ = 0`, `C₂ = 1`, `C₃ = 1`, `ΔT₁ = 1`, `T = 2`, where `1 - 1 / N^0 = 0` yields RHS `2 < 2 exp(2) = E₁`.
- **Amended formalization**: `lemma_A7_term_product_bound` in [`MultilevelConvergence.lean`](Papers/arxiv_2211_17239/MultilevelConvergence.lean).

### 6. RSWE Serial Complexity Thresholds (Section 5.5)

- **Source location**: `version2.tex`, lines 1074 and 1076.
- **Note**:
  1. For `F = 1` on `[0, 48]` with fine step `1/2000` (`96000` fine steps), comparing two-level Parareal `(N₀ = 40, N₁ = 2400, k₁ = 2)` (`7280` serial steps) against three-level Parareal `(k₁ = 3, N₀ = N₁ = 20, N₂ = 240)`, line 1074 states that the three-level method executes fewer serial steps for `k < 28`. Under the Section 4 formula `C^3 = k₂ (N₂ + k₁ (N₁ + N₀) + N₁) + N₂` (line 694), `N₂ + k₁ (N₁ + N₀) + N₁ = 240 + 3 · 40 + 20 = 380`, so `C^3(k₂) = 380 k₂ + 240 < 7280` holds for `k₂ ≤ 18` (and fails for `k₂ ≥ 19`, whereas `k < 28` corresponds to omitting `k₁ (N₁ + N₀) = 120` and using `260 k₂ + 240`). The conclusion at the observed accuracy crossover `k₂ = 13` still holds (`5180 < 7280`).
  2. For `F = 1/100` on `[0, 45]` (`90000` fine steps; line 1076 prints `$N = 1/100$` for `$F = 1/100$`), two-level `(N₀ = 60, N₁ = 1500, k₁ = 2)` executes `twoLevelComplexity 60 1500 2 = 2 · (1500 + 60) + 1500 = 4620` serial steps rather than `4560` (which drops one `N₀ = 60` term). The three-level count `310 k₂ + 100` remains strictly below both `4560` and `4620` for all `k₂ ≤ 13`.
- **Counterexample**: `erratum_rswe_complexity_counterexample` (`19 < 28` with `threeLevelComplexity 3 19 20 20 240 = 7460 > 7280`, and `twoLevelComplexity 60 1500 2 = 4620`).
- **Amended formalization**: `rswe_F1_threeLevel_formula`, `rswe_F1_complexity_advantage`, `rswe_F001_twoLevel_steps`, and `rswe_F001_complexity_advantage` in [`ModulationBounds.lean`](Papers/arxiv_2211_17239/ModulationBounds.lean).

### 7. Spatial $C^{1,1}$ Regularity and Spectral Factor Representation (Theorems 3.2 & 3.5)

- **Source location**: `version2.tex`, lines 309–325 (Theorem 3.2), lines 556–578 and 614–635 (Theorem 3.5), and lines 1685–1748 (Appendix B, Lemma B.2).
- **Note**:
  1. *Spatial $C^{1,1}$ bounds $(M, K_1, K_2)$*: Although Theorem 3.2 (lines 311–318) lists only uniform boundedness and global spatial Lipschitzness for $N$, Appendix B's proof of the $\mathcal{O}(\varepsilon\eta)$ Lipschitz bound on $\mathcal{M}_1 = E - \bar{E}$ (lines 1685–1748) uses bounded second spatial derivatives. Boundedness and global spatial Lipschitzness alone do not imply an $\mathcal{O}(\varepsilon\eta)$ Lipschitz constant for $\mathcal{M}_1$ as $\varepsilon \to 0$: on $N(\tau, (x, y)) = (\cos \tau, \sin \tau \cdot \min(\max(x, 0), 1))$, we have $\|N\| \le 1$ and spatial Lipschitz constant $1$, yet for a fixed averaging window $\eta \ge 1$ the Lipschitz ratio of $\mathcal{M}_1$ over $[0, 1]$ remains at least $3/16$ for arbitrarily small $\varepsilon > 0$. Accordingly, `thm_3_2_two_level_averaging` ([`TwoLevelAndRecurrence.lean`](Papers/arxiv_2211_17239/TwoLevelAndRecurrence.lean)) and `thm_3_5_multilevel_with_averaging` ([`MultilevelAveraging.lean`](Papers/arxiv_2211_17239/MultilevelAveraging.lean)) explicitly assume spatial $C^{1,1}$ bounds $(M, K_1, K_2)$ on $N$.
  2. *Spectral factor $\max_{\omega_0 \le \omega}\{|\varepsilon/\omega|\kappa(\varepsilon,\eta_l,\omega)\}$*: In Theorem 3.5 (lines 572, 574, 616, 633), the function $\kappa(\varepsilon, \eta_l, \omega)$ and frequency threshold $\omega_0$ are referenced from Peddle–Haut–Wingate (2019) without an explicit definition in `version2.tex` and enter the convergence proof solely as an opaque non-negative levelwise factor. `thm_3_5_multilevel_with_averaging` abstracts this levelwise factor as `κ : ℕ → ℝ` (`0 ≤ κ j`), and `thm_3_5_multilevel_with_averaging_spectral` in [`MultilevelAveraging.lean`](Papers/arxiv_2211_17239/MultilevelAveraging.lean) specializes it directly to the finite-spectrum maximum $\max_{\omega \in \Omega,\, \omega_0 \le \omega}\{|\varepsilon/\omega|\kappa(\varepsilon,\eta_j,\omega)\}$ with a positive cutoff $0 < \omega_0$.
- **Counterexample**: `erratum_thm_3_2_lipschitz_only_M1_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2211_17239/ErrataCounterexamples.lean).
- **Formalization**: `thm_3_2_two_level_averaging` in [`TwoLevelAndRecurrence.lean`](Papers/arxiv_2211_17239/TwoLevelAndRecurrence.lean), and `thm_3_5_multilevel_with_averaging`, `thm_3_5_multilevel_with_averaging_spectral`, and `oscillatory_multilevel_averaging_witness` in [`MultilevelAveraging.lean`](Papers/arxiv_2211_17239/MultilevelAveraging.lean).

## Source & Attribution

- **Title**: *Multilevel Parareal Algorithm with Averaging for Oscillatory Problems*
- **Author(s)**: Juliane Rosemeier, Terry Haut, Beth Wingate
- **Copyright**: Copyright © 2024 Juliane Rosemeier, Terry Haut, Beth Wingate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17239 (`arXiv:2211.17239v4`); DOI: https://doi.org/10.1137/23m1547123; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2211.17239v4`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This development formalizes the analytical convergence theory, complexity optimization, and benchmark model constructions of `arXiv:2211.17239v4` inside `namespace Papers.arxiv_2211_17239` under standard Lean axioms, with zero `sorry`s:

- **Two-level and multilevel Parareal convergence (Section 3, Appendix A)**: proves all generating-function and multilevel unrolling estimates (`Lemmas A.1–A.4`), the standard two-level bound (`Theorem 3.1`), the two-level averaging theorem (`Theorem 3.2`) with explicit constants independent of $\varepsilon, \eta, \Delta T, k_1$, the repaired non-exact fine propagator estimate (`Theorem 3.3`), multilevel Parareal without averaging (`Theorem 3.4`) on finite-horizon active indices, geometric-series bounds (`Lemmas A.5–A.8`), the repaired uniform-coarsening bound (`Corollary 3.4.1`) on finite-horizon active indices, and multilevel Parareal with averaging (`Theorem 3.5`, both with abstract levelwise spectral factors and with explicit finite-spectrum maxima), plus non-vacuity witnesses on nonlinear oscillatory ODE flows.
- **Modulation error Lipschitz regularity (Appendix B)**: proves the variational-equation initial-data bound and Lipschitz continuity of $\mathcal{M}_0$ (`Lemma B.1`) and the $\mathcal{O}(\varepsilon \eta)$ Lipschitz continuity of $\mathcal{M}_1$ on $[0, 1/\varepsilon]$ and $[0, 1]$ (`Lemma B.2`).
- **Computational complexity and benchmark ODE/PDE models (Sections 4–5)**: establishes global optimality of $N_{\mathrm{opt}} = (\tilde{X} + \tilde{X}/(2L - 3))^{1/L}$ for V-cycle serial step counts, geometric $\le \tilde{X}(1 + 2/(N-1)) < 3\tilde{X}$ right-hand-side evaluation bounds, exact solutions and averaging damping bounds for the Section 5.1–5.3 scalar/three-scale ODEs, tracelessness/eigenvalue/skew-symmetry/Table 4 complexity comparisons for the Section 5.4 swinging spring, and zero-mean unit-supremum initial-height normalization and two- vs. three-level complexity comparisons for the Section 5.5 1D rotating shallow water equations (RSWE).
- **Scoped numerical boundary & formalization notes**: floating-point RK2 and pseudo-spectral solver runs reported in Tables 1–3 and Figures 6–10 are external numerical experiments outside the analytical formalization scope. Statement, arithmetic, and regularity notes for `arXiv:2211.17239v4` are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Inventory

| Source sections | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1–§2, §4, §5 | [`Defs.lean`](Papers/arxiv_2211_17239/Defs.lean) | `isOscillatoryODESol`, `isModulationSol`, `isAveragedModulationSol`, `modulationFlow`, `averagedModulationFlow`, `modErrorM0`, `modErrorM1`, `levelStep`, `twoLevelComplexity`, `threeLevelComplexity`, `vCycleStepsReal`, `optimalCoarseningFactor`, `vCycleLevelRhsEvals`, `oscScalarExact`, `threeScaleRHS`, `swingingSpringRHS`, `rsweInitHeight`, `rsweTimeDeriv` |
| §3.1, App. A.1 | [`TwoLevelAndRecurrence.lean`](Papers/arxiv_2211_17239/TwoLevelAndRecurrence.lean) | `lemma_A1_recurrence`, `lemma_A2_binomial_bound_one`, `lemma_A3_binomial_bound_two`, `lemma_A4_multilevel_induction`, `thm_3_1_standard_two_level`, `thm_3_2_two_level_averaging`, `thm_3_3_two_level_nonexact`, `oscillatory_two_level_averaging_witness`, `oscillatory_two_level_nonexact_witness` |
| §3.2, App. A.2 | [`MultilevelConvergence.lean`](Papers/arxiv_2211_17239/MultilevelConvergence.lean) | `multilevel_parareal_general_binom_le`, `thm_3_4_multilevel`, `lemma_A8_E_A_bounds`, `lemma_A7_term_product_bound`, `lemma_A5_delta0_product_bound`, `lemma_A6_sum_product_bound`, `cor_3_5_multilevel_uniform`, `cor_3_5_multilevel_uniform_simplified` |
| §3.3 | [`MultilevelAveraging.lean`](Papers/arxiv_2211_17239/MultilevelAveraging.lean) | `exactMultilevelRollout_timeDependentFlow`, `modErrorM1_timeDependentFlow_bounds`, `thm_3_5_multilevel_with_averaging`, `thm_3_5_multilevel_with_averaging_spectral`, `oscillatory_multilevel_averaging_witness` |
| App. B, §4, §5 | [`ModulationBounds.lean`](Papers/arxiv_2211_17239/ModulationBounds.lean) | `lemma_10_M0_lipschitz`, `lemma_11_M1_lipschitz_slow`, `lemma_11_M1_lipschitz_unit`, `vCycleStepsReal_optimal_le`, `vCycleLevelRhsEvals_sum_le`, `hasDerivAt_oscScalarExact`, `threeScale_modulation_equiv`, `trace_swingingSpringLinear_eq_zero`, `swingingSpring_table4`, `rswe_exists_normalized_init`, `rswe_F1_complexity_advantage`, `rswe_F001_complexity_advantage` |
| §3, §5.5, App. A.2, App. B | [`ErrataCounterexamples.lean`](Papers/arxiv_2211_17239/ErrataCounterexamples.lean) | `erratum_thm_3_3_counterexample`, `erratum_cor_3_5_verbatim_counterexample`, `erratum_cor_3_5_step_subscript_counterexample`, `erratum_lemma_A5_counterexample`, `erratum_lemma_A6_counterexample`, `erratum_lemma_A7_counterexample`, `erratum_rswe_complexity_counterexample`, `erratum_thm_3_2_lipschitz_only_M1_counterexample` |
