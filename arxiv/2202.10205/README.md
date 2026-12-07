# Partial Dyck Paths with Air Pockets (`arXiv:2202.10205v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of Helmut Prodinger, *Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v2`). Sections 1–3 (including both numbered theorems) hold exactly as stated. Three statement discrepancies occur in Section 4 (*Skew Dyck paths with air pockets*).

### 1. Bivariate equation for the bottom layer $C(u)$ (Section 4, `main.tex` line 578)

- **Compiled statement**: From the level recursions (`main.tex` lines 570–572)
  $$a_0 = 1, \quad a_{k+1} = z a_k + z b_k, \qquad b_k = z \sum_{j > k} (a_j + c_j), \qquad c_k = z b_{k+1} + z c_{k+1},$$
  `main.tex` line 578 writes the bivariate functional equation $C(u) = z u B(u) + z u C(u)$ (and subsequently uses $A(u) - C(u) = \frac{1}{1 - z u}$ on line 596).
- **Note**: Summing $c_k = z b_{k+1} + z c_{k+1}$ against $u^k$ shifts the index downward rather than upward, giving
  $$u C(u) = z (B(u) - b_0) + z (C(u) - c_0),$$
  i.e. $C(u) = \frac{z}{u}(B(u) - b_0 + C(u) - c_0)$. Because $c_0(z)$ is nonzero (starting at $z^4$), both $C(u) = z u B(u) + z u C(u)$ and $(1 - z u)(A(u) - C(u)) = 1$ fail for the Section 4 model.
- **Counterexample in Lean**:
  - `Papers.arxiv_2202_10205.skewBotWitnessFourZero` constructs the 4-step path `[.up, .up, .downBlack 1, .downRed]` in `SkewAirPocketDyckPath 4 0` landing in the bottom layer (`InSkewBotLayer`), and `skewBotCount_four_zero` proves `skewBotCount 4 0 = 1`.
  - `Papers.arxiv_2202_10205.skewBivarC_ne_paper_eq` proves that over every nontrivial semiring `R`, `skewBivarC R ≠ C X * X * skewBivarB R + C X * X * skewBivarC R` (evaluating `[u^0][z^4]` gives `1 ≠ 0`).
  - `Papers.arxiv_2202_10205.skewBivarA_sub_skewBivarC_ne_inv` proves that over every nontrivial commutative ring `R`, `(1 - C X * X) * (skewBivarA R - skewBivarC R) ≠ 1` (evaluating `[u^0][z^4]` gives `-1 ≠ 0`).
- **Amended result in Lean**:
  - `Papers.arxiv_2202_10205.X_mul_skewBivarC` proves the exact bottom-layer bivariate equation $u C(u) = z (B(u) - b_0) + z (C(u) - c_0)$, and `skewBivarB_cubic_kernel_eq` / `skewBivar_cubic_kernel_factorization` derive the resulting cubic bivariate kernel and its factorization via `skewKernelRoot`.

### 2. Closed-form level-$k$ generating function and $k = 0$ expansion (Section 4, `main.tex` lines 607–616)

- **Compiled statement**: Following line 578, `main.tex` lines 611 and 616 state that the generating function of skew Dyck paths with air pockets ending at level $k$ is
  $$[u^k](A(u) + B(u) + C(u)) = \frac{z^k s_2^{k+1}(1 - z^2 - z s_2)}{1 - z s_2}$$
  with $s_2 = \frac{-2 z^2 + z + 1 - \sqrt{4 z^4 - 4 z^3 - 3 z^2 - 2 z + 1}}{2 z}$, and that for $k = 0$ this yields
  $$1 + z^2 + z^3 + 3 z^4 + 7 z^5 + 17 z^6 + 45 z^7 + 119 z^8 + 323 z^9 + 893 z^{10} + 2497 z^{11} + \cdots.$$
- **Note**: For the Section 4 model (Figure 4 and lines 570–572), the exact count of 5-step skew Dyck paths with air pockets returning to height $0$ is `5`, not `7`, and the level-$0$ expansion begins
  $$1 + z^2 + z^3 + 3 z^4 + 5 z^5 + 13 z^6 + 26 z^7 + 64 z^8 + 143 z^9 + 347 z^{10} + 818 z^{11} + \cdots.$$
- **Counterexample in Lean**:
  - `Papers.arxiv_2202_10205.card_skewAirPocketDyckPath_five_zero` proves `Fintype.card (SkewAirPocketDyckPath 5 0) = 5`, while `coeff_five_paperSkewFormulaSeries_zero` proves `PowerSeries.coeff 5 (paperSkewFormulaSeries ℚ 0) = 7`.
  - `Papers.arxiv_2202_10205.coeff_five_skewAirPocketSeries_zero_ne_seven` and `skewAirPocketSeries_zero_ne_paperSkewFormulaSeries_zero` prove `PowerSeries.coeff 5 (skewAirPocketSeries ℚ 0) ≠ 7` and `skewAirPocketSeries ℚ 0 ≠ paperSkewFormulaSeries ℚ 0`.
- **Amended result and upward-shifted verification in Lean**:
  - Let $w(z) = \mathrm{skewKernelRoot}\ R \in R[\![z]\!]$ be the unique formal power series solution to the cubic equation
    $$1 - (1 + z) w + z(1 + z + z^2 - 2 z^3) w^2 - z^3 (1 - z) w^3 = 0$$
    (`skewKernelRoot_cubic`, `eq_skewKernelRoot_of_cubic`).
  - `skewTopSeries_eq_pow`, `skewMidSeries_eq_pow_mul_sub`, `skewBotSeries_eq_pow_mul_factor`, `skewAirPocketSeries_eq_closed`, and `coe_skewAirPocketSeries_eq_div` prove for every $k \ge 0$:
    $$a_k(z) = z^k w(z)^k, \quad b_k(z) = z^k w(z)^k (w(z) - 1), \quad c_k(z) = \frac{z^{k+2} w(z)^{k+1} (w(z) - 1)}{1 - z^2 w(z)},$$
    $$a_k(z) + b_k(z) + c_k(z) = \frac{z^k w(z)^{k+1} (1 - z^2)}{1 - z^2 w(z)}.$$
  - `trunc_twelve_skewAirPocketSeries_zero` proves the exact degree-12 expansion at $k = 0$.
  - Separately, `Papers.arxiv_2202_10205.SkewUpwardModel` verifies that all displayed identities in `main.tex` lines 582–616 (including `upwardSkew_sum_eq_paperSkewFormulaSeries` and `trunc_twelve_paperSkewFormulaSeries_zero`) hold verbatim for the upward-shifted three-layer system $a_0 = 1$, $a_{k+1} = z(a_k + b_k)$, $b_k = z \sum_{j > k}(a_j + c_j)$, $c_0 = 0$, $c_{k+1} = z(b_k + c_k)$ corresponding to line 578.

### 3. Missing leading factor $z$ in the Section 4 quadratic kernel factorization (`main.tex` line 591)

- **Compiled statement**: `main.tex` line 591 writes
  $$z u^2 + 2 z^2 u - z u - u + 1 = (u - s_1)(u - s_2)$$
  with $s_1 = 1 / (z s_2)$.
- **Note**: Comparing coefficients of $u^2$ (or constant terms, since $s_1 s_2 = 1 / z$), the right-hand side is monic in $u$ whereas the left-hand side has leading coefficient $z$; the identity requires an explicit factor of $z$: $z u^2 + 2 z^2 u - z u - u + 1 = z(u - s_1)(u - s_2)$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2202_10205.paperSkew_monic_factor_ne_kernel` proves over every characteristic-zero field `K` that `(u - s₁)(u - s₂) ≠ z u^2 + 2 z^2 u - z u - u + 1` in `LaurentSeries (K⸨X⸩)`.
  - `Papers.arxiv_2202_10205.paperSkewLaurent_bivariate_kernel_factorization` proves the exact factorization with leading factor `z`.

## Source & Attribution

- **Title**: *Partial Dyck paths with Air Pockets*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2022 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10205 (`arXiv:2202.10205v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of Helmut Prodinger's *Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or conditional hypotheses. All paper declarations live inside `namespace Papers.arxiv_2202_10205` and are built on Mathlib's `PowerSeries` / `LaurentSeries` and the shared `Combinatorics.DyckPath` and `PowerSeries.posSqrt` carriers.

All definitions, combinatorial bijections, bivariate kernel-method derivations, and both numbered theorems (Sections 1–3) are formalized as stated in `arXiv:2202.10205v1`. In Section 4 (*Skew Dyck paths with air pockets*), the combinatorial model (Figures 3–4) and state-transition recursions for $a_k, b_k, c_k$ are formalized faithfully, while the subsequent bivariate equation $C(u) = z u B(u) + z u C(u)$ and resulting closed-form series expansion in `arXiv:2202.10205v1` contain mathematical discrepancies documented with compiling counterexamples and repaired cubic-kernel closed forms in `## Formalization Notes`. For completeness, `SkewUpwardModel.lean` also verifies that the printed Section 4 algebraic derivation holds verbatim for the upward-shifted three-layer system.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2202_10205.lean`](Papers/arxiv_2202_10205/) | Root export module re-exporting all seven submodules. |
| [`Defs.lean`](Papers/arxiv_2202_10205/Defs.lean) | Left-to-right and right-to-left partial air-pocket Dyck path models (`AirPocketDyckPath`, `RtlAirPocketDyckPath`), maximal down-run compression equivalence to `Combinatorics.DyckPath`, state-layer partitions, 2-step total bijection, level-`0` reversal bijection, generating series, and state-transition recursions (Sections 1–3). |
| [`SkewDefs.lean`](Papers/arxiv_2202_10205/SkewDefs.lean) | Ordinary skew Dyck paths (`SkewDyckPath`) and skew Dyck paths with air pockets (`SkewAirPocketDyckPath`), maximal black-down-run compression bijection, three-layer partition, generating series, Section 4 state-transition recursions, and exact initial level-`0` counts `n = 0..6` (Section 4). |
| [`QuadraticKernel.lean`](Papers/arxiv_2202_10205/QuadraticKernel.lean) | Formal power series and Laurent series kernel roots: Sections 2–3 quadratic root `airPocketRootSub` ($s_2$) and Laurent roots `airPocketLaurentRootAdd` ($s_1$) / `airPocketLaurentRootSub` ($s_2$) with OEIS A004148 coefficients; repaired Section 4 cubic root `skewKernelRoot` ($w$); and upward-shifted Section 4 quadratic root `paperSkewRootSub` and series `paperSkewFormulaSeries`. |
| [`LeftToRight.lean`](Papers/arxiv_2202_10205/LeftToRight.lean) | Section 2 bivariate functional and kernel equations, bad-factor cancellation, closed-form generating series $f_k = z^k s_2^k$, $g_k = z^k(s_2^{k+1} - s_2^k)$, and $f_k + g_k = z^k s_2^{k+1}$ (Theorem 1), total generating series $\mathrm{TOTAL}(z) = z^{-2} g_0(z)$, and degree-`12` OEIS A004148 expansion. |
| [`RightToLeft.lean`](Papers/arxiv_2202_10205/RightToLeft.lean) | Section 3 bivariate functional and reverse-kernel equations, bad-factor cancellation, closed-form generating series $1 + b_0 = s_2$ and $b_k = \frac{s_2 - 1}{z} s_2^{k-1}$ for $k \ge 1$ (Theorem 2), level-`0` reversal symmetry, 1-or-2-step reachability, and non-summability of $\sum_{k \ge 0} b_k$ in the coefficientwise product topology. |
| [`SkewAirPockets.lean`](Papers/arxiv_2202_10205/SkewAirPockets.lean) | Repaired Section 4 bivariate equations, cubic kernel factorization, closed-form generating series for $a_k, b_k, c_k, a_k + b_k + c_k$ in terms of `skewKernelRoot`, exact level-`0` expansion for $0 \le n \le 11$ ($1 + z^2 + z^3 + 3z^4 + 5z^5 + 13z^6 + 26z^7 + 64z^8 + 143z^9 + 347z^{10} + 818z^{11}$), and compiling counterexamples to the Section 4 discrepancies. |
| [`SkewUpwardModel.lean`](Papers/arxiv_2202_10205/SkewUpwardModel.lean) | Algebraic verification of the upward-shifted three-layer system corresponding to $C(u) = z u B(u) + z u C(u)$, confirming all printed Section 4 rational identities and the degree-`12` expansion $1 + z^2 + z^3 + 3z^4 + 7z^5 + 17z^6 + 45z^7 + 119z^8 + 323z^9 + 893z^{10} + 2497z^{11}$. |

## Main Results

- **Section 2 (Left-to-right partial Dyck paths with air pockets, Theorem 1)**:
  - `upperAirPocketSeries_eq_pow`, `lowerAirPocketSeries_eq_pow_sub`, `partialAirPocketSeries_eq_pow`, and Laurent counterparts `coe_upperAirPocketSeries_eq`, `coe_lowerAirPocketSeries_eq`, `coe_partialAirPocketSeries_eq`.
  - `ltrBivarF_kernel_eq`, `ltrLaurentBivarF_eq_div_factored`, `ltrLaurentBivarF_eq_div_canceled`, `coe_ltrSumF_eq_one_div`, `ltrLaurentBivarF_eq_partial_fraction`.
  - `coe_totalAirPocketSeries_eq_div`, `coe_totalAirPocketSeries_eq_lowerZero_div`, `trunc_twelve_upperAirPocketSeries_zero_add_lower`.
- **Section 3 (Right-to-left model, Theorem 2)**:
  - `one_add_rtlBottomSeries_zero`, `rtlPartialAirPocketSeries_zero_eq_airPocketRootSub`, `rtlPartialAirPocketSeries_zero_eq_ltr`, `X_mul_rtlBottomSeries_of_pos`, `coe_rtlBottomSeries_of_pos`, `coe_rtlPartialAirPocketSeries_of_pos`.
  - `rtlBivarB_kernel_eq`, `rtlLaurentBivarB_eq_factored`, `rtlLaurentBivarB_eq_canceled`, `rtlLaurentBivarB_eq_closed_s1`, `rtlLaurentBivarB_eq_closed_s1_s2`, `rtlLaurentBivarB_eq_closed_s2`.
  - `exists_rtlAirPocketDyckPath_one_or_two`, `infinite_sigma_rtlAirPocketDyckPath_one`, `infinite_sigma_rtlAirPocketDyckPath_two`, `not_summable_rtlBottomSeries`, `not_summable_rtlBottomSeries_rat`.
- **Section 4 (Skew Dyck paths with air pockets, repaired cubic-kernel model & upward-shifted verification)**:
  - `skewDyckCompressEquiv`, `skewTopSeries_zero`, `skewTopSeries_succ`, `coeff_succ_skewMidSeries`, `skewBotSeries_eq`.
  - `skewTopSeries_eq_pow`, `skewMidSeries_eq_pow_mul_sub`, `skewBotSeries_eq_pow_mul_factor`, `skewAirPocketSeries_eq_closed`, `coe_skewAirPocketSeries_eq_div`, `skewBivarB_cubic_kernel_eq`, `skewBivar_cubic_kernel_factorization`, `trunc_twelve_skewAirPocketSeries_zero`.
  - `upwardLaurentBivarA_eq_rational`, `upwardLaurentBivarB_eq_rational`, `upwardLaurentBivarC_eq_rational`, `coe_upwardSkewSumA_eq`, `coe_upwardSkewSumC_eq`, `upwardLaurentBivar_sum_eq`, `upwardSkew_sum_eq_paperSkewFormulaSeries`, `trunc_twelve_paperSkewFormulaSeries_zero`.

## Verification

Build and check under standard Lean axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2202_10205'
```
