# Formalization of `arXiv:2204.04613v2`: On an exponential sum related to the Möbius function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Wei Zhang's paper *On an exponential sum related to the Möbius function* (`arXiv:2204.04613v2`, published in *Proc. Amer. Math. Soc.* 2023), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero external megatheorems.

## Formalization Notes

This note records minor statement adjustments and conventions adopted while formalizing Wei Zhang's *On an exponential sum related to the Möbius function* (`arXiv:2204.04613v2`, `main.tex`). All counterexamples, sharpness bounds, and formalization lemmas are proved under standard Lean axioms in `Papers/arxiv_2204_04613/Errata.lean`, `Papers/arxiv_2204_04613/MaierSankaranarayanan.lean`, and `Papers/arxiv_2204_04613/MainTheorems.lean`.

### 1. Upper threshold on $a$ in Section 2 ($a \in [1/2, 3/4]$ vs. $a \le (7 - \sqrt{33}) / 2$)

- **Location**: `main.tex` (`arXiv:2204.04613v2`), Section 2 (following Lemma 2.2).
- **Note**:
  1. In `arXiv:2204.04613v2`, Theorem 1.1 explicitly restricts $a \in [1/2, 4/7]$, where $4/7 \approx 0.5714 < a_* = (7 - \sqrt{33}) / 2 \approx 0.6277$. However, in Section 2 (`main.tex`), the final displayed majorant inequality
     $$x^{1/2 + \varepsilon} q^{1/2} + x^{1 + \varepsilon} q^{-1/2} + q^{-1/2} x^{a + \varepsilon} q^{3(1 - a)/(2 - a)} \ll x^{g(a) + \varepsilon}$$
     for $x^{1 - a} \le q \le x^a$ (with $g(a) = (8a - 7a^2) / (4 - 2a)$) is stated for $a \in [1/2, 3/4]$. Once $a$ exceeds the threshold $a_* = (7 - \sqrt{33}) / 2 \approx 0.6277$ (and in particular at $a = 3/4 \in [1/2, 3/4]$), this inequality fails: at $a = 3/4$ and $q = x^{3/4}$, the first term equals $x^{7/8 + \varepsilon}$, whereas $g(3/4) = 33/40 < 7/8$.
  2. More sharply, when the Ingham zero-density bound is integrated over $\sigma \in [1/2, a]$, the exponent $\sigma + c \cdot \bigl(\frac{3(1 - \sigma)}{2 - \sigma} - \frac{1}{2}\bigr)$ for $c = \log q / \log x \in [1 - a, a]$ is bounded by $g(a)$ for all $\sigma \in [1/2, a]$ if and only if $a \le a_* = (7 - \sqrt{33}) / 2$. For every $a \in (a_*, 2)$, there exists $\sigma \in [1/2, a)$ where this exponent strictly exceeds $g(a)$.
  3. For completeness, `Errata.lean` also records an unconditional witness at $a = 3/2$ (where `GeneralizedQuasiRiemannHypothesis (3/2)` holds and $4 - 2a = 1 > 0$, yet $g(3/2) = -15/4 < 0$, contradicting the Parseval lower bound $1 \le \max_{\alpha \in [0, 1]} |S(x, \alpha)|$), illustrating why an upper bound on $a$ is necessary.
- **Formalized witnesses (`Papers.arxiv_2204_04613`, `Errata.lean`)**:
  - `not_exists_sec2_ingham_sum_le_zhangExponent_at_three_quarters`: refutation of the Section 2 displayed majorant inequality at $a = 3/4 \in [1/2, 3/4]$.
  - `exists_sigma_ingham_exponent_gt_zhangExponent_of_gt_threshold`: sharpness of $a_* = (7 - \sqrt{33}) / 2$ for the Ingham zero-density exponent on $[1/2, a]$.
  - `not_exists_maxMoebiusExpSum_le_zhangExponent_unrestricted`: unconditional witness at $a = 3/2$ showing the necessity of an upper bound on $a$.
- **Formalization**: Using the sharp hypothesis `a ≤ zhangMaxThreshold` ($a \le (7 - \sqrt{33}) / 2$) establishes the Section 2 proof (`ingham_exponent_le_zhangExponent` in `Basic.lean`, `exists_norm_moebiusExpSum_le_of_ingham_large_den` and `theorem_1_1` in `MainTheorems.lean`). Since $4/7 < (7 - \sqrt{33}) / 2$ (`four_sevenths_lt_zhangMaxThreshold`), this covers Theorem 1.1's full stated range $a \in [1/2, 4/7]$ and the strict improvement range $1/2 < a < 4/7$ (`theorem_1_1_improvement_range`).

### 2. Low-height zero cutoff $10 \le |\gamma| \le T$ in Eq. `(1.1)`, Theorem 1.2, and Lemma 2.1

- **Location**: `main.tex` (`arXiv:2204.04613v2`), Section 1 Eq. `(1.1)` and Theorem 1.2, and Section 2 Lemma 2.1.
- **Note**:
  - **Low-height zero cutoff $10 \le |\gamma| \le T$**: The paper writes $10 \le |\gamma| \le T$ in the definition of $N(\sigma, T, \chi)$, omitting zeros in the bounded strip $|\gamma| < 10$. In the stepped-contour proof of Lemma 2.1 (and hence Theorem 1.2), all zeros with $0 \le |\gamma| \le T$ must be accounted for, so `zeroDensitySum` ($0 \le |\gamma| \le T$) is used in Lemma 2.1 and Theorem 1.2. (For Equation `(1.1)`, both `zeroDensitySum` and `zeroDensitySumFrom · · 10 ·` satisfy Ingham's bound and are proved in `exists_zeroDensitySum_ingham_eq_1_1`.)
  - **Necessity of the `+` sign in Lemma 2.1's integrand**: `Errata.lean` also records `moebiusExpSum_two_half` ($S(2, 1/2) = -2$) and `not_exists_ms_product_integrand_bound_band` / `not_exists_ms_product_integrand_bound_of_grh`, showing that the `+` sign between $T \varphi(q / d) (x / d)^{\theta + \varepsilon}$ and $(x / d)^{\sigma + \varepsilon} \sum_{\chi \bmod q/d} N(\sigma, T, \chi \chi_d)$ in Lemma 2.1 of `arXiv:2204.04613v2` is mathematically essential (if replaced by a product, the bound fails).
  - **Formalized results**: `MaierSankaranarayanan.lean` proves `exists_norm_moebiusExpSum_le_maierSankaranarayanan` (Lemma 2.1 with `zeroDensitySum` and the $q^{-1/2} x^{1 + \varepsilon}$ leading term) as well as the weakened corollary `exists_norm_moebiusExpSum_le_maierSankaranarayanan_sqrt` (with $q^{1/2} x^{1 + \varepsilon}$).

## Source & Attribution

- **Title**: *On an exponential sum related to the Möbius function*
- **Author(s)**: Wei Zhang
- **Copyright**: Copyright © 2022 Wei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.04613 (`arXiv:2204.04613v2`); Proc. Amer. Math. Soc. 2023; DOI: https://doi.org/10.1090/proc/16270
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Conditional Hypotheses

- **Explicit conjecture hypotheses**: Both main results of `arXiv:2204.04613v2` are conditional on unproved hypotheses about zeros of Dirichlet $L$-functions. Rather than introducing axioms, we pass these as canonical `Prop` hypotheses from `PaperLib`:
  - `GeneralizedQuasiRiemannHypothesis a` (`PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi`), asserting that for every modulus $l \ge 1$ and every Dirichlet character $\chi \bmod l$, $L(s, \chi) \ne 0$ whenever $\mathrm{Re}(s) > a$;
  - `DirichletCharacter.DensityHypothesis` (`PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis`), asserting that $\sum_{\chi \bmod l} N(\sigma, T, \chi) \ll_\varepsilon (l T)^{2 - 2\sigma + \varepsilon}$ uniformly for $1/2 \le \sigma \le 1$ and $T \ge 1$ (alongside the local $[1/2, a]$ variant `theorem_1_2_of_zeroDensitySum_le`).
  - Joint consistency of the standing hypotheses of Theorems 1.1 and 1.2 under `GeneralizedRiemannHypothesis` is proved in `theorem_1_1_hypotheses_of_grh` and `theorem_1_2_hypotheses_of_grh`.
- **Proved analytic prerequisites**: All external theorems cited in `arXiv:2204.04613v2` are proved unconditionally from `Mathlib` and `TauCeti` under standard Lean axioms:
  - Fixed-modulus fourth moment and Ingham's zero-density theorem for Dirichlet $L$-functions (`PaperLib.NumberTheory.LFunctions.DirichletFourthMoment`, `InghamZeroDetection`, `InghamZeroDensity`);
  - Baker–Harman's rational-approximation bound (Lemma 2.2 in `Papers.arxiv_2204_04613.BakerHarman`);
  - Maier–Sankaranarayanan's zero-density rational-approximation bound (Lemma 2.1 in `Papers.arxiv_2204_04613.MaierSankaranarayanan`).
- **Formalization notes**: Two minor adjustments relative to `arXiv:2204.04613v2` (the sharp upper threshold $a \le (7 - \sqrt{33})/2$ vs. Section 2's stated range $a \in [1/2, 3/4]$, and the inclusion of low-height zeros $0 \le |\gamma| \le T$ in `zeroDensitySum`) are documented in [Formalization Notes](#formalization-notes) with counterexamples and formalizations proved in `Papers.arxiv_2204_04613.Errata` and `MainTheorems`.

## Module Map

### Paper Modules (`Papers/arxiv_2204_04613/`)
- `Basic.lean`: canonical definitions (`moebiusExpSum`, `maxMoebiusExpSum`, `moebiusCharSum`, `zhangExponent`, `bakerHarmanExponent`, `zhangMaxThreshold`), periodicity and Parseval lower bound, Gauss-sum / Dirichlet-character decomposition (`moebiusExpSum_rat_add_eq`), finite Abel summation (`norm_sum_Icc_mul_stdExp_le`), and Remark 1 / exponent inequalities.
- `MoebiusPerron.lean`: truncated Perron inversion formula for character-twisted Möbius sums $M(x, \chi)$.
- `OscillatoryKernel.lean`: stationary-phase $L^1$ estimates for the oscillatory Mellin–exponential kernel.
- `BakerHarman.lean`: proof of Lemma 2.2 (`exists_norm_moebiusExpSum_le_bakerHarman`) and the lower bound $1/2 \le a$ from `GeneralizedQuasiRiemannHypothesis a` (`half_le_of_generalizedQuasiRiemannHypothesis`).
- `SteppedContour.lean`: Ramachandra–Hoheisel stepped-contour estimate for character-twisted Möbius sums via zero-density counts.
- `MaierSankaranarayanan.lean`: proof of Lemma 2.1 (`exists_norm_moebiusExpSum_le_maierSankaranarayanan` and `exists_norm_moebiusExpSum_le_maierSankaranarayanan_sqrt`) and general zero-density exponent / Density Hypothesis reductions.
- `MainTheorems.lean`: Dirichlet approximation at scale $x^a$, Equation `(1.1)`, Section 2 small- and large-denominator bounds, Theorem 1.1 (with sharp threshold $a \le (7 - \sqrt{33})/2$), Remark 1, Theorem 1.2, and joint hypothesis consistency under GRH.
- `Errata.lean`: genuine-carrier counterexamples and sharpness theorems for the Section 2 upper threshold on $a$ ($a \in [1/2, 3/4]$ vs. $a_* = (7 - \sqrt{33})/2$) and the essential `+` sign in Lemma 2.1.

### Supporting `PaperLib` Modules
- `PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis`: zero-density counting functions (`DirichletCharacter.zeroDensityCount`, `zeroDensitySum`, `zeroDensitySumFrom`), `DirichletCharacter.DensityHypothesis`, and `densityHypothesis_of_generalizedRiemannHypothesis`.
- `PaperLib.NumberTheory.LFunctions.DirichletReciprocal`: upper bounds for $|L(s, \chi)^{-1}|$ in zero-free strips.
- `PaperLib.NumberTheory.LFunctions.DirichletMeanValue`: mean-value theorem for Dirichlet polynomials twisted by characters modulo $q$.
- `PaperLib.NumberTheory.LFunctions.DirichletSquareKernel`, `DirichletSquareApprox`, `DirichletFourthMoment`: approximate functional equation for $L(s, \chi)^2$ and fixed-modulus fourth-moment bound (`DirichletCharacter.exists_sum_integral_norm_LFunction_fourth_le`).
- `PaperLib.NumberTheory.LFunctions.InghamContour`, `InghamDichotomy`, `InghamFamilyBounds`, `InghamZeroDetection`, `InghamZeroDensity`: Ingham's zero-detection method and zero-density theorem (`DirichletCharacter.exists_zeroDensitySum_ingham_le`, `exists_zeroDensitySumFrom_ingham_le`, `exists_zeroDensitySum_ingham_of_gqrh`).

## Correspondence with `main.tex`

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2204_04613`) | Notes |
|---|---|---|
| $S(x, \alpha)$, $\max_{\alpha \in [0, 1]} \|S(x, \alpha)\|$ (Section 1) | `moebiusExpSum`, `maxMoebiusExpSum` (`Basic.lean`) | Built on `ArithmeticFunction.moebius` and `CircleMethod.stdExp`. |
| Eq. `(1.1)` (Section 1) | `exists_zeroDensitySum_ingham_eq_1_1` (`MainTheorems.lean`) | Proved from `DirichletCharacter.exists_zeroDensitySum_ingham_of_gqrh` for both `zeroDensitySum` and `zeroDensitySumFrom · · 10 ·`. |
| Theorem 1.1 (Section 1) | `theorem_1_1`, `theorem_1_1_improvement_range` (`MainTheorems.lean`) | Proved with the sharp upper threshold `a ≤ zhangMaxThreshold` ($a_* = (7 - \sqrt{33})/2$), generalizing $a \in [1/2, 4/7]$; see `## Formalization Notes`. |
| Remark 1 (Section 1) | `remark_1` (`MainTheorems.lean`) | $g(1/2) = 3/4$ and $g(a) \le \min(1/4 + a, 4/5)$ for $1/2 \le a \le 4/7$. |
| Theorem 1.2 (Section 1) | `theorem_1_2`, `theorem_1_2_of_zeroDensitySum_le` (`MainTheorems.lean`) | Uses full zero-density sum `zeroDensitySum`; holds for all $a$ with `GeneralizedQuasiRiemannHypothesis a`. |
| Lemma 2.1 (Section 2) | `exists_norm_moebiusExpSum_le_maierSankaranarayanan`, `exists_norm_moebiusExpSum_le_maierSankaranarayanan_sqrt` (`MaierSankaranarayanan.lean`) | Proved unconditionally using `zeroDensitySum` ($0 \le |\gamma| \le T$) with $q^{-1/2}$ (and weakened $q^{1/2}$) leading term; see `## Formalization Notes`. |
| Lemma 2.2 (Section 2) | `exists_norm_moebiusExpSum_le_bakerHarman` (`BakerHarman.lean`) | Proved conditionally on `GeneralizedQuasiRiemannHypothesis a`. |
| Section 2 Dirichlet approximation & split | `exists_dirichlet_approx_rpow`, `exists_norm_moebiusExpSum_le_of_small_den`, `exists_norm_moebiusExpSum_le_of_ingham_zeroDensity`, `exists_norm_moebiusExpSum_le_of_ingham_large_den` (`MainTheorems.lean`) | Completes the Section 2 proof for $q \le x^{1-a}$ and $x^{1-a} \le q \le x^a$. |
