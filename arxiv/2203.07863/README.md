# An asymptotic approximation for the Riemann zeta function revisited

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of R. B. Paris, *"An asymptotic approximation for the
Riemann zeta function revisited"* (`arXiv:2203.07863v2`).

## Source & Attribution

- **Title**: *An asymptotic approximation for the Riemann zeta function revisited*
- **Author(s)**: R B Paris
- **Copyright**: Copyright © 2022 R B Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07863 (`arXiv:2203.07863v2`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying formalization notes below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Every formalizable result in `main.tex` (`arXiv:2203.07863v2`) is
formalized inside `namespace Papers.arxiv_2203_07863` with zero `sorry`s, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and no custom axioms or external pillar
hypotheses:

- **Exact uniform-expansion remainders**: As noted in Section 2 (`main.tex`, line 139), the source
  paper leaves the combined remainder $\hat{R}_m$ unanalysed without an asymptotic error bound.
  Accordingly, `temmeGammaRemainder`, `hatRemainder26`, and `hatRemainder28` are defined as the
  exact algebraic residuals of `(2.4)`, `(2.6)`, and `(2.8)`—with `hatRemainder28` related to
  `hatRemainder26` by the exact $(\pi / i)^m \omega^{-2}$ rescaling (`(π / I)^m * ω^{-2}`) when
  passing from `(2.6)` to `(2.8)`—yielding unconditional identities `hardyZ_eq_two_six` and
  `hardyZ_eq_two_eight` for every truncation order `m ≥ 1` and `t : ℝ`. Absolute convergence of
  both infinite series (`summable_norm_modifiedErfc_term`,
  `summable_norm_temmeGammaRemainder_term`) and the uniform `O(1)` bound on the reciprocal-Gamma
  Stirling remainder (`isBigO_recipGammaStirlingRemainder`) are proved unconditionally; an
  asymptotic `O(1)` bound on `temmeGammaRemainder` / $\hat{R}_m$ is not claimed or proved.
- **Section 4 numerical tables**: Tables 1 and 2 (`t = 2600` and `t = 200000`) are represented via
  exact cutoff proofs (`cutOffN_2600 = 20`, `cutOffN_200000 = 178`), definitions of the truncated
  sums (`truncatedMainSum`, `correctionApprox`, `hardyZApprox`), reflection splitting, and decay
  scaling laws (`decay_scale_eq`, `norm_term_isEquivalent_of_sector`,
  `norm_cpow_neg_critS_mul_exp_neg_sq_le`), rather than decimal floating-point evaluations.

## Module Organization & Paper Mapping

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2203_07863.lean](Papers/arxiv_2203_07863/) | Top-level entry module (`arXiv:2203.07863v2`) | Publicly re-exports all four paper modules |
| [Papers/arxiv_2203_07863/TemmeAsymptotics.lean](Papers/arxiv_2203_07863/TemmeAsymptotics.lean) | §1 `(1.2)`, §2 `(2.2)`, `(2.2a)`, `(2.5)`, `(2.7)`, `(2.9)`, line 134, §5 `ω/π` | `cutOffN`, `critS`, `shapeParam`, `omega`, `lambdaParam`, `muParam`, `temmeEta`, `half_sq_temmeEta`, `hasDerivAt_temmeEta_one`, `exp_neg_half_shapeParam_mul_sq_temmeEta`, `temmePolyW`, `temmeAlpha`, `temmePolyW_eval_neg_one`, `coeffA`, `coeffB`, `coeffA_eq_coeffB`, `corrT` |
| [Papers/arxiv_2203_07863/MainExpansion.lean](Papers/arxiv_2203_07863/MainExpansion.lean) | §1 `(1.1)`, §2 `(2.1)`, `(2.4)`, Stirling expansion, `(2.6)`, Theorem 1 `(2.8)`, §5 non-singularity | `hardyZ_eq_one_one`, `temmeGammaRemainder`, `regularizedUpperGamma_eq_temme_modifiedErfc`, `regularizedUpperGamma_eq_temme_erfc`, `one_div_Gamma_eq_stirling`, `isBigO_recipGammaStirlingRemainder`, `tendsto_erfcArg_div_atTop`, `summable_norm_modifiedErfc_term`, `hardyZ_eq_two_six`, `hardyZ_eq_two_eight`, `tendsto_im_omega_atTop`, `omega_cutOff_nonsingular` |
| [Papers/arxiv_2203_07863/CorrectionTerms.lean](Papers/arxiv_2203_07863/CorrectionTerms.lean) | §3 `d_{r,k}`, `B_r(ω)`, Theorem 2 `(3.2)`–`(3.3)`, `D_k(m)` table (`1 ≤ m ≤ 4`), Footnote 2, §3 errata witnesses | `coeffD`, `coeffD_0_0`–`coeffD_3_6`, `coeffB_eq_csc_mul_sum_coeffD`, `coeffB_one_eq`, `bigD`, `bigD_succ`, `corrT_eq_csc_mul_sum_bigD`, `bigD_0_1_eq`–`bigD_6_4_eq`, `coeffD_1_3_ne_neg_one_sixth`, `section3_line215_errata_counterexample` |
| [Papers/arxiv_2203_07863/TruncatedSumsAndErrata.lean](Papers/arxiv_2203_07863/TruncatedSumsAndErrata.lean) | §4 decay scaling, Tables 1–2 cutoffs, `(4.1)`, Footnote 3, §§2–4 errata witnesses | `truncatedMainSum`, `correctionApprox`, `hardyZApprox`, `re_exp_theta_mul_truncatedMainSum_eq`, `re_exp_theta_mul_sum_two_eq_riemannSiegel`, `muParam_eq_pi_sq_div_omega_sq`, `decay_scale_eq`, `norm_term_isEquivalent_of_sector`, `norm_cpow_neg_critS_mul_exp_neg_sq_le`, `cutOffN_2600`, `cutOffN_200000`, `recipGammaStirlingCoeff_one_two_ne`, `exists_swappedCoeffB_one_ne_coeffB_one`, `cscSeries_two_ne_printed_line183`, `tendsto_decay_ratio_atTop`, `exists_truncatedMainSum_ne_printedRHS` |

Supporting reusable analytic and number-theoretic prerequisites reside in:
- `PaperLib.Analysis.SpecialFunctions.ModifiedErfc` (`Complex.modifiedErfc`, reflection identity,
  and closed-subsector asymptotics),
- `PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExtra` (`Complex.slitUpperIncompleteGamma`,
  `Complex.regularizedUpperGamma`, and `Complex.exists_norm_one_div_Gamma_sub_stirling_le`),
- `PaperLib.Analysis.SpecialFunctions.CscSeries` (`Complex.cscSeries`, differential recurrence,
  and bivariate cotangent–cosecant polynomials `Complex.cscSeriesCoeffPoly`), and
- `PaperLib.NumberTheory.LFunctions.RiemannSiegel` &
  `PaperLib.NumberTheory.LFunctions.ParisCang` (`RiemannSiegel.theta`, `_root_.hardyZ`, and
  `RiemannSiegel.hardyZ_eq_parisCang_real`).

## Formalization Notes

Seven typographical or formula discrepancies found in the compiled LaTeX source `main.tex`
(`arXiv:2203.07863v2`, 2022-03-15) are documented below. Each entry pairs the compiled statement
with an explicit critical-line Lean counterexample and the corresponding repaired formalization.

1. **Section 2 (`main.tex`, line 133) — Reciprocal-Gamma Stirling coefficient indexing**
   - **Compiled source**: Lists the coefficients in the asymptotic expansion of $1 / \Gamma(s/2)$
     as $\gamma_1 = 1$, $\gamma_2 = -1/12$, $\gamma_2 = 1/288$, $\gamma_3 = 139/51840$, shifting
     indices by $1$ and repeating $\gamma_2$.
   - **Discrepancy**: In the series $\sum_{r=0}^{m-1} \gamma_r (\tfrac{1}{2} s)^{-r}$ starting at
     $r = 0$, the values $1, -1/12, 1/288, 139/51840$ correspond to $r = 0, 1, 2, 3$ respectively
     ($\gamma_0 = 1$, $\gamma_1 = -1/12$, $\gamma_2 = 1/288$, $\gamma_3 = 139/51840$).
   - **Lean witness & repair** (`TruncatedSumsAndErrata.lean`):
     `recipGammaStirlingCoeff_one_two_ne` verifies
     `Complex.recipGammaStirlingCoeff 1 ≠ 1` and `Complex.recipGammaStirlingCoeff 2 ≠ -1/12`;
     `recipGammaStirlingCoeff_table` and `one_div_Gamma_eq_stirling` (`MainExpansion.lean`) use the
     0-indexed `Complex.recipGammaStirlingCoeff`.

2. **Section 2 (`main.tex`, line 144 and Eq. `(2.7)`, line 151; continued in Section 3, lines 207–211) — Swapped $\alpha_{r,k}$ indices**
   - **Compiled source**: Having defined $W_k(\mu) := \sum_{r=0}^{2k} \alpha_{r,k} \mu^r$ in
     `(2.2a)` (with $\alpha_{12} = 5$ and $\alpha_{21} = 1/12$ on lines 113–114), lines 144 and 151
     write $\alpha_{r,k}$ for the coefficient of $\mu^k$ in $W_r(\mu)$ inside $A_r(s)$ and
     $B_r(\omega)$ (and lines 207–211 write $\alpha_{10}, \alpha_{11}, \alpha_{12}$ in place of
     $\alpha_{01}, \alpha_{11}, \alpha_{21}$ while substituting the values $1, 1, 1/12$).
   - **Discrepancy**: Under `(2.2a)`'s indexing `temmeAlpha k r` ($\alpha_{k,r}$), substituting
     $\alpha_{r,k}$ swaps indices asymmetrically (`temmeAlpha 1 2 = 5 ≠ 1/12 = temmeAlpha 2 1`).
   - **Lean witness & repair** (`TruncatedSumsAndErrata.lean`, `TemmeAsymptotics.lean`, `CorrectionTerms.lean`):
     `temmeAlpha_swap_ne` proves `temmeAlpha 1 2 ≠ temmeAlpha 2 1`;
     `exists_swappedCoeffB_one_ne_coeffB_one` constructs an explicit critical-line point `t > 0`
     where `swappedCoeffB 1 (omega t) ≠ coeffB 1 (omega t)`; `coeffB`, `coeffA_eq_coeffB`,
     `coeffB_one_eq`, and `coeffB_one_omega_eq` use the consistent indexing `temmeAlpha k r`.

3. **Section 3 (`main.tex`, Eq. `(3.1)`, line 183) — Constant exponent $\omega^k$ in $S_{k+1}(\omega)$**
   - **Compiled source**: Prints
     $$S_{k+1}(\omega) = \frac{\csc\omega}{k!} \sum_{r=0}^k \frac{b_{r,k}}{\omega^k}.$$
   - **Discrepancy**: The denominator of the $r$-th summand depends on the summation index $r$
     ($\omega^r$), not the outer parameter $\omega^k$; with $\omega^k$, the $k = 1$ formula fails.
   - **Lean witness & repair** (`TruncatedSumsAndErrata.lean`):
     `cscSeries_two_ne_printed_line183` proves inequality at `k = 1` and critical-line parameter
     `omega 1`; `cscSeries_succ_omega_eq_sum` states the exact expansion with denominator
     `(omega t) ^ r`.

4. **Section 3 (`main.tex`, line 211) — Mislabelled coefficient $d_{13}$**
   - **Compiled source**: Labels the identity $-\tfrac{1}{6}$ as $d_{13}$ in the explicit list of
     $d_{1,k}$ coefficients for $B_1(\omega) = \csc\omega \sum_{k=0}^2 d_{1,k} / \omega^k$.
   - **Discrepancy**: The coefficient of $\omega^{-2}$ is $d_{1,2} = -1/6$, whereas $d_{1,3} = 0$.
   - **Lean witness & repair** (`CorrectionTerms.lean`):
     `coeffD_1_3_ne_neg_one_sixth` proves `coeffD 1 3 (omega t) ≠ -1/6` for all `t : ℝ`, while
     `coeffD_1_2` evaluates `coeffD 1 2 ω = -1/6` and `coeffD_1_3` evaluates `coeffD 1 3 ω = 0`.

5. **Section 3 (`main.tex`, line 215) — General formula for $d_{r,k}$**
   - **Compiled source**: Writes
     $$d_{r,k} = \sum_{p=0}^k \frac{(-2)^{k-p}\alpha_{r,k-m}}{(p+2r-k)!}\,b_{m,p^*} \qquad (p^* = 2r - k + p + 1).$$
   - **Discrepancy**: Three issues appear in this formula: (i) an unbound symbol $m$ replaces the
     summation index $p$ in $\alpha_{r,k-m}$ and $b_{m,p^*}$; (ii) $\alpha_{r,k-p}$ swaps the indices
     of `(2.2a)` ($\alpha_{k-p, r}$); and (iii) the second subscript of $b_{p, \cdot}$ is
     $2r - k + p$ rather than $2r - k + p + 1$ (with the sum restricted to $k \le 2r + p$).
   - **Lean witness & repair** (`CorrectionTerms.lean`):
     `section3_line215_errata_counterexample` constructs an explicit critical-line parameter
     `t > 0` with `(omega t).re = 5 * π / 2` and `(omega t).im = -1/20` where both the literal
     transcribed formula (`misprintedCoeffD_line215 1 0 (omega t)`) and the $p^*$-shifted variant
     (`misprintedCoeffD_pStar_only 1 0 (omega t)`) differ from `coeffD 1 0 (omega t)`;
     `coeffD` and `coeffB_eq_csc_mul_sum_coeffD` implement and prove the exact formula.

6. **Section 4 (`main.tex`, line 270) — Decay exponent in $K$**
   - **Compiled source**: Immediately after $(4\pi K^2)^{-m-1/2} O((t / 2\pi)^{-1/4})$ on line
     269, states that the decay in $K$ is controlled by $K^{-2m - 1/2}$.
   - **Discrepancy**: Expanding $(K^2)^{-m - 1/2}$ gives $K^{-2m - 1}$, not $K^{-2m - 1/2}$.
   - **Lean witness & repair** (`TruncatedSumsAndErrata.lean`):
     `rpow_decay_two_ne` verifies `2 ^ (-2 * 1 - 1) ≠ 2 ^ (-2 * 1 - 1 / 2)`,
     `tendsto_decay_ratio_atTop` shows the ratio of `(4π K^2)^(-m - 1/2)` to `K^(-2m - 1/2)`
     tends to `0` as `K → +∞`, and `decay_scale_eq` proves the exact identity with `K^(-2m - 1)`.

7. **Section 4 (`main.tex`, Eq. `(4.1)`, lines 354–356) — Missing sign in reflected main sum (and summation index label)**
   - **Compiled source**: Writes the reflected truncated main sum as
     $$\Re e^{i\vartheta(t)} \sum_{k=1}^{N_t+K} n^{-s} \mathrm{erfc}(\tfrac{1}{2}\eta_n\sqrt{s}; m) = \Re e^{i\vartheta(t)} \left\{ \sum_{k=1}^{N_t} n^{-s} \bigl(2 - \mathrm{erfc}(\tfrac{1}{2}\eta_n\sqrt{s}; m)\bigr) + \sum_{k=N_t+1}^{N_t+K} n^{-s} \mathrm{erfc}(\tfrac{1}{2}\eta_n\sqrt{s}; m) \right\}.$$
   - **Discrepancy**: Applying $\mathrm{erfc}(-z; m) = 2 - \mathrm{erfc}(z; m)$ to
     $z = -\tfrac{1}{2}\eta_n\sqrt{s}$ yields $2 - \mathrm{erfc}(-\tfrac{1}{2}\eta_n\sqrt{s}; m)$
     inside the first sum on the right-hand side; the minus sign is omitted in line 356 (and the
     summation bounds write dummy index `k` while the summand uses `n`).
   - **Lean witness & repair** (`TruncatedSumsAndErrata.lean`):
     `exists_truncatedMainSum_ne_printedRHS` proves existence of `t ∈ [21, 25]` (`cutOffN t = 1`,
     `theta t = π`) where `truncatedMainSum 1 0 t ≠ printedTruncatedMainSumRHS 1 0 t`, and
     `re_exp_theta_mul_truncatedMainSum_eq` establishes the repaired splitting with `-1/2 * η_n * √s`.
