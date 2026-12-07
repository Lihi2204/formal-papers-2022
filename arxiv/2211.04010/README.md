# Numerical Analysis of Givens Rotation (`arXiv:2211.04010v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source of Weslley da Silva Pereira, Ali Lotfi, and
Julien Langou, *Numerical analysis of Givens rotation*, `arXiv:2211.04010v1`
(`main.tex`).

### 1. Missing Factor of `2` in the Variance of a Sum (Appendix A, lines 981–989)

- **Compiled source location (`arXiv:2211.04010v1`)**: Appendix A
  (`main.tex`, lines 981–989).
- **Note**: In expanding $\mathrm{Var}[Z_i] = \mathrm{Var}[A + B]$ with
  $A = \log'(\mu_X)(X_i - \mu_X)$ and
  $B = \sum_{n=2}^{\infty} \frac{\log^{(n)}(\mu_X)}{n!}(X_i - \mu_X)^n$, lines 981–982 write
  \[
    \mathrm{Var}[Z_i] = \mathrm{Var}[A] + \mathrm{Var}[B] + \mathrm{Cov}[A, B],
  \]
  omitting the factor of $2$ in front of $\mathrm{Cov}[A, B]$ (and carrying the missing factor
  into the series expansion on lines 987 and 989).
- **Counterexample**: On the standard Gaussian probability space $(\mathbb{R}, \mathcal{N}(0, 1))$
  with $A = B = \mathrm{id} \in L^2$, we have $\mathrm{Var}[A + B] = 4$, whereas
  $\mathrm{Var}[A] + \mathrm{Var}[B] + \mathrm{Cov}[A, B] = 1 + 1 + 1 = 3 \ne 4$.
  Formalized in `Papers.arxiv_2211_04010.exists_variance_add_ne_add_one_cov`
  (`Papers/arxiv_2211_04010/ProductStatistics.lean`).
- **Formalized statement**: For any $A, B \in L^2(P)$ on a probability space $(\Omega, P)$,
  $\mathrm{Var}[A + B] = \mathrm{Var}[A] + \mathrm{Var}[B] + 2\,\mathrm{Cov}[A, B]$
  (`Papers.arxiv_2211_04010.variance_add_eq_variance_add_two_cov`). Because the first-order
  truncation on line 993 retains only $\mathrm{Var}[A] = (\sigma_X / \mu_X)^2$, the downstream
  log-normal approximation (equation (6) in Section 4.2) is unaffected.

### 2. Reversed Inequality Sign in the Lower Singular-Value Bound (Section 3.1, line 353)

- **Compiled source location (`arXiv:2211.04010v1`)**: Section 3.1 (`main.tex`, line 353).
- **Note**: Line 353 writes
  $\sigma \ge 1 - \gamma_m \;\Rightarrow\; \sigma - 1 \le -\gamma_m$,
  reversing the inequality sign in the conclusion (which should read $\sigma - 1 \ge -\gamma_m$
  so that combined with line 352, $|\sigma - 1| \le \gamma_m$).
- **Counterexample**: Taking IEEE-754 single-precision unit roundoff $u = 2^{-24}$, unitary
  parameters $c = 1/\sqrt{2}$, $s = 1/\sqrt{2}$ (from $f = g = 1$), $a = b = 1$ ($m = 1$), and
  exact values $\hat{c} = c$, $\hat{s} = s$ ($\theta_a = \theta_b = 0$), we have
  $\sigma = \sqrt{\hat{c}^2 + |\hat{s}|^2} = 1 \ge 1 - \gamma_1(u)$, whereas
  $\sigma - 1 = 0 > -\gamma_1(u)$. Formalized in
  `Papers.arxiv_2211_04010.exists_givens2x2_sigma_sub_one_not_le_neg_gamma`
  (`Papers/arxiv_2211_04010/GivensBasics.lean`).
- **Formalized statement**: Formalized in
  `Papers.arxiv_2211_04010.givens2x2_sigma_error`
  (`Papers/arxiv_2211_04010/GivensBasics.lean`), which proves both
  $1 - \gamma_m \le \sigma \le 1 + \gamma_m$ and $|\sigma - 1| \le \gamma_m$ under $m u \le 1/2$.

### 3. Typo in the Upper Range Bound for $\sqrt{f_2 h_2}$ (Section 3.3.1, line 514)

- **Compiled source location (`arXiv:2211.04010v1`)**: Section 3.3.1, item 3 (`main.tex`,
  line 514).
- **Note**: Immediately after deriving
  $\mathtt{safmin} \le f_2^2\,\mathtt{safmax} < f_2 h_2 < h_2^2\,\mathtt{safmin} \le \mathtt{safmax}$
  on line 513, line 514 writes
  $\sqrt{\mathtt{safmin}} \le \sqrt{f_2 h_2} \le \sqrt{\mathtt{safmin}}$, repeating
  $\sqrt{\mathtt{safmin}}$ in place of $\sqrt{\mathtt{safmax}}$ on the right-hand side.
- **Counterexample**: Under IEEE-754 single-precision parameters $u = 2^{-24}$,
  $\mathtt{safmin} = 2^{-126}$, $\mathtt{safmax} = 2^{126}$, and $(f, g) = (2^{-16}, 2^{48})$
  with zero rounding perturbations, all hypotheses of Section 3.3.1 items 1 and 3
  ($\mathtt{safmin}\, f_2 \le h_2\,\mathtt{safmax}$, $\mathtt{safmin}\, h_2 > f_2$, and line 513)
  hold with $f_2 = 2^{-32}$ and $h_2 = 2^{-32} + 2^{96}$, yet
  $\sqrt{f_2 h_2} > 2^{32} > 2^{-63} = \sqrt{\mathtt{safmin}}$. Formalized in
  `Papers.arxiv_2211_04010.exists_proposed_case3_sqrt_f2_h2_gt_sqrt_safmin`
  (`Papers/arxiv_2211_04010/ComplexAlgorithms.lean`).
- **Formalized statement**: Taking square roots of line 513 yields
  $\sqrt{\mathtt{safmin}} \le \sqrt{f_2 h_2} \le \sqrt{\mathtt{safmax}}$, formalized in
  `Papers.arxiv_2211_04010.proposed_case3_sqrt_f2_h2_bounds`
  (`Papers/arxiv_2211_04010/ComplexAlgorithms.lean`).

## Source & Attribution

- **Title**: Numerical analysis of Givens rotation
- **Author(s)**: Weslley da Silva Pereira, Ali Lotfi, and Julien Langou
- **Copyright**: Copyright © 2022 Weslley da Silva Pereira, Ali Lotfi, and Julien Langou
  (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2211.04010](https://arxiv.org/abs/2211.04010)
  (`arXiv:2211.04010v1`, math.NA, 2022-11-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind,
  as set forth in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2211_04010.lean`,
  `Papers/arxiv_2211_04010/**/*.lean`, and `README.md`) is an AI-generated
  adaptation that translates and formally proves the mathematical definitions, identities,
  rounding-error bounds, and probabilistic product-moment results from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies the theoretical analysis of real and complex Givens rotation
algorithms in `arXiv:2211.04010v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms or megatheorems.

**Covered theoretical content**:

- **Section 1 (Real and complex Givens rotations)**: Exact formulas for real (`p ∈ {-1, 1}`) and
  complex (`c ∈ ℝ`, `s, r ∈ ℂ`) Givens rotations, unitarity and annihilation identities,
  sign non-uniqueness (`-Q`) and infinitely many solutions when `f = 0`, real-complex sign
  compatibility for `p = sign(f)` (and disagreement of LAPACK 3.9's `p = +1` when `f < 0`),
  and worst-case rounding-error bounds (`γ_4` for `c` and `s`, `γ_3` for `r`) for the simplest
  real algorithm.
- **Section 2 (Square root of rounding errors)**: Reusable Higham $\gamma_x$ and signed
  relative-error product infrastructure in `PaperLib.NumericalAnalysis.FloatingPoint.Gamma`,
  exact identities $\sqrt{1 + \gamma_x} = 1 + \gamma_{\bar{\alpha}(x) x}$ and
  $\sqrt{1 - \gamma_x} = 1 - \gamma_{\alpha(x) x}$ with $\bar{\alpha}, \alpha \in (1/2, 1)$,
  the sharp bound $|\sqrt{1 + \theta_n} - 1| \le \gamma_{\alpha(n) n}$ and integer-index bound
  $\gamma_{\lfloor n/2 \rfloor + 1}$, verified IEEE-754 single- and double-precision thresholds
  (covering both $n \le 4728$ in single precision and $n \le 109588316$ in double precision),
  and Remark 1 ($\gamma_3 / \gamma_4 < 3/4$ and the $16 u$ single-precision relative difference
  for $1 \le n \le 20$ under both normalizations).
- **Section 3 (Complex arithmetic algorithms & Table 1)**: Column orthogonality, polar/SVD
  factorization $\hat{Q} = \sigma \tilde{Q}$ of perturbed $2 \times 2$ Givens rotations,
  singular-value and componentwise/Euclidean backward-error bounds, products of $M$ rotations,
  complete worst-case rounding-error proofs for LAPACK 3.9 ($\gamma_6, \gamma_6, \gamma_{10},
  \gamma_{10}, \gamma_{16}$), LAPACK 3.10 ($\gamma_7, \gamma_8, \gamma_9, \gamma_9, \gamma_{17}$),
  and the proposed algorithm ($\gamma_5, \gamma_6, \gamma_8/\gamma_9, \gamma_8, \gamma_{14}$ in
  Case 2; floating-point absorption $h_2 = g_2$ via IEEE-754 binades, $\gamma_4$ for $d$,
  $\gamma_5$ for $c$, $\gamma_6$ for $r$, $\gamma_7$ for $s$, and range bounds for
  $\sqrt{f_2 h_2}$ in Case 3), plus the strict Table 1 ordering of bounds.
- **Section 4 & Appendix A (Products of rotations & log-normal approximation)**: Frobenius norm
  $\sqrt{2} \prod_{i=1}^M \sigma_i$ of $M$ rotated $2 \times 2$ matrices, cyclic $3 \times 3$
  coordinate rotations with a column non-orthogonality witness and quantitative $x^{2/3}$ Taylor
  linearization, higher derivatives and second-order expectation/variance Taylor approximations
  of $\log X$, exact $\mathrm{Var}[A + B] = \mathrm{Var}[A] + \mathrm{Var}[B] + 2\,\mathrm{Cov}[A, B]$,
  Central Limit Theorem for $\log(\prod_{i=0}^{m-1} X_i)$, and the exact log-normal mean
  $\mu_X^m$ and standard deviation $\mu_X^m \sqrt{e^{m (\sigma_X / \mu_X)^2} - 1}$ matching
  equation (6).

**Scope boundary**: The empirical C++ and Fortran floating-point benchmarks, histograms, and CPU
timing measurements in Section 4 (Tables 2–5 and Figures 2–7) are experimental software results
and are outside the scope of formal proof.

## Module Structure

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (general infrastructure) | `PaperLib.NumericalAnalysis.FloatingPoint.Gamma` | `highamGamma`, `IsThetaProd`, `IsThetaProd.abs_le_highamGamma`, `sqrt_one_add_highamGamma`, `sqrt_one_sub_highamGamma`, `abs_sqrt_one_add_sub_one_le_highamGamma`, `abs_sqrt_one_add_sub_one_le_highamGamma_half_succ` |
| Section 2 (paper results & Remark 1) | `Papers.arxiv_2211_04010.SquareRoot` | `sqrt_one_add_gamma_eq`, `sqrt_one_sub_gamma_eq`, `abs_sqrt_one_add_theta_sub_one_le`, `abs_sqrt_one_add_theta_sub_one_le_half_succ`, `half_succ_cond_single_of_le`, `half_succ_cond_double_of_le`, `highamGamma_three_div_four_lt`, `abs_highamGamma_alpha_sub_half_div_lt`, `abs_highamGamma_alpha_sub_half_div_half_lt` |
| Sections 1, 3.1, 4.2, 4.3 | `Papers.arxiv_2211_04010.GivensBasics` | `realGivensMatrix`, `realGivensMatrix_neg_mem_unitaryGroup`, `realGivens_simple_{c,s,r}_error`, `complexGivensMatrix`, `infinite_complex_givens_of_zero_left`, `complexGivens_eq_realGivens_of_real`, `lapack39_real_ne_complex_of_neg`, `givens2x2_eq_sigma_smul_unitary`, `givens2x2_sigma_error`, `exists_givens2x2_sigma_sub_one_not_le_neg_gamma`, `givens2x2_backward_error_{components,norm}`, `frobeniusNorm_prod_givens2x2`, `exists_iteratedGivens3x3_not_orthogonal`, `rpow_two_thirds_linearization{,_error}` |
| Sections 3.2–3.3.1 & Table 1 | `Papers.arxiv_2211_04010.ComplexAlgorithms` | `flNormSq`, `lapack39_{c,r,s}_error`, `lapack39_sigma_and_backward_error`, `lapack310_{p,c,r,s}_error`, `lapack310_sigma_and_backward_error`, `proposed_case2_{c,r,s_direct,s_fallback}_error`, `proposed_case2_sigma_and_backward_error`, `proposed_case3_{absorption_delta,rnBinade_absorption,sqrt_f2_h2_bounds,d_error,c_error,r_div_c_error,r_mul_h2_error,s_error}`, `exists_proposed_case3_sqrt_f2_h2_gt_sqrt_safmin`, `table1_proposed_strictly_better` |
| Section 4.2 & Appendix A | `Papers.arxiv_2211_04010.ProductStatistics` | `logNormal_mean_eq_exp`, `logNormal_variance_eq_exp`, `logNormal_product_approx_{mean,variance,std}`, `iteratedDeriv_log_eq`, `abs_log_sub_quad_taylor_le`, `expected_log_second_order_approx`, `variance_linear_log_approx`, `variance_add_eq_variance_add_two_cov`, `exists_variance_add_ne_add_one_cov`, `tendstoInDistribution_log_prod_clt` |
| Umbrella re-export | `Papers.arxiv_2211_04010` | Re-exports all four paper modules |

## Formalization Notes & Notes

See `## Formalization Notes` for verified statement discrepancies against `arXiv:2211.04010v1`.
