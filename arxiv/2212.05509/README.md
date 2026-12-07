# On the Convergence of Baum–Katz Series for Sums of Linear 2-nd Order Autoregressive Sequences (`arXiv:2212.05509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: Maryna Ilienko, Anastasiia Polishchuk, *"On the convergence of Baum-Katz series for sums of linear 2-nd order autoregressive sequences of random variables"*, `arXiv:2212.05509v1` (`IlienkoPolishchuk2022.tex`), *Sci. Bull. Uzhhorod Univ. Ser. Math. Inform.* 41(2), 41–47 (2022).

1. **Koval's Frobenius-norm bound at $(a, b) = (0, 0)$ (`IlienkoPolishchuk2022.tex:214–218`, `arXiv:2212.05509v1`)**:
   The paper states that for the companion matrix $C = \begin{pmatrix} a & b \\ 1 & 0 \end{pmatrix}$ and $M = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, there exist $c_2 > c_1 > 0$ such that
   $$c_1 \cdot \rho^s \cdot s^{\mu - 1} \le \|C^s M\| \le c_2 \cdot \rho^s \cdot s^{\mu - 1} \quad \text{for all } s \ge 1.$$
   When $(a, b) = (0, 0)$, the coefficient assumption $-1 < b < 1 - |a|$ is satisfied, the eigenvalues are $\lambda_1 = \lambda_2 = 0$ so $\rho = 0$ and $\mu = 2$, and at $s = 1$ we have
   $$\|C^1 M\| = \left\|\begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}\right\| = 1,$$
   whereas $c_2 \cdot \rho^1 \cdot 1^{\mu - 1} = c_2 \cdot 0 \cdot 1 = 0 < 1$ for every $c_2 \in \mathbb{R}$.
   - **Formalized counterexample**: `Papers.arxiv_2212_05509.koval_bound_zero_coeffs_counterexample` in `Papers/arxiv-2212.05509/Recurrence.lean`.
   - **Formalization**: Koval's two-sided bound holds for all $s \ge 1$ whenever $(a, b) \neq (0, 0)$ (`Papers.arxiv_2212_05509.koval_frobeniusNorm_bounds`), while at $(a, b) = (0, 0)$ one has $u_0 = 1$ and $u_n = 0$ for all $n \ge 1$, so $|u(n - k)| = 1 \le 1$ holds directly (`Papers.arxiv_2212_05509.exists_ar2RecPartialSum_bound`).

2. **Omission of the $l = 0$ term in the double-root partial-sum bound at $k = n$ (`IlienkoPolishchuk2022.tex:230–233, 245–248`, `arXiv:2212.05509v1`)**:
   In the intermediate bound $|u(n-k)| \le \sqrt{(u(n-k))^2 + (u(n-k-1))^2} = \|\sum_{l=0}^{n-k} C^l M\| \le \sum_{l=0}^{n-k} \|C^l M\| \le c_2 \sum_{l=0}^{n-k} \rho^l \cdot l^{\mu - 1}$ (`IlienkoPolishchuk2022.tex:230–233`) and Case 2 ($\lambda_1 = \lambda_2$, $b = -a^2/4$, $\mu = 2$; lines 245–248), the paper writes
   $$|u(n-k)| \le c_2 \sum_{l=0}^{n-k} \rho^l \cdot l^{\mu - 1} \quad \text{and} \quad |u(n-k)| \le c_2 \sum_{l=1}^{n-k} l \rho^l \le c_2 \frac{\rho}{(1 - \rho)^2}, \quad 1 \le k \le n, \quad n \ge 1.$$
   Because Koval's bound applies only to $l \ge 1$ and $\|C^0 M\| = \|M\| = 1$, dropping the $l = 0$ term causes both intermediate bounds to fail at $k = n$ ($n - k = 0$) whenever $\mu = 2$: the left-hand side equals $|u(0)| = 1$, whereas both right-hand sums evaluate to $0$ for every $c_2 \in \mathbb{R}$, even for non-degenerate coefficients such as $(a, b) = (1/2, -1/16) \neq (0, 0)$ satisfying $-1 < b < 1 - |a|$ and $b = -a^2/4$.
   - **Formalized counterexample**: `Papers.arxiv_2212_05509.double_root_partial_sum_bound_zero_lag_counterexample` in `Papers/arxiv-2212.05509/Recurrence.lean`.
   - **Formalization**: Retaining the $l = 0$ contribution $\|C^0 M\| = 1$ yields $|u(n - k)| \le 1 + c_2 \sum_{l=1}^{n-k} l \rho^l \le 1 + c_2 \frac{\rho}{(1 - \rho)^2}$ for all $1 \le k \le n$ and $n \ge 1$, preserving the uniform bound $|u(n - k)| \le L$ and Theorem 1 (`Papers.arxiv_2212_05509.exists_ar2RecPartialSum_bound`).

## Source & Attribution

- **Title**: *On the convergence of Baum-Katz series for sums of linear 2-nd order autoregressive sequences of random variables*
- **Author(s)**: Maryna Ilienko, Anastasiia Polishchuk
- **Copyright**: Copyright © 2022 Maryna Ilienko, Anastasiia Polishchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05509 (`arXiv:2212.05509v1`); DOI: https://doi.org/10.24144/2616-7700; Scientific Bulletin of Uzhhorod University. Series of Mathematics and Informatics, 2022, Vol. 41(2), 41-47
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2212.05509v1` (`IlienkoPolishchuk2022.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in `namespace Papers.arxiv_2212_05509`.

Specifically, the formalization covers:
1. The deterministic second-order recurrence $(u_n)$, companion (Frobenius) matrix $C$ and projection matrix $M$, Mathlib's canonical Frobenius norm (`Matrix.frobeniusNormedAddCommGroup`), the characteristic polynomial `Matrix.charpoly (companionMatrix a b)` and its complex roots, spectral radius bound $\rho < 1$ under $-1 < b < 1 - |a|$, Koval's asymptotic Frobenius-norm bounds for $(a, b) \neq (0, 0)$ (along with counterexamples for the boundary cases at $(a, b) = (0, 0)$ and zero lag $k = n$ in the double-root case), and the uniform bound $|u(n-k)| \le L$.
2. The iterated symmetric Hoffmann–Jørgensen tail inequality with constants $C_j, D_j > 0$ depending only on $j$ (uniform in $n$, the probability space, and the variables), and the unified weighted $r$-th moment inequality $\mathbb{E}|\sum_{k=1}^n w_k \theta_k|^r \le C(r, L) \mathbb{E}|\theta|^r n^{\max(1, r/2)}$ for $0 < r \le 1$ ($c_r$-inequality) and $r > 1$ (symmetrization / Rosenthal + power-mean bound).
3. Truncation and Rosenthal-moment summability establishing convergence of the Baum–Katz series $\sum_{n=1}^\infty n^{r/p - 2} \mathbb{P}(|\sum_{k=1}^n w_{n,k}\theta_k| > \varepsilon n^{1/p})$ for uniformly bounded deterministic weights $|w_{n,k}| \le L$ and $0 < p < 2$, $r \ge p$.
4. The linear second-order autoregressive sequence $(\xi_k)$, partial sums $S_n = \sum_{k=1}^n \xi_k$, moving-average and weighted partial-sum representations, intermediate uniform-constant tail and moment bounds, main theorem (`theorem1`), centered Gaussian AR(2) example (`example_gaussian_ar2`), and a concrete infinite-product Gaussian realization (`ar2_gaussian_nonvacuous_realization`).

## Module Map

- `Papers/arxiv-2212.05509.lean`: Root umbrella re-exporting all modules below.
- `Papers/arxiv-2212.05509/Recurrence.lean`: Deterministic recurrence `ar2Rec`, partial sums `ar2RecPartialSum`, companion matrix `companionMatrix`, `projMatrix`, canonical Frobenius norm `frobeniusNorm`, characteristic polynomial link `companionMatrix_charpoly`, `charRoot₁`, `charRoot₂`, `charRoot₁_isRoot`, `charRoot₂_isRoot`, `aeval_charRoot₁_companionMatrix_charpoly`, `aeval_charRoot₂_companionMatrix_charpoly`, `spectralRadius`, `spectralRadius_lt_one`, `ar2Rec_eq_distinct_roots`, `ar2Rec_eq_double_root`, `koval_bound_zero_coeffs_counterexample`, `double_root_partial_sum_bound_zero_lag_counterexample`, `koval_frobeniusNorm_bounds`, and `exists_ar2RecPartialSum_bound`.
- `Papers/arxiv-2212.05509/Moments.lean`: Uniform-constant iterated symmetric Hoffmann–Jørgensen inequality `iterated_hoffmann_jorgensen_symm`, $c_r$-inequality `integral_rpow_weighted_sum_le_of_le_one`, power-mean bound `power_mean_sq_sum_rpow_le`, Marcinkiewicz–Zygmund weighted moment inequality `integral_rpow_weighted_sum_le_of_gt_one`, and unified bound `integral_rpow_weighted_sum_le`.
- `Papers/arxiv-2212.05509/BaumKatz.lean`: Truncation decomposition and Rosenthal-based Baum–Katz series convergence `summable_baum_katz_weighted_iid` for uniformly bounded weighted i.i.d. sums.
- `Papers/arxiv-2212.05509/MainResults.lean`: AR(2) sequence `ar2Seq`, partial sums `ar2PartialSum`, representations `ar2Seq_eq_sum_ar2Rec` and `ar2PartialSum_eq_sum_ar2RecPartialSum`, intermediate bounds `ar2PartialSum_iterated_hj_and_tail_bound` and `ar2PartialSum_integral_rpow_le`, main theorem `theorem1`, Gaussian AR(2) corollary `example_gaussian_ar2`, and concrete witness `ar2_gaussian_nonvacuous_realization`.
- `## Formalization Notes`: Notes on minor repairable intermediate-step inaccuracies in `arXiv:2212.05509v1`.
