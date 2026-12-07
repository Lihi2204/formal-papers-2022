# Accelerated Performance and Accelerated Learning with Discrete-Time High-Order Tuners

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yingnan Cui and Anuradha M. Annaswamy, *Accelerated Performance and Accelerated Learning with Discrete-Time High-Order Tuners* (`arXiv:2203.16438`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies and implicit-domain guards in `main.tex` (`arXiv:2203.16438`) were identified during formalization, accompanied by compiling counterexamples and repairs in `Papers/arxiv_2203_16438/`:

1. **Autoregressive parameter sign convention (`Eqs. (1)–(2)`, Section 2, `main.tex:112-121`)**:
   - *Compiled text*: `Eq. (1)` writes
     $$y_k = -\sum_{i=1}^{n} a_i^* y_{k-i} + \sum_{j=1}^{m} b_j^* u_{k-j-d} + \sum_{\ell=1}^p c_\ell^* f_\ell(\dots),$$
     whereas the text immediately below `Eq. (2)` ($y_k = \phi_k^\top \theta^*$) defines $\theta^* = [a_1^*, \ldots, a_n^*, b_1^*, \ldots, b_m^*, c_1^*, \ldots, c_\ell^*]^\top$ without negating the $a_i^*$ entries (and prints $c_\ell^*$ for the final entry $c_p^*$).
   - *Formalization & witness*: `Papers.arxiv_2203_16438.plantParam` negates the $a$-block so that `plant_eq_inner_plantRegressor` holds identically, while `Papers.arxiv_2203_16438.errata_plant_sign_discrepancy` exhibits an explicit counterexample ($n = 1, m = 0, p = 0, a_1^* = 1, y \equiv 1$, giving $-1 \neq 1$) for the unnegated vector `Papers.arxiv_2203_16438.errataPlantParam`.

2. **Summation index in the persistent-excitation definition (`Definition 2.1` / `Eq. (7)`, Section 2, `main.tex:145-152`)**:
   - *Compiled text*: `Definition 2.1` requires
     $$\frac{1}{\Delta T}\sum_{i=k-\Delta T}^{k-1} \|\phi_k^\top w\| \ge \epsilon$$
     for all unit vectors $w \in \mathbb{R}^n$, evaluating the regressor at the fixed endpoint index $k$ rather than the summation index $i$ (and writing $w \in \mathbb{R}^n$ rather than the full regressor space of dimension $n + m + p$).
   - *Formalization & witness*: `Optimization.IsPersistentlyExciting` uses the standard window summand $|\langle \varphi_i, w \rangle|$ on an arbitrary real inner product space (with positivity guards $0 < \Delta T$ and $0 < \epsilon$), while `Papers.arxiv_2203_16438.not_errataBrokenPe_of_two_orthonormal` proves that the literal $\varphi_k$-indexed condition `Papers.arxiv_2203_16438.errataBrokenPe` is unsatisfiable in every inner product space admitting two orthonormal vectors (choosing $w \perp \varphi_{\Delta T}$ at $k = \Delta T$).

3. **Norm subscript typo in the $\ell_p$ sequence definition (`Definition 2.2` / `Eq. (8)`, Section 2, `main.tex:153-158`)**:
   - *Compiled text*: For $p \in [1, \infty)$, `Eq. (8)` prints $\|\xi\|_\infty \equiv (\lim_{k\to\infty}\sum_{i=0}^k \|\xi_i\|^p)^{1/p} < \infty$ with subscript $\infty$ instead of $p$.
   - *Formalization*: The formalization uses Mathlib's `Memℓp · ∞`, which is the sequence space invoked in Theorems 3.1 and 4.1 (`Eq. (9)`, `main.tex:159-163`).

4. **Step-size upper bound on $\zeta$ and denominator of $\xi$ (`Eq. (26)` and `Theorem 4.1`, Section 4, `main.tex:380-399, 603-612`)**:
   - *Compiled text*: `Eq. (26)` states
     $$0 < \zeta < \frac{1 - \gamma\beta}{\gamma(1 + \beta - \gamma\beta)},$$
     and the display above `Theorem 4.1` defines
     $$\xi = \frac{\Delta T - \gamma\zeta\Delta T - \frac{\zeta\gamma\beta(1 + \Delta T)}{1 - \gamma\beta}}{1 + \gamma(1 - \beta)\Delta T + \beta\Delta T + \zeta\gamma\beta\frac{1 + \Delta T}{1 - \gamma\beta}},$$
     after which the proof of `Theorem 4.1` (`main.tex:607`) asserts that `Eq. (26)` implies $\xi > 0$ and squares $W_1 \ge \xi \|\theta_{k-\Delta T} - \vartheta_{k-\Delta T}\|$ to obtain $W_1^2 \ge \xi^2 \|\theta_{k-\Delta T} - \vartheta_{k-\Delta T}\|^2$.
   - *Mathematical discrepancy*: Clearing $1 - \gamma\beta > 0$ in the numerator of $\xi$ gives $\Delta T(1 - \gamma\beta) - \zeta\gamma(\Delta T(1 + \beta - \gamma\beta) + \beta)$, which contains an additional $+\beta$ term arising from the $(1 + \Delta T)$ factor in the $W_3$ estimate (`main.tex:579`). Moreover, the Case 2(b) derivation at `main.tex:604` produces denominator $1 + \gamma(1 - \beta)\Delta T + \beta\Delta T + \gamma\beta\frac{1 + \Delta T}{1 - \gamma\beta}$ without the extra factor of $\zeta$ printed in the display above `Theorem 4.1`.
   - *Formalization & witnesses*: `Papers.arxiv_2203_16438.errata_naXi_neg_counterexample` proves that at $\Delta T = 1$, $\beta = 1/2$, $\gamma = 1/16$, $\zeta = 9$, all `Theorem 4.1` step-size assumptions and the literal inequality `Eq. (26)` hold while $\xi < 0$, and `Papers.arxiv_2203_16438.errata_naXi_denom_discrepancy` records the denominator difference. `Papers.arxiv_2203_16438.naXi_pos_iff` establishes the sharp necessary and sufficient positivity threshold
     $$0 < \zeta < \frac{\Delta T(1 - \gamma\beta)}{\gamma\bigl(\Delta T(1 + \beta - \gamma\beta) + \beta\bigr)},$$
     under which `Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence` (`Theorem 4.1`, labeled Theorem 2 in Section 4) holds unconditionally.

5. **Explicit bounded-regressor hypothesis, supremum normalization, and division-free step-size guard (`Section 2`, `main.tex:116`; `Theorem 3.1`, `main.tex:196, 203, 223-227`; `Theorem 4.1`, `main.tex:370, 402-406`)**:
   - *Compiled text*: `Theorem 3.1` and `Theorem 4.1` define $\epsilon_1, \epsilon_2 = \epsilon / \max_k\{\sqrt{\mathcal{N}_k}\}$ under the standing BIBO stability assumption of Section 2, and `Eq. (14)` (`main.tex:203`) writes $0 < \eta < \epsilon_1 / (\gamma |1 - \beta|)$ alongside $0 < \beta < 2$.
   - *Formalization*: `Papers.arxiv_2203_16438.heavyBall_bounded_and_exp_convergence` (`Theorem 3.1`) and `Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence` (`Theorem 4.1`) state `Memℓp φ ∞` explicitly (proved from BIBO plant bounds in `Papers.arxiv_2203_16438.memℓp_infty_plantRegressor_of_bibo`), use `sSup` (`Optimization.supSqrtNormalizingSignal`) in place of $\max_k$ (since the supremum over $k \in \mathbb{N}$ need not be attained), and write `γ * η * |1 - β| < hbEps1 φ ε` in `Theorem 3.1` so that $\beta = 1$ avoids division by zero (`Papers.arxiv_2203_16438.hb_eta_cond_iff_div` establishes equivalence with `Eq. (14)` for all $\beta \neq 1$).

## Source & Attribution

- **Title**: *Accelerated Performance and Accelerated Learning with Discrete-Time High-Order Tuners*
- **Author(s)**: Yingnan Cui, Anuradha M. Annaswamy
- **Copyright**: Copyright © 2022 Yingnan Cui, Anuradha M. Annaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16438 (`arXiv:2203.16438v3`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2203_16438` on top of the reusable persistent-excitation and blockwise-descent infrastructure in `PaperLib.Optimization.Control.PersistentExcitation`:

- `Papers/arxiv_2203_16438/Formulation.lean` — Section 2 problem statement: discrete-time nonlinear plant model, linear regression parameterization, output prediction error, instantaneous squared loss and its Fréchet gradient, normalized gradient descent stability, and persistent excitation.
- `Papers/arxiv_2203_16438/HeavyBall.lean` — Section 3 Heavy Ball high-order tuner: second-order momentum form, coupled first-order realization, quadratic Lyapunov function, one-step dissipation, sliding-window contraction (`Eqs. (16)–(21)`), and **Theorem 3.1** (labeled Theorem 1 in Section 3, `Eq. (15)`, `Papers.arxiv_2203_16438.heavyBall_bounded_and_exp_convergence`).
- `Papers/arxiv_2203_16438/Nesterov.lean` — Section 4 Nesterov acceleration high-order tuner: classical update, stability-preserving two-state realization, one-step and sliding-window Lyapunov bounds, sharp threshold analysis for $\zeta$ and $\xi$ (`Eqs. (26)–(27)`), and **Theorem 4.1** (labeled Theorem 2 in Section 4, `Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence`).
- `Papers/arxiv_2203_16438/Simulations.lean` — Section 5 simulation regressors and hyperparameters, plus concrete intended-domain instantiations of Theorems 3.1 and 4.1 on `EuclideanSpace ℝ (Fin 2)` (`witness_theorem1_altBasis2`, `witness_theorem2_altBasis2`).
- `## Formalization Notes` — Compiled-source discrepancies and explicit domain guards identified and formalized with counterexamples.

## Scope & Verification

- Every theorem and lemma in the formalization is proved from first principles on `Mathlib` and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Section 5 plots are numerical trajectory illustrations; the formalization covers the exact mathematical definitions, regressors, hyperparameters, and non-excitation / $\ell^\infty$-boundedness properties of the simulation models alongside concrete finite-dimensional witnesses for Theorems 3.1 and 4.1.
