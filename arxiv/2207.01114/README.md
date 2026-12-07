# Evaluating Error Bound for Physics-Informed Neural Networks on Linear Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuheng Liu, Xiyue Huang, and Pavlos Protopapas, *Evaluating Error Bound for Physics-Informed Neural Networks on Linear Dynamical Systems* (`arXiv:2207.01114v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Evaluating Error Bound for Physics-Informed Neural Networks on Linear Dynamical Systems*
- **Author(s)**: Shuheng Liu, Xiyue Huang, Pavlos Protopapas
- **Copyright**: Copyright © 2022 Shuheng Liu, Xiyue Huang, Pavlos Protopapas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01114 (`arXiv:2207.01114v1`); arXiv cs.NE (2022), submitted 2022-07-03
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib's calculus, interval integration, asymptotics, polynomial root factorization, and `PiLp` matrix operator norms together with `PaperLib.LinearAlgebra.JordanNormalForm.Decomposition`. The formalization covers all analytical propositions, intermediate derivations, and subinterval error bounds in `main.tex` (Section 5 empirical neural-network training curves and plots are experimental illustrations rather than mathematical theorems):

1. **Integrating Factor Identities & Analytical Solutions (`IntegratingFactor.lean`)**:
   - Closed-form constant-coefficient solution `exactFirstOrderSol` and perturbed-initial-condition solution `perturbedFirstOrderSol`.
   - General integrating factor integral representation `integratingFactor_sub_eq`, residual-integral error bounds (`norm_sub_le_integratingFactor_nonconst`, `norm_sub_le_integratingFactor_const`), triangle-inequality separation of initial-condition error (`norm_sub_exact_le_perturbed_add`), and asymptotic `O(ε t^m)` / `O(ε)` helpers.
2. **First-Order Linear ODEs with Constant Coefficients (Section 4.1, `FirstOrder.lean`)**:
   - Full Proposition (a)–(c) (`firstOrder_proposition` and regime theorems `firstOrder_abs_error_le_of_pos`, `firstOrder_rel_error_le_of_neg`, `firstOrder_abs_error_le_of_zero`, `firstOrder_rel_error_le_of_zero`, plus asymptotic `IsBigO` forms) for $u' + (\lambda + i\omega) u = f$ across $\lambda > 0$, $\lambda < 0$, and $\lambda = 0$, with concrete non-vacuity and sharpness witnesses.
3. **Higher-Order Linear ODEs with Constant Coefficients (Section 4.2 & Appendices A–B, `HigherOrder.lean`)**:
   - Polynomial differential operator `diffOp (charPolyOfCoeffs a)` and cascade factorization `cascadeOp` over the negated complex roots of $p_c(x) = x^n + a_{n-1}x^{n-1} + \dots + a_0$.
   - General `n`-th order error bounds `higherOrder_abs_error_le` and `higherOrder_abs_error_isBigO` (`O(ε t^m)` when all characteristic roots satisfy $\operatorname{Re}(z) \le 0$ and $m$ have $\operatorname{Re}(z) = 0$) via the general recurrence kernel `iteratedKernel`, equivalence with Appendix B's closed-form `distinctKernel` for pairwise distinct nonzero damping parameters (`distinctKernel_eq_iteratedKernel`), monotonicity, and `t → ∞` convergence to $\prod \lambda_j^{-1}$.
   - Second-order master formula `secondOrderMasterPhi` (`secondOrder_bound_of_pos`) and Appendix A limit derivations $\lambda_2 \to 0$ (`secondOrder_limit_lambda2_zero`) and $\lambda_1 \to 0$ (`secondOrder_limit_both_zero`).
4. **Systems of First-Order Linear ODEs with Constant Coefficients (Section 4.3 & Appendix C, `SystemODE.lean`)**:
   - Jordan chain error kernels `jordanErrH` and `jordanErrHSum`, integral recurrences, positivity and uniform $\sum_{j=1}^k \lambda^{-j}$ bounds for $\lambda > 0$, and Appendix C's $\lambda \to 0$ Taylor-remainder limits (`tendsto_jordanErrH_zero`, `tendsto_jordanErrHSum_zero`).
   - Reverse-induction error bounds along single Jordan blocks (`jordanBlock_error_le_of_pos`, `jordanBlock_error_le_of_zero`), full `L^p` (`1 ≤ p ≤ ∞`) system error bounds `systemODE_abs_error_le` and `systemODE_abs_error_isBigO`, existence wrapper `exists_jordanNormalMatrix_systemODE_abs_error_le` via `Matrix.exists_isSimilar_jordanNormalMatrix`, and right-diagonal condition-number refinement `systemODE_abs_error_le_condR` ($\mathrm{cond}^R(M)$ for diagonalizable systems).
5. **Nonconstant Coefficients & Domain Partitioning into Subintervals (Section 4.4, Section 4.5 & Appendix D, `NonconstantAndSubintervals.lean`)**:
   - General `t₀ : ℝ` error bound `nonconst_abs_error_isBigO` for $u' + (p(t) + i q(t)) u = f(t)$ when $p(t) \ge 0$ for sufficiently large $t$, together with the valid $t_0 = 0$ regime `nonconst_phi_bound_of_t₀_zero`.
   - Subinterval partitioning `IsPartitionOf`, local residual bounds (`firstOrder_subinterval_bound`), and mesh-refinement Riemann upper-sum convergence (`firstOrder_subinterval_tendsto_integral`), plus Appendix D's Fubini Green's-kernel bounds (`secondOrder_fubini_error_bound`, `secondOrder_subinterval_bound`, `secondOrder_subinterval_tendsto_integral`, `jordan3_component1_bound`, `jordanKernel_subinterval_bound`).

## Module Map

- [`Papers/arxiv-2207.01114.lean`](Papers/arxiv_2207_01114/): Root umbrella importing all five modules.
- [`IntegratingFactor.lean`](Papers/arxiv_2207_01114/IntegratingFactor.lean): Shared integrating factor identities, exact/perturbed solutions, and asymptotic helpers.
- [`FirstOrder.lean`](Papers/arxiv_2207_01114/FirstOrder.lean): Section 4.1 Proposition (a)–(c) and witnesses.
- [`HigherOrder.lean`](Papers/arxiv_2207_01114/HigherOrder.lean): Section 4.2 and Appendices A–B higher-order ODE bounds and kernels.
- [`SystemODE.lean`](Papers/arxiv_2207_01114/SystemODE.lean): Section 4.3 and Appendix C linear ODE system bounds in `L^p`.
- [`NonconstantAndSubintervals.lean`](Papers/arxiv_2207_01114/NonconstantAndSubintervals.lean): Section 4.4, Section 4.5, Appendix D subinterval bounds, and counterexamples for formalization notes.
- [Formalization Notes](#formalization-notes): Notes on statement discrepancies in the source preprint.

## Formalization Notes

The following statement discrepancies were identified in `main.tex` (`arXiv:2207.01114v1`, submitted 2022-07-03) during formalization:

1. **Implicit $t_0 = 0$ assumption in the Section 4.4 proof (`main.tex:415-435`, unlabeled displays at `main.tex:416, 420, 425, 430, 434`)**:
   - *Source statement*: In the proof of Section 4.4 (`section:nonconstant`), the intermediate steps write $\int_{t_0}^t e^{P(\tau)}\,\mathrm{d}\tau = t e^{P(t)} + \phi(t)$ with $\phi(t) := \int_{t_0}^t (e^{P(\tau)} - e^{P(t)})\,\mathrm{d}\tau$ and deduce $|u(t) - u^*(t)| \le \varepsilon t (1 + M)$ where $M = \max_{\tau \in [t_0, t']} \frac{\phi(\tau)}{\tau e^{P(\tau)}}$.
   - *Discrepancy*: For general initial time $t_0 \neq 0$, $\int_{t_0}^t e^{P(\tau)}\,\mathrm{d}\tau = (t - t_0) e^{P(t)} + \int_{t_0}^t (e^{P(\tau)} - e^{P(t)})\,\mathrm{d}\tau$, so the $-t_0 e^{P(t)}$ boundary term is omitted. At $t_0 = 1$, $t' = 2$, $p \equiv 0$, $q \equiv 0$, $f \equiv 0$, $u^*(t) \equiv 1$, $u(t) = 1 + (t - 1)$, $\varepsilon = 1$, and $t = 3$, all hypotheses of Section 4.4 hold and $\|u(3) - u^*(3)\| = 2$, whereas $M = \sup_{\tau \in [1, 2]} (-1 / \tau) = -1/2$ gives $\varepsilon t (1 + M) = 3/2 < 2$ (`errata_nonconstant_proof_t0_nonzero_counterexample` in `Papers/arxiv-2207.01114/NonconstantAndSubintervals.lean`). The proposition itself holds for arbitrary $t_0 \in \mathbb{R}$ (`nonconst_abs_error_isBigO` via `nonconst_abs_error_le_of_eventually_nonneg`), and the $\phi(t)$ proof holds in the $t_0 = 0$ regime (`nonconst_phi_bound_of_t₀_zero`).

2. **Omitted $- t_0$ shift and distinct/nonzero eigenvalue assumptions in Section 4.2 and Appendices A–B (`main.tex:255-274, 613-650`, `eq:2nd-order-bound-master` at `main.tex:256`, `eq:2nd-order-lambda2=0` at `main.tex:265`, `eq:2nd-order-lambda1=lambda2=0` at `main.tex:272`, Appendix A at `main.tex:615-630`, and Appendix B at `main.tex:637, 647`)**:
   - *Source statement*: `eq:2nd-order-bound-master` (`main.tex:256`), `eq:2nd-order-lambda2=0` (`main.tex:265`), and `eq:2nd-order-lambda1=lambda2=0` (`main.tex:272`) in Section 4.2 and Appendix A (`appendix:2nd-order-limit-derivation`, `main.tex:615-630`, where `main.tex:615-616` also drop $t$ in $e^{-\lambda_2}$ and $e^{-\lambda_1}$ before restoring $t$ at `main.tex:617`) write $t$ instead of $t - t_0$. Additionally, Appendix B (`appendix:higher-order-proof`, `main.tex:637, 647`) defines $\phi_n(t; \lambda_{1:n})$ using denominators $\lambda_j \prod_{j \neq k} (\lambda_j - \lambda_k)$.
   - *Discrepancy*: Replacing $t - t_0$ by $t$ implicitly assumes $t_0 = 0$: at $t_0 = -1$, $\lambda_1 = \lambda_2 = 0$, $u^*(t) \equiv 1$ ($u_0^* = 1 \neq 0$), $u(t) = 1 + (t + 1)^2 / 2$, and $\varepsilon = 1$, we have $\|u(0) - u^*(0)\| = 1/2$ whereas $\varepsilon t^2 / 2 = 0$ at $t = 0$ (`errata_secondOrder_t0_nonzero_counterexample` in `Papers/arxiv-2207.01114/NonconstantAndSubintervals.lean`). Moreover, the closed-form quotient formula for $\phi_n$ requires pairwise distinct nonzero real parts $\lambda_k$. The formalization defines the general kernel `iteratedKernel` via the integral recurrence (`main.tex:642`) with no distinctness or nonvanishing restriction (`higherOrder_abs_error_le`, `higherOrder_abs_error_isBigO`), shifts all formulas cleanly by $t - t_0$, and proves agreement with `distinctKernel` whenever the $\lambda_k$ are pairwise distinct and nonzero (`distinctKernel_eq_iteratedKernel`).

3. **Summation index typo in $H_k(t; \lambda)$ (`main.tex:312-316, 690`, `eq:h-H-definition` at `main.tex:315` and Appendix C at `main.tex:690`)**:
   - *Source statement*: `eq:h-H-definition` (`main.tex:315`) and Appendix C (`main.tex:690`) write $H_k(t; \lambda) := \sum_{j=1}^k h_k(t; \lambda)$ (repeating the fixed index $k$) and state $H_k(t; \lambda) < \sum_{j=1}^k \lambda^{-j}$ for $\lambda > 0$.
   - *Discrepancy*: With fixed index $k$, the sum evaluates to $k \, h_k(t; \lambda)$ rather than $\sum_{j=1}^k h_j(t; \lambda)$. For $k = 2$, $\lambda = 1/2$, and $t_0 = 0$, $2 \, h_2(t; 1/2) \to 8$ as $t \to \infty$, exceeding $\sum_{j=1}^2 (1/2)^{-j} = 6$ (`errata_jordanErrHSum_typo_counterexample` in `Papers/arxiv-2207.01114/NonconstantAndSubintervals.lean`). Using the intended cumulative sum `jordanErrHSum k lam t₀ t = ∑ j ∈ Finset.Icc 1 k, jordanErrH j lam t₀ t`, all bounds and limits in Section 4.3 and Appendix C hold (`jordanErrHSum_lt_sum_inv_pow`, `tendsto_jordanErrHSum_zero`, `systemODE_abs_error_le`).

4. **Diagonalizability requirement for right-diagonal scaling $\mathrm{cond}^R(M)$ (`main.tex:384-386`, Section 4.3)**:
   - *Source statement*: Following `eq:system-u-bound` (`main.tex:380-383`), Section 4.3 notes that the generalized eigenvector matrix $M$ can be replaced by $M D$ for a diagonal matrix $D \in \mathbb{C}^{n \times n}$, tightening $\mathrm{cond}(M)$ to $\mathrm{cond}^R(M) := \inf_{D \text{ diagonal}} \mathrm{cond}(M D)$.
   - *Discrepancy*: For a non-trivial Jordan block of size $r_k \ge 2$, conjugating $J = M^{-1} A M$ by an arbitrary invertible diagonal matrix $D$ rescales the superdiagonal entry $1$ to $d_{i+1} / d_i$ and therefore fails to preserve the Jordan canonical form $J$ whenever $D$ is not scalar on each block (`errata_jordan_right_diag_counterexample` in `Papers/arxiv-2207.01114/SystemODE.lean` exhibits `D = diag(1, 2)` on `upperJordanBlock 2 1` with `D⁻¹ J D ≠ J`). Consequently, `systemODE_abs_error_le_condR` carries the mathematically necessary diagonalizability hypothesis `(hr1 : ∀ k : Fin m, r k = 1)`, under which every invertible diagonal matrix commutes with $J$, while `systemODE_abs_error_le` and `systemODE_abs_error_isBigO` hold for arbitrary Jordan block sizes.

5. **Typographical entries in Section 5 experimental tables (`main.tex:503-506, 576-577`, Tables 1 and 2)**:
   - *Source statement*: Table 1 (`tab:higher-order-constant`, `main.tex:503-506`) writes $u'' + 3u' + 4u = f$ in rows 5–8 alongside exact solutions $e^{-t} + e^{-3t} + \dots$, and Table 2 (`tab:first-order-nonconstant`, `main.tex:576-577`) writes single-interval bounds $\varepsilon \frac{t - \cos t}{\sin t + 1}$ in row 3 and $\varepsilon \frac{e^t}{e^t + 1}$ in row 4.
   - *Discrepancy*: In Table 1 rows 5–8, the forcing terms and exact solutions correspond to $u'' + 4u' + 3u = f$ (`main.tex:487`). In Table 2 row 3 ($p(t) = \cos t (1 + \sin t)^{-1}$ on $[0, 3]$), $e^{-P(t)} \int_0^t e^{P(\tau)}\,\mathrm{d}\tau = \frac{t - \cos t + 1}{\sin t + 1}$ (the printed numerator omits $+ 1$, giving $-1 < 0$ at $t = 0$); in row 4 ($p(t) = (t+2)(t+1)^{-1}$ on $[0, 3]$), $e^{-P(t)} \int_0^t e^{P(\tau)}\,\mathrm{d}\tau = \frac{e^{-t}}{t+1} \int_0^t (\tau + 1) e^\tau\,\mathrm{d}\tau = \frac{t}{t + 1}$ rather than $\frac{e^t}{e^t + 1}$.
