# Incorporating History and Deviations in Forward--Backward Splitting (`arXiv:2208.05498v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithms of *Incorporating History and
Deviations in Forward--Backward Splitting* by Hamed Sadeghi, Sebastian Banert, and Pontus
Giselsson (`arXiv:2208.05498v2`).

## Formalization Notes

The notes below record localized statement discrepancies encountered while formalizing
Hamed Sadeghi, Sebastian Banert, and Pontus Giselsson, *Incorporating History and Deviations in
Forward--Backward Splitting*, `arXiv:2208.05498v2` (`ms_revision1.tex`,
submitted 2022-08-10). For each item, all standing and local hypotheses of the source statement are
satisfied in a compiling Lean 4 counterexample on canonical carriers, and the intended sharp result
is proved under standard Lean axioms.

---

### 1. Existential Opial Weak Limit vs. Arbitrary Initial Solution $x^\star \in \mathrm{zer}(A + C)$

- **Source location**: Theorem 3, items (vii) and (viii),
  `ms_revision1.tex` lines 917 and 930--931 (and similarly the final sentence of the Section 5
  remark, `ms_revision1.tex` lines 1215--1216).
- **Source wording**: Theorem 3 fixes an arbitrary solution $x^\star \in \mathrm{zer}(A + C)$ at
  the outset (`let x^\star \in \mathrm{zer}(A + C)`) for the Lyapunov function $V_n$ and states in
  parts (vii) and (viii) that $p_n \rightharpoonup x^\star \in \mathrm{zer}(A + C)$.
- **Note**: When $\mathrm{zer}(A + C)$ contains more than one element, Opial's lemma yields
  weak convergence of $(p_n)$ to *some* solution $\bar{x} \in \mathrm{zer}(A + C)$ (determined by
  the trajectory), which need not coincide with the arbitrarily chosen reference point $x^\star$.
  On $H = \mathbb{R}$ with $M = \mathrm{Id}$, $A = 0$, $C = 0$, $x_0 = 0$, constant $\gamma_n = 1$,
  $\lambda_n = 1$, $\hat{\beta} = 1$, $u_n = v_n = 0$, and $\epsilon_0 = \epsilon_1 = 1/2 > 0$,
  choosing $x^\star = 1 \in \mathrm{zer}(A + C) = \mathbb{R}$ gives $p_n = 0$ for every $n \in \mathbb{N}$,
  which converges to $0 \in \mathrm{zer}(A + C)$ rather than $x^\star = 1$.
- **Counterexample**: `Papers.arxiv_2208_05498.erratum_convergence_arbitrary_xs_counterexample`
  in [`Convergence.lean`](Papers/arxiv_2208_05498/Convergence.lean).
- **Formalization**: `convergence_weak_of_bddAbove`, `convergence_weak_of_const_lam`, and
  `thm_convergence` in [`Convergence.lean`](Papers/arxiv_2208_05498/Convergence.lean) (as well as
  `scP_weak_convergence_of_tendsto_metricNorm` in [`SpecialCases.lean`](Papers/arxiv_2208_05498/SpecialCases.lean)) prove
  weak convergence toward an existentially quantified solution
  `xBar ∈ zeroSet (opAdd A (ofFun C))`.

---

### 2. Upper-Bound Inequality `≤` vs. Equality `=` in the Relaxation-Sequence Bound (Section 5, Proposition 2)

- **Source location**: Section 5, displayed relaxation-sequence bound preceding Proposition 2
  (`ms_revision1.tex`, lines 1052 and 1066).
- **Source wording**: The displayed bound preceding Proposition 2 writes
  $$\lambda_n \le \lambda_{n+1} \le \lambda_n + \lambda_0 - \frac{\epsilon_1}{\gamma}
    = (2 + n)\lambda_0 - (n + 1)\frac{\epsilon_1}{\gamma},$$
  and Proposition 2 asserts that this bound holds with $\epsilon_1 = 0$ under
  Assumption 3 and for some $\epsilon_1 > 0$ when $f'(0) < 1$.
- **Note**: Telescoping $\lambda_k - \lambda_{k-1} \le \lambda_0 - \epsilon_1 / \gamma$
  from $\lambda_0$ gives $\lambda_n + \lambda_0 - \epsilon_1 / \gamma \le (2 + n)\lambda_0 -
  (n + 1)(\epsilon_1 / \gamma)$, with equality for all $n \in \mathbb{N}$ only when $\lambda_n$ is
  affine with slope $\lambda_0 - \epsilon_1 / \gamma$. At $\epsilon_1 = 0$, $f \equiv 1$ gives
  $2\lambda_0 \neq 3\lambda_0$ at $n = 1$; for strictly concave $f(x) = (1 + x)^{1/2}$
  ($f'(0) = 1/2 < 1$), no $\epsilon_1 \in \mathbb{R}$ makes equality hold across all $n \in \mathbb{N}$.
- **Counterexample**: `Papers.arxiv_2208_05498.erratum_lambda_bounds_eq_counterexample` in
  [`LambdaSeq.lean`](Papers/arxiv_2208_05498/LambdaSeq.lean).
- **Formalization**: `lambda_assumption_holds_zero` and `lambda_assumption_holds_pos` in
  [`LambdaSeq.lean`](Papers/arxiv_2208_05498/LambdaSeq.lean) establish both $\lambda_{n+1} \le \lambda_n + \lambda_0 -
  \epsilon_1 / \gamma$ and $\lambda_{n+1} \le (2 + n)\lambda_0 - (n + 1)(\epsilon_1 / \gamma)$.

---

### 3. Omitted $(\lambda_{n+1} / \lambda_n)^2$ Factor in Parallel-Safeguarding Proposition 3(i)--(ii)

- **Source location**: Proposition 3, items (i) and (ii),
  `ms_revision1.tex` lines 1115--1121, and proof step at line 1172.
- **Source wording**: Under Assumption 4 (which requires only
  $\kappa_n^2 \le 1 - \epsilon_0$ with $\epsilon_0 \ge 0$), Proposition 3 claims (i) the global
  residual bound $\le \frac{2\|y_0 - x^\star\|_M^2}{(4 - \gamma\hat{\beta} - 2\lambda_0)\lambda_0 f(n)^2}$
  and (ii) summability $\sum_{n=0}^\infty \|p_n - y_n\|^2 < \infty$ whenever $\hat{\beta} > \beta$
  and $f'(0) < 1$.
- **Note**: In the proof of Proposition 3 at `ms_revision1.tex` line 1172, the denominator
  $\lambda_{n+1} + \mu_{n+1} = \lambda_{n+1}^2 / \lambda_0$ is replaced by $\lambda_n^2 / \lambda_0$.
  Retaining $\lambda_{n+1}^2 / \lambda_0$ yields the safeguarding ratio
  $\zeta_{n+1} = (\lambda_{n+1} / \lambda_n)^2 \kappa_n^2 = (f(n+1) / f(n))^2 \kappa_n^2$, which
  can exceed $1$ when $f$ grows and $|\kappa_n|$ is close to $1$:
  - For part (i), on $H = \mathbb{R}$ with $M = \mathrm{Id}$, $A = N_{\{0\}}$, $C = 0$,
    $f(x) = 1 + x$, $\lambda_0 = 1/2$, $\gamma = 1$, $\hat{\beta} = 1/2$, $x_0 = 1$, and constant
    $\kappa_n = 9/10$ (even with strict margin $\epsilon_0 = 19/100 > 0$), the claimed bound at
    $n = 2$ is $8/45$, whereas the actual squared residual norm is $(-2173/4800)^2 = 4721929/23040000 > 8/45$.
  - For part (ii), on $H = \mathbb{R}$ with $M = \mathrm{Id}$, $A = 0$, $C = \mathrm{Id}$
    ($\beta = 1$), $\hat{\beta} = 2 > \beta$, $f(x) = 1 + x/2$ ($f'(0) = 1/2 < 1$),
    $\lambda_0 = 1/2$, $\gamma = 1$, $\epsilon_0 = 0$, $\kappa_n = 1$, and $x_0 = 1$, the iterates
    satisfy $p_n = 0$ and $y_{2(k+3)}^2 \ge \frac{1}{72(k + 4)}$, so $\sum_{n=0}^\infty \|p_n - y_n\|^2$
    diverges by comparison with the harmonic series.
  - Note that part (iii) of Proposition 3 ($f'(0) = 0$, so $f \equiv 1$ and $f(n+1)/f(n) = 1$) and
    all of Proposition 5 (where $\kappa_n = \frac{f(n+1) - 1}{f(n+1)}$
    gives $(f(n+1)/f(n))^2 \kappa_n^2 = ((f(n+1) - 1)/f(n))^2 \le 1$ by concavity of $f$) hold
    without modification.
- **Counterexamples**: `Papers.arxiv_2208_05498.erratum_prop_convergence_sc_i_counterexample` and
  `Papers.arxiv_2208_05498.erratum_prop_convergence_sc_ii_counterexample` in
  [`MinimaxAndCounterexamples.lean`](Papers/arxiv_2208_05498/MinimaxAndCounterexamples.lean).
- **Formalization**: `sc_residual_bound`, `prop_convergence_sc_i`, `prop_convergence_sc_ii`,
  `sc_residual_tendsto_zero_of_summable`, and `scP_weak_convergence_of_tendsto_metricNorm` in
  [`SpecialCases.lean`](Papers/arxiv_2208_05498/SpecialCases.lean) include the sharp weighted safeguarding hypothesis
  `∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1`.

---

### 4. Nonlinear Operator Difference $C p_n - C y_n$ vs. $-C(y_n - p_n)$ in Section 5 Remark

- **Source location**: Remark following Proposition 3, `ms_revision1.tex` lines 1210--1215.
- **Source wording**: Writes $(A + C)p_n \ni \frac{1}{\gamma} M(y_n - p_n) - C(y_n - p_n)$ and
  concludes $M(y_n - p_n) - C(y_n - p_n) \to 0$ as $n \to \infty$ by Lipschitz continuity of $C$.
- **Note**: Adding $C p_n$ to $\frac{1}{\gamma} M(y_n - p_n) - C y_n \in A p_n$ gives
  $\frac{1}{\gamma} M(y_n - p_n) + (C p_n - C y_n) \in (A + C) p_n$, which equals
  $\frac{1}{\gamma} M(y_n - p_n) - C(y_n - p_n)$ when $C$ is linear, but not for general
  $(1/\beta)$-cocoercive operators (e.g., affine $C(x) = x - 1$ on $\mathbb{R}$ initialized at the
  solution $x_0 = 1$, where $y_n = p_n = 1$ for all $n$ while $-C(y_n - p_n) = -C(0) = 1 \neq 0$).
- **Counterexample**: `Papers.arxiv_2208_05498.erratum_remark_scP_affine_shift_counterexample` in
  [`MinimaxAndCounterexamples.lean`](Papers/arxiv_2208_05498/MinimaxAndCounterexamples.lean).
- **Formalization**: `scP_mem_opAdd` and `sc_residual_tendsto_zero_of_summable` in
  [`SpecialCases.lean`](Papers/arxiv_2208_05498/SpecialCases.lean) use `C p_n - C y_n`.

---

### 5. Metric Inverse $M^{-1}$ in the Preconditioned Halpern Operator (Section 5.2.1)

- **Source location**: Section 5.2.1,
  `ms_revision1.tex` lines 1591--1595.
- **Source wording**: Specializing $p_n = (M + \gamma A)^{-1}(M - \gamma C) y_n$ to $A = 0$,
  $\hat{\beta} = \beta$, and $\gamma\beta = 2$, the text writes $p_n = (M - \frac{2}{\beta} C) y_n$
  and states that $N := M - \frac{2}{\beta} C$ is nonexpansive with respect to $\|\cdot\|_M$.
- **Note**: When $A = 0$, $(M + \gamma A)^{-1} = M^{-1}$, so
  $p_n = M^{-1}(M - \frac{2}{\beta} C) y_n = (I - \frac{2}{\beta} M^{-1} C) y_n$. When $M \neq I$
  (for instance on $H = \mathbb{R}$ with $M = 4\,\mathrm{Id}$, $C = \mathrm{Id}$, $\beta = 4$, and
  $\gamma = 1/2$), $M - \frac{2}{\beta} C = \frac{7}{2}\mathrm{Id}$ neither equals the
  forward--backward step $\frac{7}{8}\mathrm{Id}$ nor is $\|\cdot\|_M$-nonexpansive.
- **Counterexample**: `Papers.arxiv_2208_05498.erratum_halpern_raw_operator_counterexample` in
  [`AcceleratedAndHalpern.lean`](Papers/arxiv_2208_05498/AcceleratedAndHalpern.lean).
- **Formalization**: `halpernOp`, `precondFBStep_zero_eq_halpernOp`,
  `isMetricNonexpansive_halpernOp`, `accelFB_halpern_eq_halpernIter`, and
  `accelFB_halpern_residual_bound` in [`AcceleratedAndHalpern.lean`](Papers/arxiv_2208_05498/AcceleratedAndHalpern.lean)
  define $N = I - \frac{2}{\beta} M^{-1} C$ (with `halpernOp_id_eq` recovering $I - \frac{2}{\beta} C$
  when $M = I$).

## Source & Attribution

- **Title**: *Incorporating History and Deviations in Forward--Backward Splitting*
- **Author(s)**: Hamed Sadeghi, Sebastian Banert, Pontus Giselsson
- **Copyright**: Copyright © 2022 Hamed Sadeghi, Sebastian Banert, Pontus Giselsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05498 (`arXiv:2208.05498v2`, submitted 2022-08-10); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 2--5 and 7 of `arXiv:2208.05498v2` together with the
  analytical minimax formulation and convergence guarantees of Section 6 on general real Hilbert
  spaces `H` equipped with a canonical symmetric strongly positive metric operator
  `MonotoneOperator.IsMetricOperator M lMin lMax`.
- **Empirical benchmark boundary**: Only the numerical floating-point trajectory plots and
  iteration-count tables in Section 6 (Figures 1--3 and Tables 1--3) are outside formal theorem
  scope.
- **Statement repairs**: Five localized statement discrepancies in `arXiv:2208.05498v2` (such as
  an omitted $(\lambda_{n+1}/\lambda_n)^2$ factor in the parallel-safeguarding bound of
  Proposition 3 and an omitted $M^{-1}$ factor in the preconditioned Halpern operator of
  Section 5.2.1) are documented with compiling counterexamples and sharp amended theorems in
  `## Formalization Notes`.

## Module Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2208_05498` and are
re-exported by [`Papers/arxiv_2208_05498.lean`](Papers/arxiv_2208_05498/):

| Module | Source sections | Mathematical content |
|:--- |:--- |:--- |
| [`Prelims.lean`](Papers/arxiv_2208_05498/Prelims.lean) | Sections 2, 3, 4.0, 7 | Dual-metric Lipschitz and $(1/\beta)$-cocoercive operators (`IsDualMetricLipschitz`, `IsDualMetricCocoercive`), maximal monotonicity of $A + C$, Algorithm 1 (`algState`, `algX`, `algY`, `algZ`, `algP`, `algEll`, `algSafeguardedAt`, `algPhi`, `algLyap`), Proposition 6 (`prop_parameters_i`--`iii`), Lemma 2 (`lemma_ell_n_eq_ii`--`iii`), and Theorem 1 (`lyapunov_identity`). |
| [`Convergence.lean`](Papers/arxiv_2208_05498/Convergence.lean) | Section 4 | Assumption 2 (`ParametersAssum`), Remark 1 (`theta_help_bound`, `htheta_help_bound`, `gamma_le_two_sub_div_beta`), closed-form quadratic-$\mu$ coefficients, Proposition 1 (`lower_bounds_on_coefficients`), Theorem 2 (`lyapunov_ineq`, `thm_LP_ineq`), Lemma 1 (`boundedness_of_coefficients`), and Theorem 3 (`thm_convergence`, including weak convergence via Opial's principle). |
| [`LambdaSeq.lean`](Papers/arxiv_2208_05498/LambdaSeq.lean) | Section 5.0 | Concave non-decreasing relaxation generators (`LambdaSeqAssum`), Proposition 2 (`lambda_assumption_holds_zero`, `lambda_assumption_holds_pos`), and Example 1 (`lambdaSeqAssum_rpow`, `lambdaSeqAssum_one_add`, `eq_zero_of_linear_lambda_bounds`, `lambdaSeqAssum_log`, `lambdaSeqAssum_const_one`). |
| [`SpecialCases.lean`](Papers/arxiv_2208_05498/SpecialCases.lean) | Sections 3.1, 5.1, 5.2 | Parallel-safeguarding algorithm (`scState`, `sc_eq_alg`, `sc_algSafeguardedAt`), Assumption 4 (`SpecialCaseParamsAssum`), Proposition 3 & Remark 2 (`prop_convergence_sc_i`--`iii`, `scP_mem_opAdd`, `sc_residual_tendsto_zero_of_summable`, `scP_weak_convergence_of_tendsto_metricNorm`), fixed-$\kappa$ specialization (`fixedKappaState`, `fixedKappa_weak_convergence`), $x_n$-free equivalence (`prop_algs_equal_with_without_xn`), and Proposition 5 (`tunableFBState`, `prop_convergence_tunable_FB_i`--`iii`). |
| [`AcceleratedAndHalpern.lean`](Papers/arxiv_2208_05498/AcceleratedAndHalpern.lean) | Section 5.2, 5.2.1 | Power-law relaxation $\lambda_n = (1 - \gamma\hat{\beta}/4)^e (1 + n)^e$ and Corollary 1 (`cor_convergence_tunable_FB_exp_e`), accelerated forward--backward (`accelFBState`, `accelFB_residual_bound`), Kim's accelerated proximal point method (`accelPPM_updates`, `accelPPM_residual_bound`), and Lieder's preconditioned Halpern iteration (`halpernOp`, `accelFB_halpern_eq_halpernIter`, `accelFB_halpern_residual_bound`). |
| [`MinimaxAndCounterexamples.lean`](Papers/arxiv_2208_05498/MinimaxAndCounterexamples.lean) | Section 6 & witnesses | Planar skew-symmetric minimax problem $\max_y \min_x xy$ on `EuclideanSpace ℝ (Fin 2)` (`minimaxPayoff`, `IsMinimaxSaddlePoint`, `minimaxSkewOp`, `minimax_fixedKappa_tendsto_zero`, `minimax_tunableFB_convergence`), anisotropic multivalued constrained joint non-vacuity witness (`exists_anisotropic_constrained_joint_nonvacuity_witness`), and parallel-safeguarding counterexamples. |

## Reusable `PaperLib` Prerequisites

General paper-independent monotone-operator theory used by this formalization is developed in:

- `PaperLib.Optimization.MonotoneOperator.MetricInverse`: Lax--Milgram invertibility of
  symmetric strongly positive metric operators (`metricEquiv`, `metricInv`), inverse metric
  spectral bounds (`isMetricOperator_metricInv`), and $M$-weighted Lipschitz, monotone,
  cocoercive, and extended $\theta$-averaged operators.
- `PaperLib.Optimization.MonotoneOperator.PreconditionedForwardBackward`: $M$-weighted Browder
  demiclosedness, Opial's weak convergence principle, Krasnosel'skiĭ--Mann convergence, maximal
  monotonicity of Lipschitz monotone perturbations, and preconditioned forward--backward splitting
  (`precondFBStep`).
