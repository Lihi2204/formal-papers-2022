# Formalization of `arXiv:2207.05597`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mengmeng Song, Yong Xia, and Jinyang Zheng, *On globally solving nonconvex trust region subproblem via projected gradient method* (`arXiv:2207.05597v1`).

## Formalization Notes

The notes below record minor statement discrepancies between the compiled LaTeX source (`TRS_Solving_0711.tex`, `arXiv:2207.05597v1`, submitted 2022-07-12) and the Lean 4 formalization.

### 1. Exponent in the Linear Convergence Rate of Lemma 2.2

- **Source location**: `TRS_Solving_0711.tex:225-232` (Lemma 2.2, citing Jiang and Li 2022, Theorem 5.1).
- **Source statement**: For all $k \ge K$, where $K$ is the index after which $\{x^k\}_{k \ge K} \subset B(x^*, \epsilon)$, the well-case linear convergence bound is printed as
  $$f(x^k) - f^* \le \left(\frac{M^2}{M^2 + 1}\right)^k (f(x^K) - f^*), \quad \forall k \ge K.$$
- **Note**: At $k = K$, whenever $f(x^K) > f^*$ and $K \ge 1$ (since $0 < M^2 / (M^2 + 1) < 1$ for $M > 0$), the right-hand side is strictly smaller than $f(x^K) - f^*$, contradicting the inequality at $k = K$. Both the parallel ill-case bound on line 226 (which uses $(k - K)$) and Theorem 5.1 of Jiang and Li (2022) use the elapsed iteration count $k - K$ after entering the local neighborhood $B(x^*, \epsilon)$:
  $$f(x^k) - f^* \le \left(\frac{M^2}{M^2 + 1}\right)^{k - K} (f(x^K) - f^*), \quad \forall k \ge K.$$
- **Concrete illustration**: Take $n = 1$, $H = (1)$, $c = 0$, $L = 1$, $\eta = 1 / 2$, and $x^0 = 1$, so $f(x) = \frac{1}{2} x^2$, $f^* = 0$, $x^k = 2^{-k} \to 0$, and all hypotheses of Lemma 2.2 (including the well case) hold. For any $M > 0$ and any $K > 0$, $0 < \left(\frac{M^2}{M^2 + 1}\right)^K < 1$ and $f(x^K) - f^* = \frac{1}{2} \cdot 4^{-K} > 0$, so at $k = K$,
  $$\left(\frac{M^2}{M^2 + 1}\right)^K (f(x^K) - f^*) < f(x^K) - f^*.$$
  This counterexample is formalized in [`jiang_li_local_convergence_rate_raw_exponent_false`](Papers/arxiv_2207_05597/LocalConvergenceRates.lean).
- **Formalization resolution**: [`jiang_li_local_convergence_rate`](Papers/arxiv_2207_05597/LocalConvergenceRates.lean) formalizes the corrected exponent `k - K` with the problem-and-stepsize rate constant $M > 0$ quantified uniformly outside the sequence, limit point $x^*$, and neighborhood radius $\epsilon$ (matching the ill-case display at `TRS_Solving_0711.tex:226` and Theorem 5.1 of Jiang and Li 2022).

### 2. Eigenvector Sign Alignment in the Recovery Formula of Lemma 3.1

- **Source location**: `TRS_Solving_0711.tex:302-308` (Lemma 3.1, citing Flippo and Jansen 1996, Theorem 1).
- **Source statement**: Suppose $\lambda_1 < 0$ and let $v_1$ be the corresponding eigenvector of $H$. Then from any optimal solution $\tilde x$ of the convex relaxation `(C)`, a global minimizer $x^*$ of `(TRS)` is recovered by
  $$x^* = \tilde x + \frac{\sqrt{(\tilde x^T v_1)^2 - v_1^T v_1 (\tilde x^T \tilde x - 1)} - \tilde x^T v_1}{v_1^T v_1} v_1.$$
- **Note**: Because $v_1$ is only specified up to sign, if $\tilde x$ lies on the boundary $\|\tilde x\| = 1$ with positive KKT multiplier $\lambda > 0$ (so $\lambda (\tilde x^T v_1) + c^T v_1 = 0$) and $c^T v_1 > 0$, then $\tilde x^T v_1 < 0$ and the formula adds $-\frac{2\tilde x^T v_1}{\|v_1\|^2} v_1$, reflecting $\tilde x$ to a non-optimal point. Requiring $c^T v_1 \le 0$ (which can always be ensured by replacing $v_1$ with $-v_1$, without excluding any `(TRS)` instance) resolves this sign ambiguity.
- **Concrete illustration**: Take $n = 1$, $H = (-1)$, and $c = (1)$. Then $\lambda_1 = -1 < 0$, the convex relaxation `(C)` has objective $x - \frac{1}{2}$ on $[-1, 1]$ with unique optimal solution $\tilde x = (-1)$, and $v_1 = (1)$ is a $\lambda_1$-eigenvector with $c^T v_1 = 1 > 0$. Applying the printed recovery formula gives $x^* = (1)$ with objective $q(1) = \frac{1}{2} > -\frac{3}{2} = q(-1)$. This counterexample is formalized in [`isTrsGlobalMin_recovery_of_convexReform_unaligned_false`](Papers/arxiv_2207_05597/LiftedReformulation.lean).
- **Formalization resolution**: [`isTrsGlobalMin_recovery_of_convexReform`](Papers/arxiv_2207_05597/LiftedReformulation.lean) includes the sign-alignment hypothesis `dotProduct c v1 ≤ 0`, and [`trsOptVal_eq_convexReformOptVal`](Papers/arxiv_2207_05597/LiftedReformulation.lean) aligns any $\lambda_1$-eigenvector via negation when needed.

### 3. Descent Constant in Proposition 4.1(i)

- **Source location**: `TRS_Solving_0711.tex:682-703` (Proposition 4.1(i)).
- **Source statement**: In the proposition display (`TRS_Solving_0711.tex:687-689`), the one-step `(GPG)` descent inequality is printed as
  $$h(x^{k+1}) - h(x^k) \le \frac{1}{\eta_e}\left(\|x^{k+1} - s^k\|^2 - \|x^k - s^k\|^2\right) \le 0,$$
  whereas the paper's own proof (`TRS_Solving_0711.tex:700`) derives the factor $\frac{1}{2\eta_e}$ instead of $\frac{1}{\eta_e}$.
- **Note**: Because $\|x^{k+1} - s^k\|^2 - \|x^k - s^k\|^2 \le 0$, replacing the positive factor $\frac{1}{2\eta_e}$ by $\frac{1}{\eta_e}$ produces a strictly smaller (invalid) upper bound whenever the step moves to a point with strictly smaller distance to $s^k$.
- **Concrete illustration**: Take $E = \mathbb{R}$, $Q = \{x \in \mathbb{R} \mid x^2 - 1 = 0\} = \{-1, 1\}$, $h(x) = \frac{1}{2}(x - 1)^2$ ($L = 1$), $\eta_e = 1 \le 1/L$, and $x^0 = -1 \in Q$. Then $s^0 = x^0 - \eta_e \nabla h(x^0) = 1 \in Q$, so `(GPG)` steps to $x^1 = 1$, giving $h(x^1) - h(x^0) = -2$ while $\frac{1}{\eta_e}(\|x^1 - s^0\|^2 - \|x^0 - s^0\|^2) = -4 < -2$ (whereas $\frac{1}{2\eta_e}(-4) = -2$). This counterexample is formalized in [`gpgStep_descent_printed_const_false`](Papers/arxiv_2207_05597/EqualityConstrained.lean).
- **Formalization resolution**: [`gpgStep_descent`](Papers/arxiv_2207_05597/EqualityConstrained.lean) formalizes the valid descent bound with constant `1 / (2 * ηe)`, matching the proof at `TRS_Solving_0711.tex:700`.

### 4. Initial Iterate Domain in Lemma 4.2

- **Source location**: `TRS_Solving_0711.tex:760-762` (Lemma 4.2).
- **Source statement**: Lemma 4.2 prints the initial condition for `(PGe2)` as $z^0 \in B_{2n}$.
- **Note**: Because `(De)` minimizes over the unit sphere $\partial B_{2n}$ and Proposition 4.1 requires $x^0 \in Q$ (here $Q = \partial B_{2n}$), the descent and feasibility argument for `(PGe2)` requires $z^0 \in \partial B_{2n}$ (matching line 803 of the proof and Theorem 4.3 at line 817).
- **Formalization resolution**: [`tendsto_liftedPgeSeq_stationary`](Papers/arxiv_2207_05597/EqualityConstrained.lean) takes `hz₀ : z₀ ∈ unitSphere (ι ⊕ ι)`.

## Source & Attribution

- **Title**: *On globally solving nonconvex trust region subproblem via projected gradient method*
- **Author(s)**: Mengmeng Song, Yong Xia, Jinyang Zheng
- **Copyright**: Copyright © 2022 Mengmeng Song, Yong Xia, Jinyang Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05597 (`arXiv:2207.05597v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All theoretical results in Sections 2–4 of `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`, submitted 2022-07-12) are formalized inside `namespace Papers.arxiv_2207_05597` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 5 (Conclusion) consists solely of narrative concluding remarks and open problems containing no theorem statements.
- Four minor statement discrepancies in the preprint (the Lemma 2.2 well-case exponent at `TRS_Solving_0711.tex:229`, the Lemma 3.1 eigenvector sign-alignment condition at `TRS_Solving_0711.tex:302-308`, the Proposition 4.1(i) descent factor at `TRS_Solving_0711.tex:688`, and the Lemma 4.2 initial iterate domain at `TRS_Solving_0711.tex:761`) are documented in `## Formalization Notes` (with counterexamples for the first three).

## Modules

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2207_05597/Defs.lean) | Canonical carriers, `(TRS)`, convex reformulation `(C)`, lifted $2n$-dimensional reformulations `(D)`/`(D')`, `(PG)`/`(PG2)`, Algorithm 1, and equality-constrained `(TRSe)`/`(De)`/`(GPG)`. |
| [`Optimality.lean`](Papers/arxiv_2207_05597/Optimality.lean) | KKT global optimality characterization (Lemma 2.1) and easy/hard case classification. |
| [`DoubleStartExamples.lean`](Papers/arxiv_2207_05597/DoubleStartExamples.lean) | Benchmark counterexamples in $\mathbb{R}^2$ illustrating saddle-point attraction and vanishing local-global gaps for double-start `(PG)` (Examples 2.1 and 2.2). |
| [`LiftedReformulation.lean`](Papers/arxiv_2207_05597/LiftedReformulation.lean) | Equivalence of `(TRS)` and `(C)` (Lemma 3.1), exact equivalence and solution recovery for `(D)`/`(D')` (Theorem 3.2), and global optimality of second-order stationary points of `(D)` (Proposition 3.3). |
| [`LiftedGlobalConvergence.lean`](Papers/arxiv_2207_05597/LiftedGlobalConvergence.lean) | Convergence of `(PG)` and `(PG2)` to stationary points (Lemma 3.4) and almost-sure global convergence of `(PG2)` under uniform initialization on $B_{2n}$ (Theorem 3.5). |
| [`ConvergenceRates.lean`](Papers/arxiv_2207_05597/ConvergenceRates.lean) | Case dichotomy, spectral projections, and well-case local linear descent of `(PG)`. |
| [`LocalConvergenceRates.lean`](Papers/arxiv_2207_05597/LocalConvergenceRates.lean) | Ill-case sublinear descent and local linear/sublinear convergence rates of `(PG)` (Lemma 2.2). |
| [`Algorithm1Rates.lean`](Papers/arxiv_2207_05597/Algorithm1Rates.lean) | Well/ill case equivalence under lifting (Lemma 3.6), recovery map continuity, and almost-sure convergence rate of Algorithm 1 (Corollary 3.7). |
| [`EqualityConstrained.lean`](Papers/arxiv_2207_05597/EqualityConstrained.lean) | Generalized projected gradient descent and stationarity on compact LICQ manifolds (Proposition 4.1), convergence of lifted `(PGe2)` to stationary points (Lemma 4.2), and KKT characterization/recovery for `(TRSe)`. |
| [`EqualityConstrainedGlobal.lean`](Papers/arxiv_2207_05597/EqualityConstrainedGlobal.lean) | Almost-sure global convergence of `(PGe2)` on $\partial B_{2n}$ (Theorem 4.3), counterexample to Jain–Kar (2017) Theorem 3.3 (Example 4.1), and trace-shifted `(TRS)` reformulation with stepsize bounds (Lemma 4.4, Theorem 4.5). |

## Source-to-Lean Correspondence

| Paper Result (`TRS_Solving_0711.tex`, SIAM numbering) | Lean Declaration(s) |
|:--- |:--- |
| Lemma 2.1 (KKT global optimality characterization for `(TRS)`) | `isTrsGlobalMin_of_kkt_ge_neg_minEig`, `exists_kkt_ge_neg_minEig_of_isTrsGlobalMin`, `isTrsGlobalMin_iff_existsUnique_kkt` |
| Lemma 2.2 (Local convergence rates of `(PG)`) | `jiang_li_local_convergence_rate`, `jiang_li_local_convergence_rate_raw_exponent_false` |
| Example 2.1 (Easy-case saddle-point example for double-start `(PG)`) | `example1_isEasyCase`, `example1_saddle_isTrsSaddle`, `example1_exists_globalMin_lt_saddle` |
| Example 2.2 (Parameterized vanishing local–global gap example) | `example2_tau_zero_globalMins`, `example2_small_tau_gap_tendsto_zero` |
| Lemma 3.1 (Equivalence of `(TRS)` and convex reformulation `(C)`) | `isTrsGlobalMin_recovery_of_convexReform`, `isTrsGlobalMin_recovery_of_convexReform_unaligned_false`, `trsOptVal_eq_convexReformOptVal` |
| Theorem 3.2 (Equivalence and solution recovery for lifted reformulation `(D)`) | `trsOptVal_eq_liftedOptVal`, `isTrsGlobalMin_recoverTrsSol` |
| Proposition 3.3 (Global optimality of second-order stationary points of `(D)`) | `isLiftedGlobalMin_of_isLiftedSecondOrderStationary` |
| Lemma 3.4 (Convergence of `(PG)` and `(PG2)` to stationary points) | `pgStep_descent`, `pgStep_fixed_iff_isTrsStationary`, `tendsto_pgSeq_stationary`, `tendsto_liftedPgSeq_stationary` |
| Theorem 3.5 (Almost-sure global convergence of `(PG2)` on $B_{2n}$) | `exists_escape_dir_of_nonGlobal_kkt`, `not_tendsto_nonGlobal_of_inner_ne_zero`, `finite_nonGlobal_kkt_multipliers`, `ae_tendsto_liftedGlobalMin` |
| Lemma 3.6 (Ill-case and well-case equivalence between `(TRS)` and `(D')`) | `isWellCase_iff_not_isIllCase`, `isIllCase_lifted_iff`, `isWellCase_lifted_iff` |
| Corollary 3.7 (Almost-sure global convergence and local rates of Algorithm 1) | `algorithm1_convergence_and_rate_of_tendsto_liftedGlobalMin`, `algorithm1_ae_convergence_and_rate` |
| Proposition 4.1 (Descent and stationarity of accumulation points for `(GPG)`) | `gpgStep_descent`, `gpgStep_descent_printed_const_false`, `gpgSeq_clusterPt_stationary` |
| Lemma 4.2 (Convergence of `(PGe2)` to stationary points of `(De)`) | `pgeStep_descent`, `tendsto_liftedPgeSeq_stationary` |
| Theorem 4.3 (Almost-sure global convergence of `(PGe2)` on $\partial B_{2n}$) | `isTrseGlobalMin_iff_existsUnique_kkt`, `isTrseGlobalMin_recoverTrsSol_sphere`, `trseOptVal_eq_liftedTrseOptVal`, `ae_tendsto_liftedTrseGlobalMin` |
| Example 4.1 (Counterexample to Jain–Kar Theorem 3.3 on $\partial B_2$) | `example3_restricted_smooth_convex`, `example3_exists_local_nonGlobal_min_and_fixed` |
| Lemma 4.4 (Indefiniteness and spectral norm bound for $H - (\operatorname{tr}(H)/n) I$) | `not_posSemidef_sub_traceAvg`, `opNormMat_sub_traceAvg_lt_two_mul` |
| Theorem 4.5 (Trace-shifted `(TRS)` reformulation of `(TRSe)` and stepsize bounds) | `isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg`, `trseOptVal_eq_trsOptVal_sub_traceAvg_add`, `stepsize_sub_traceAvg_gt`, `stepsize_sub_traceAvg_gt_two_mul_of_posSemidef` |
