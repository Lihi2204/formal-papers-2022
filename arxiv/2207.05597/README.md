# Formalization of `arXiv:2207.05597`

Lean 4 formalization of Mengmeng Song, Yong Xia, and Jinyang Zheng, *On globally solving nonconvex trust region subproblem via projected gradient method* (`arXiv:2207.05597v1`).

## Formalization Notes

The notes below record minor statement discrepancies between the compiled LaTeX source (`TRS_Solving_0711.tex`, `arXiv:2207.05597v1`, submitted 2022-07-12) and the Lean 4 formalization.

### 1. Exponent in the Linear Convergence Rate of Lemma 2.2

- **Source location**: `TRS_Solving_0711.tex:225-232` (Lemma 2.2, citing Jiang and Li 2022, Theorem 5.1).
- **Source statement**: For all $k \ge K$, where $K$ is the index after which $\{x^k\}_{k \ge K} \subset B(x^*, \epsilon)$, the well-case linear convergence bound is printed as
  $$f(x^k) - f^* \le \left(\frac{M^2}{M^2 + 1}\right)^k (f(x^K) - f^*), \quad \forall k \ge K.$$
- **Note**: At $k = K$, whenever $f(x^K) > f^*$ and $K \ge 1$ (since $0 < M^2 / (M^2 + 1) < 1$ for $M > 0$), the right-hand side is strictly smaller than $f(x^K) - f^*$, contradicting the inequality at $k = K$. Both the parallel ill-case bound on line 226 (which uses $(k - K)$) and Theorem 5.1 of Jiang and Li (2022) use the elapsed iteration count $k - K$ after entering the local neighborhood $B(x^*, \epsilon)$:
  $$f(x^k) - f^* \le \left(\frac{M^2}{M^2 + 1}\right)^{k - K} (f(x^K) - f^*), \quad \forall k \ge K.$$
- **Concrete illustration**: Take $n = 1$, $H = (1)$, $c = 0$, $\eta = 1 / 2$, and $x^0 = 1$, so $f(x) = \frac{1}{2} x^2$, $f^* = 0$, and $x^k = 2^{-k}$. For any $M > 0$, $0 < \frac{M^2}{M^2 + 1} < 1$, so at $k = K = 1$ with $f(x^1) - f^* = 1 / 8 > 0$,
  $$\left(\frac{M^2}{M^2 + 1}\right)^1 (f(x^1) - f^*) < \frac{1}{8} = f(x^1) - f^*.$$
  This counterexample is formalized in [`jiang_li_local_convergence_rate_raw_exponent_false`](Papers/arxiv_2207_05597/LocalConvergenceRates.lean).
- **Formalization resolution**: [`jiang_li_local_convergence_rate`](Papers/arxiv_2207_05597/LocalConvergenceRates.lean) formalizes the corrected exponent `k - K`, matching the ill-case display at `TRS_Solving_0711.tex:226` and Theorem 5.1 of Jiang and Li (2022).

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
- One minor typographical exponent discrepancy in Lemma 2.2 (`TRS_Solving_0711.tex:229`) is documented in `## Formalization Notes`.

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
| Lemma 3.1 (Equivalence of `(TRS)` and convex reformulation `(C)`) | `isTrsGlobalMin_recovery_of_convexReform`, `trsOptVal_eq_convexReformOptVal` |
| Theorem 3.2 (Equivalence and solution recovery for lifted reformulation `(D)`) | `trsOptVal_eq_liftedOptVal`, `isTrsGlobalMin_recoverTrsSol` |
| Proposition 3.3 (Global optimality of second-order stationary points of `(D)`) | `isLiftedGlobalMin_of_isLiftedSecondOrderStationary` |
| Lemma 3.4 (Convergence of `(PG)` and `(PG2)` to stationary points) | `pgStep_descent`, `pgStep_fixed_iff_isTrsStationary`, `tendsto_pgSeq_stationary`, `tendsto_liftedPgSeq_stationary` |
| Theorem 3.5 (Almost-sure global convergence of `(PG2)` on $B_{2n}$) | `exists_escape_dir_of_nonGlobal_kkt`, `not_tendsto_nonGlobal_of_inner_ne_zero`, `finite_nonGlobal_kkt_multipliers`, `ae_tendsto_liftedGlobalMin` |
| Lemma 3.6 (Ill-case and well-case equivalence between `(TRS)` and `(D')`) | `isWellCase_iff_not_isIllCase`, `isIllCase_lifted_iff`, `isWellCase_lifted_iff` |
| Corollary 3.7 (Almost-sure global convergence and local rates of Algorithm 1) | `algorithm1_convergence_and_rate_of_tendsto_liftedGlobalMin`, `algorithm1_ae_convergence_and_rate` |
| Proposition 4.1 (Descent and stationarity of accumulation points for `(GPG)`) | `gpgStep_descent`, `gpgSeq_clusterPt_stationary` |
| Lemma 4.2 (Convergence of `(PGe2)` to stationary points of `(De)`) | `pgeStep_descent`, `tendsto_liftedPgeSeq_stationary` |
| Theorem 4.3 (Almost-sure global convergence of `(PGe2)` on $\partial B_{2n}$) | `isTrseGlobalMin_iff_existsUnique_kkt`, `isTrseGlobalMin_recoverTrsSol_sphere`, `trseOptVal_eq_liftedTrseOptVal`, `ae_tendsto_liftedTrseGlobalMin` |
| Example 4.1 (Counterexample to Jain–Kar Theorem 3.3 on $\partial B_2$) | `example3_restricted_smooth_convex`, `example3_exists_local_nonGlobal_min_and_fixed` |
| Lemma 4.4 (Indefiniteness and spectral norm bound for $H - (\operatorname{tr}(H)/n) I$) | `not_posSemidef_sub_traceAvg`, `opNormMat_sub_traceAvg_lt_two_mul` |
| Theorem 4.5 (Trace-shifted `(TRS)` reformulation of `(TRSe)` and stepsize bounds) | `isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg`, `trseOptVal_eq_trsOptVal_sub_traceAvg_add`, `stepsize_sub_traceAvg_gt`, `stepsize_sub_traceAvg_gt_two_mul_of_posSemidef` |
