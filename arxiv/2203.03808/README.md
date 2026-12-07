# A Fast Scale-Invariant Algorithm for Non-negative Least Squares with Non-negative Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2203.03808v1` by Jelena Diakonikolas, Chenghui Li, Swati Padmanabhan,
and Chaobing Song.

## Formalization Notes

- **Paper**: Jelena Diakonikolas, Chenghui Li, Swati Padmanabhan, and Chaobing Song,
  *A Fast Scale-Invariant Algorithm for Non-negative Least Squares with Non-negative Data*,
  `arXiv:2203.03808v1` (https://arxiv.org/abs/2203.03808).

All main results of `arXiv:2203.03808v1` hold under standard Lean axioms once five minor index,
scaling, and pseudocode-initialization discrepancies in the compiled preprint displays are aligned
with the paper's derivations:

1. **One-step scaled gap bound at $k = 2$ (Lemma 3.3)**:
   In the compiled arXiv version, the display in Lemma 3.3 writes the final term of the one-step
   expected scaled gap bound for all $k \ge 2$ as
   $+\frac{1}{4} A_{k-2} \mathbb{E}\|\mathbf{y}_{k-1} - \mathbf{y}_{k-2}\|_2^2$.
   At $k = 2$ one has $A_0 = 0$, whereas the proof in Appendix A (and the ICML branch of Lemma 3.3)
   establishes $+n^2 a_{k-1}^2 \mathbb{E}\|\mathbf{y}_{k-1} - \mathbf{y}_{k-2}\|_2^2$, and the step
   inequality $n^2 a_{k-1}^2 \le \frac{1}{4} A_{k-2}$ holds for $k \ge 3$.
   - *Counterexample*: `Papers.arxiv_2203_03808.not_gapEvolution_compiled_at_two`
     (`Papers/arxiv_2203_03808/Convergence.lean`) verifies on the $8 \times 8$ all-ones
     non-degenerate nonnegative matrix $\mathbf{A}$ ($n = 8 \ge 4$) with
     $\mathbf{x}_0 = \mathbf{0} \in \mathcal{X}$,
     $\overline{\mathbf{y}}_0 = \mathbf{y}_0 = \mathbf{A}\mathbf{x}_0 = \mathbf{0}$,
     $\mathbf{u} = \mathbf{0} \in \mathcal{X}$, and $\mathbf{v} = \mathbf{0}$ that the
     $+\frac{1}{4} A_{k-2}$ inequality does not hold at $k = 2$.
   - *Amended statements*: `Papers.arxiv_2203_03808.integral_cumStepSeq_mul_gapEst_sub_le`
     proves the $+n^2 a_{k-1}^2 \mathbb{E}\|\mathbf{y}_{k-1} - \mathbf{y}_{k-2}\|_2^2$ bound for
     all $k \ge 2$ ($n \ge 2$), and
     `Papers.arxiv_2203_03808.integral_cumStepSeq_mul_gapEst_sub_le_of_three_le` proves the
     $+\frac{1}{4} A_{k-2} \mathbb{E}\|\mathbf{y}_{k-1} - \mathbf{y}_{k-2}\|_2^2$ bound for all
     $k \ge 3$ ($n \ge 4$). Telescoping in Theorem 3.1
     (`Papers.arxiv_2203_03808.integral_cumStepSeq_mul_gapEst_le`) is unaffected.

2. **Preconditioned matrix relation in the LCP reformulation (Proposition 4.1)**:
   In Proposition 4.1, the side condition for $\mathrm{LCP}(\mathbf{M}, \mathbf{q})$
   with $\mathbf{q} = -\mathbf{\Lambda}^{-1}\mathbf{1}$ is printed as
   $\mathbf{\Lambda}^{-1}\mathbf{M} = \mathbf{A}^\top\mathbf{A}$ (which sets
   $\mathbf{M} = \mathbf{\Lambda}\mathbf{A}^\top\mathbf{A}$), whereas the proof in Appendix B
   identifies $\mathbf{M}\mathbf{x} + \mathbf{q}$ with
   $\mathbf{\Lambda}^{-1}\nabla f(\mathbf{x}) = \mathbf{\Lambda}^{-1}(\mathbf{A}^\top\mathbf{A}\mathbf{x} - \mathbf{1})$,
   corresponding to $\mathbf{M} = \mathbf{\Lambda}^{-1}\mathbf{A}^\top\mathbf{A}$ (equivalently
   $\mathbf{\Lambda}\mathbf{M} = \mathbf{A}^\top\mathbf{A}$).
   - *Counterexample*: `Papers.arxiv_2203_03808.not_isScaledNNLSOpt_iff_literal_lambdaInv_lcp`
     (`Papers/arxiv_2203_03808/ComplementarityBound.lean`) shows on the non-degenerate nonnegative
     $4 \times 4$ matrix $\mathbf{A} = 2\mathbf{I}_4$ ($n = 4 \ge 4$,
     $\mathbf{\Lambda} = 4\mathbf{I}_4$) that the unique scaled NNLS+ minimizer
     $(1/4, 1/4, 1/4, 1/4)$ does not solve
     $\mathrm{LCP}(\mathbf{\Lambda}\mathbf{A}^\top\mathbf{A}, -\mathbf{\Lambda}^{-1}\mathbf{1})$,
     whereas $(1/64, 1/64, 1/64, 1/64)$ solves
     $\mathrm{LCP}(\mathbf{\Lambda}\mathbf{A}^\top\mathbf{A}, -\mathbf{\Lambda}^{-1}\mathbf{1})$
     and is not a scaled NNLS+ minimizer.
   - *Amended statement*: `Papers.arxiv_2203_03808.isScaledNNLSOpt_iff_isLCPSolution` (together
     with `Papers.arxiv_2203_03808.quadNNLSObj_min_iff_isLCPSolution` for general linear terms
     $\mathbf{c}$) proves the exact equivalence for
     $\mathbf{M} = \mathbf{\Lambda}^{-1}\mathbf{A}^\top\mathbf{A}$
     (`Papers.arxiv_2203_03808.nnlsLCPMatrix`).

3. **Starting index $k_0 \ge 2$ in the post-threshold scalar induction (Lemma A.3)**:
   In Lemma A.3, the hypothesis that iteration $k_0$ satisfies
   $a_{k_0} > \frac{n - 1}{2\sqrt{c_1} n^2}$ and $A_{k_0} \ge \frac{1}{c_1}$ ($c_1 = 36$)
   omits $k_0 \ge 2$: at $k_0 = 1$, $a_2 = a_1 / (n - 1)$ is fixed by initialization rather than
   the Type I / Type II recurrence for $k \ge 2$.
   - *Counterexample*: `Papers.arxiv_2203_03808.not_fastGrowth_postThreshold_at_one`
     (`Papers/arxiv_2203_03808/Convergence.lean`) verifies at $n = 8 \ge 4$ and $k_0 = 1$ that
     $a_1 = A_1 = \frac{1}{32}$ satisfies both threshold conditions ($\frac{1}{32} > \frac{7}{768}$
     and $\frac{1}{32} \ge \frac{1}{36}$), while at $k = 2 \ge k_0$ one has
     $a_2 = \frac{1}{224} < \frac{1}{96} = \frac{2 - 1 - 1 + 8}{12 \cdot 8^2}$.
   - *Amended statement*:
     `Papers.arxiv_2203_03808.stepSeq_ge_and_cumStepSeq_ge_of_isFastGrowthThreshold`
     (`Papers/arxiv_2203_03808/ScalarSchedule.lean`) proves both post-threshold lower bounds for
     all $k_0 \ge 2$ and $k \ge k_0$ ($n \ge 4$), and `Papers.arxiv_2203_03808.firstFastGrowthIter`
     selects the first threshold index $k_0 \ge 2$, preserving Proposition A.4
     (`Papers.arxiv_2203_03808.cumStepSeq_ge_of_log_bound`).

4. **Recursive primal-average display at $k = 1$ in Algorithm 1**:
   In Algorithm 1, the update
   $\widetilde{\mathbf{x}}_k = \frac{1}{A_k}[A_{k-1}\widetilde{\mathbf{x}}_{k-1} + a_k(n\mathbf{x}_k - (n - 1)\mathbf{x}_{k-1})]$
   is placed inside `for k = 1, 2, ..., K`. At $k = 1$ ($A_0 = 0$, $A_1 = a_1$), this formula gives
   $n\mathbf{x}_1 - (n - 1)\mathbf{x}_0$, whereas the defining convex combination Eq. (3.4) (with
   $a_1^1 = a_1$) and the base case of Lemma C.1 specify $\widetilde{\mathbf{x}}_1 = \mathbf{x}_1$
   and apply the two-term recursion for $k \ge 2$.
   - *Counterexample*: `Papers.arxiv_2203_03808.not_alg1_line105_at_one_eq_primalAvg`
     (`Papers/arxiv_2203_03808/LazyImplementation.lean`) shows on $m = n = 4$,
     $\mathbf{A} = \mathbf{I}_4$, and $\mathbf{x}_0 = \mathbf{0} \in \mathcal{X}$ that the $k = 1$
     evaluation of the loop-body formula equals $4\mathbf{x}_1 \ne \mathbf{x}_1$.
   - *Amended definition*: `Papers.arxiv_2203_03808.primalAvg`
     (`Papers/arxiv_2203_03808/AlgorithmAndEstimates.lean`) satisfies
     $\widetilde{\mathbf{x}}_1 = \mathbf{x}_1$ (`primalAvg_one`), the convex-combination formula
     Eq. (3.4) for all $k \ge 1$ (`primalAvg_eq_sum`), and the two-term recursion for all $k \ge 2$
     (`primalAvg_of_two_le`).

5. **Step-size and $k = 1$ initialization in Algorithm 2**:
   In Algorithm 2, the initialization prints $a_1 = \frac{1}{n - 1}$ and
   $a_2 = \frac{n}{n - 1}$ instead of $a_1 = \frac{1}{\sqrt{2}n^{1.5}}$ and $a_2 = \frac{a_1}{n - 1}$
   from Algorithm 1, and places $k = 1$ inside the single-coordinate loop update rather than
   performing the full-vector $k = 1$ initialization of
   $\phi_1(\mathbf{x}) = a_1\langle \mathbf{A}^\top\overline{\mathbf{y}}_0 - \mathbf{1}, \mathbf{x}\rangle + \phi_0(\mathbf{x})$
   (Eq. (3.9)).
   - *Counterexample*: `Papers.arxiv_2203_03808.not_alg2_literal_init_valid`
     (`Papers/arxiv_2203_03808/LazyImplementation.lean`) shows that for every $n \ge 4$, the
     printed pair satisfies $a_1 - (n - 1)a_2 = \frac{1}{n - 1} - n < 0$, violating the
     nonnegativity requirement $a_1^k = a_1 - (n - 1)a_2 \ge 0$ (Eq. (3.3)).
   - *Repaired construction*: `Papers.arxiv_2203_03808.lazySINNLSIterate` and
     `Papers.arxiv_2203_03808.lazySINNLSOutput`
     (`Papers/arxiv_2203_03808/LazyImplementation.lean`) use `(stepSeq, cumStepSeq)` together with
     the full-vector $k = 1$ initialization, establishing exact pathwise agreement
     `Papers.arxiv_2203_03808.lazySINNLSOutput_eq_primalAvg` with Algorithm 1 for every trajectory
     and horizon.

## Source & Attribution

- **Title**: *A Fast Scale-Invariant Algorithm for Non-negative Least Squares with Non-negative Data*
- **Author(s)**: Jelena Diakonikolas, Chenghui Li, Swati Padmanabhan, Chaobing Song
- **Copyright**: Copyright © 2022 Jelena Diakonikolas, Chenghui Li, Swati Padmanabhan, Chaobing Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03808 (`arXiv:2203.03808v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and proof in Sections 1–4
and Appendices A–C of `arXiv:2203.03808v1` is formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero axiomatized external theorems and zero
unproved conjecture hypotheses. Section 5 (Figure 2) consists solely of empirical runtime and
data-pass plots on LibSVM benchmark datasets (`real-sim`, `news20`, `E2006train`) and states no
mathematical theorems.

Five minor index, preconditioning, and pseudocode-initialization discrepancies in the compiled
`arXiv:2203.03808v1` displays are documented with machine-checked counterexamples and adjusted formulations
in `## Formalization Notes`.

## Module Map

### Shared Complementarity Prerequisite

- `PaperLib/Optimization/Complementarity/ErrorBound.lean` (`namespace Complementarity`):
  Mangasarian–Ren (1994, Theorem 2.1) global natural-residual error bounds for $R_0$ linear
  complementarity problems under arbitrary finite-dimensional norms, the Euclidean norm, and
  positive diagonal-weighted norms (`exists_mangasarian_ren_error_bound`,
  `exists_mangasarian_ren_l2_error_bound`,
  `exists_mangasarian_ren_diagWeighted_of_nonneg_of_diag_pos`).

### Paper Formalization (`namespace Papers.arxiv_2203_03808`)

- `Papers/arxiv_2203_03808.lean`: Top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2203_03808/Objective.lean`: Sections 1 & 2 — `IsNNLSPlusMatrix`,
  `IsNondegenerateNNMatrix`, column-weighted norm `lambdaNorm`, NNLS objectives (`origNNLSObj`,
  `quadNNLSObj`, `scaledObj`), WLOG coordinate clamping, zero-row removal, and positive coordinate
  rescaling (`rescaleCols`, `rescaleVec`, `unscaleVec`), Proposition 2.1 (dual feasibility,
  optimal-value identities, hyperrectangle restriction `optBox`, two-sided optimal-value bounds),
  and the Lagrangian relaxed primal-dual gap `relaxedGap`.
- `Papers/arxiv_2203_03808/ScalarSchedule.lean`: Section 3.1 & Appendix A — adaptive Type I /
  Type II scalar step-size schedule `(stepSeq, cumStepSeq)`, averaging weights `primalWeight`,
  Lemmas A.1–A.4, and Proposition A.4 (`cumStepSeq_ge_of_log_bound`).
- `Papers/arxiv_2203_03808/AlgorithmAndEstimates.lean`: Section 3.1 & Appendix A.2 — uniform
  coordinate sampling product measure `iidCoordMeasure`, prefix measurability `DependsOnPrefix`,
  SI-NNLS+ primal-dual recurrence (`primalLinSlope`, `primalIter`, `primalAvg`, `dualIter`,
  `dualExtrap`), estimate sequences (`phiEst`, `psiEst`, `upperEst`, `lowerEst`, `gapEst`),
  Lemma 3.1, Lemma 3.4, and Propositions A.1–A.3.
- `Papers/arxiv_2203_03808/Convergence.lean`: Section 3.2 & Appendix A.2 — Lemma 3.2, Lemma 3.3,
  Theorem 3.1 (expected relaxed gap, primal optimality gap, residual distance, and gradient-gap
  bounds), and Remark 3.1 (mini-batch coordinate operator-norm bound).
- `Papers/arxiv_2203_03808/ComplementarityBound.lean`: Section 4 & Appendix B — preconditioned
  linear complementarity reformulation
  $\mathrm{LCP}(\mathbf{\Lambda}^{-1}\mathbf{A}^\top\mathbf{A}, -\mathbf{\Lambda}^{-1}\mathbf{1})$
  (`nnlsLCPMatrix`, Proposition 4.1), `naturalMap`, `naturalResidual`, global error-bound modulus
  `nnlsErrorModulus` (`isNNLSErrorBoundConst_nnlsErrorModulus`, citing Theorem 4.1),
  Proposition B.1, and proximal post-processing (`proxStep`, `scaledObj_proxStep_sub_le`).
- `Papers/arxiv_2203_03808/LazyImplementation.lean`: Section 1, Section 3.2, & Appendix C —
  sparse column-support API (`colSupport`, `colNNZ`, `matrixNNZ`, `matrixNNZ_rescaleCols`), lazy
  primal-dual auxiliary sequences (Lemmas C.1–C.4), Lazy SI-NNLS+ iterate recurrence
  (`LazySINNLSIterate`, `lazySINNLSIterate`, `lazySINNLSOutput`), exact pathwise equivalence
  `lazySINNLSOutput_eq_primalAvg`, and expected
  $O(\mathrm{nnz}(\mathbf{A})(\log n + 1/\sqrt{\varepsilon}))$ operation bounds for both
  `scaledObj` and general positive-$\mathbf{c}$ `quadNNLSObj` (`lazySINNLS_expected_primal_and_ops`,
  `lazySINNLS_expected_gradGap_and_ops`, `lazySINNLS_quadNNLSObj_gradGap_and_ops`, Theorem 1.1).
- `Papers/arxiv_2203_03808/RestartEpoch.lean`: Section 4 & Appendix B — single-epoch halving
  stopping time `halvingStopTime`, Markov dyadic block tail bounds, almost-sure finiteness
  `ae_halvingStopTime_lt_top`, expected iteration bound `integral_halvingStopTime_toNat_le`, and
  Wald's coordinate step-weight inequality `integral_sum_halvingStopTime_weight_le_explicit`.
- `Papers/arxiv_2203_03808/MultiEpochRestart.lean`: Section 4 & Appendix B — single-epoch Lazy
  SI-NNLS+ halving output `lazyHalvingOutput` and uniform expected sparse operation bound
  `integral_epochLazyOps_le`, canonical multi-epoch product space `restartMeasure`, and
  Fubini/Tonelli single-epoch conditioning (`ae_restartEpoch_halving_step`,
  `ae_naturalResidual_restartEpochIter_le`, `lintegral_epochLazyOps_restartEpochIter_le`).
- `Papers/arxiv_2203_03808/AdaptiveRestart.lean`: Section 1, Section 4, & Appendix B — adaptive
  stopping epoch `restartStopEpoch`, Algorithm $\mathcal{A}$ ("SI-NNLS+ with Restarts"),
  linear-convergence natural-residual and multiplicative primal optimality-gap complexity bounds
  (`adaptiveRestart_residual_and_ops`, `adaptiveRestart_primal_and_ops_of_le_one`,
  `adaptiveRestart_primal_and_ops_small_eps`, binder-free `nnlsErrorModulus` specializations, and
  general positive-$\mathbf{c}$ `quadNNLSObj` guarantees `adaptiveRestart_quadNNLSObj_of_le_one`
  and `adaptiveRestart_quadNNLSObj_small_eps` for Theorems 1.2 and 4.2), together with the
  underdetermined $3 \times 4$ non-vacuity witness
  `finThreeFour_underdetermined_adaptiveRestart_witness`.
