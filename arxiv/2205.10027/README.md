# Formalization of `arXiv:2205.10027` (*pISTA for Graphical Lasso*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithm derivations, and global
convergence analysis in Gal Shalom, Eran Treister, and Irad Yavneh,
*pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso*
(`arXiv:2205.10027v2`, SIAM Journal on Scientific Computing, DOI `10.1137/22m1496128`,
published 2024-01-16).

All compiled mathematical definitions, algorithm derivations, and global convergence theorems in
Sections 3–5 and Appendix A (together with the GISTA initialization from Section 6) of
`arXiv:2205.10027v2` are formalized in `namespace Papers.arxiv_2205_10027` with zero `sorry`s
under standard Lean axioms. For the continuous-path barrier formulation of Corollary
`\ref{coro:dec_positive}`, the non-degeneracy guard in `IsValidPistaStepSize` (`\ref{t_cond_min}`),
the strict-inequality boundary / proof-step reversal repair in Appendix Lemma
`\ref{appendix:sol_1d_all}`, and minor notation notes, see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso*
- **Author(s)**: Gal Shalom, Eran Treister, Irad Yavneh
- **Copyright**: Copyright © 2024 Gal Shalom, Eran Treister, Irad Yavneh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10027 (`arXiv:2205.10027v2`); DOI: https://doi.org/10.1137/22m1496128; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes every compiled mathematical definition, construction, lemma, theorem, and corollary
  in Sections 3–5 and Appendix A of `ex_article.tex`
  (`arXiv:2205.10027v2`, together with the GISTA initialization from Section 6).
- For Section 5.1, Corollary `\ref{coro:dec_positive}` (`ex_article.tex:392–394`), the
  $-\log\det$ barrier blow-up and continuous-path positive-definiteness invariance are formalized
  in `FixedPoint.lean` (complemented by `glassoSublevel_subset_loewnerBox` in `Objective.lean`),
  while `counterexample_dec_positive_unconstrained` in `Errata.lean` records why literal
  unconstrained decrease without remaining on the positive-definite cone fails in even dimension
  under the totalized matrix extension of `glassoObj` (see `## Formalization Notes`).
- Empirical GPU/CPU timing benchmarks, synthetic/real-world experimental tables, and semilog plots
  in Section 6 (`ex_article.tex`, lines 673–1176) are non-theorem experimental results and are
  outside the scope of formal proof.

## Formalization Notes

1. **Section 5.1, Corollary `\ref{coro:dec_positive}` (`ex_article.tex:387–394`, `arXiv:2205.10027v2`):**
   - **Statement & context:** Asserts that due to the continuity of $F(A)$ and the $-\log\det(A)$
     barrier, any decrease in the objective keeps $A$ positive definite.
   - **Totalized discrete boundary vs. continuous-path barrier:** In Lean, `glassoObj S α A =
     -Real.log A.det + (S * A).trace + α * A.entryL1Norm` is totalized on all `Matrix n n ℝ`
     (with `Real.log 0 = 0` and `Real.log (-x) = Real.log x`). Without requiring iterates to
     remain inside $S_{++}$ or follow a continuous path from $A_0 \succ 0$, literal unconstrained
     decrease fails in even dimension: for $n = \mathrm{Fin}\, 2$, $S = I$, $\alpha = 1$,
     $A_0 = I$, the symmetric negative-definite matrix $A = -I$ has $\det(-I) = 1 > 0$ and
     $F(-I) = 0 < 4 = F(I)$ (`Papers.arxiv_2205_10027.counterexample_dec_positive_unconstrained`
     in `Errata.lean`).
   - **Formalization:** `FixedPoint.lean` captures the genuine $-\log\det$ barrier content via
     boundary divergence (`tendsto_glassoObj_atTop_of_not_posDef`,
     `tendsto_glassoObj_atTop_of_boundary_posDef`), continuous-path and segment invariance starting
     from $\gamma(0) \succ 0$ (`posDef_of_continuousOn_glassoObj_le`,
     `posDef_segment_of_glassoObj_le`), and the minimizer spectral lower bound
     `sublevelLowerBound_smul_one_le_glassoMinimizer` (together with `glassoSublevel_subset_loewnerBox`
     in `Objective.lean`).

2. **Section 4.3.2, Linesearch Decrease Condition `\ref{t_cond_min}` (`ex_article.tex:326`, `arXiv:2205.10027v2`):**
   - `IsValidPistaStepSize` (`Convergence.lean`) attaches the benign non-degeneracy guard
     `pistaExactDir S A α t ≠ 0 →` to the strict objective decrease inequality
     `glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) < glassoObj S α A`. At an
     already-stationary iterate $A = \argmin_{X \succ 0} F(X)$ (where $D_t^* = 0$ by Lemma
     `\ref{lemma:fixed}`), the update vanishes and strict inequality $F(A) < F(A)$ cannot hold;
     including this guard allows global convergence theorems such as
     `exists_step_threshold_pistaExactIter_tendsto` to apply uniformly to every initial
     $A_0 \succ 0$.

3. **Appendix A.1, Lemma `\ref{appendix:sol_1d_all}` (`ex_article.tex:1195–1246`, `arXiv:2205.10027v2`):**
   - **Boundary omission:** The piecewise display (`ex_article.tex:1202–1207`) writes three strict
     inequalities $c < b - a$, $c > |b - a|$, and $-c > b - a$, leaving the boundary $|b - a| = c$
     uncovered (`Papers.arxiv_2205_10027.counterexample_sol_1d_boundary` at $a = 0, b = 1, c = 1, x = 0, g = -1$).
   - **Proof-step inequality reversal:** At `ex_article.tex:1243`, the proof writes
     $a - b \in [-c, c] \Rightarrow c \le |a - b| \Rightarrow c \le |b - a|$; the valid implication
     is $|b - a| \le c$ (`Papers.arxiv_2205_10027.counterexample_sol_1d_proof_reversal` at $a = 0, b = 1, c = 2$).
   - **Repair:** Replacing the middle condition with the closed interval $|b - a| \le c$ yields the
     exact unconditional characterization $x = -a + \mathrm{SoftThreshold}(a - b, c)$ for all
     $a, b \in \mathbb{R}$ and $c > 0$ (`sol_1d_subdiff_iff`,
     `eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff`, `softThreshold_piecewise_repaired`).

4. **Minor notation notes (`arXiv:2205.10027v2`):**
   - In Eq. `\ref{eq:MLE_objective}` (`ex_article.tex:103`), the normalization inside the $m$-fold
     product is printed as $(2\pi)^m \det(\Sigma)$ rather than $(2\pi)^n \det(\Sigma)$; for fixed
     $(m, n)$ this differs only by a positive constant factor independent of $(\mu, \Sigma)$ and
     yields the same maximum likelihood estimator `empiricalMean` and `empiricalCov`.
   - In Eq. `\ref{eq:d_sol}` (`ex_article.tex:273`), the first argument of `SoftThreshold` omits
     the $(i, j)$ subscript on $A^{(k)}$; Appendix Eq. `\ref{eq:scalar_sol}` (`ex_article.tex:1281–1286`)
     writes $A_{i,j}$ explicitly.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2205_10027.lean` | Umbrella | Re-exports all eight modules below |
| `Papers/arxiv_2205_10027/Objective.lean` | Sec. 3, Sec. 4.2, Sec. 5.3 (QUIC Lemma 2), Sec. 6 (GISTA init) | `empiricalMean`, `empiricalCov`, `gaussianSampleLikelihood`, `isMaxOn_gaussianSampleLikelihood_iff`, `exists_empiricalCov_eq_of_posSemidef`, `exists_fin_empiricalCov_eq_of_posSemidef`, `glassoSmooth`, `glassoObj`, `glassoGrad`, `hasGradientAt_glassoSmooth`, `kronecker_inv_inv`, `eq_mul_mul_of_vec_eq_kronecker_inv_mulVec`, `vec_fderiv_glassoGrad`, `strictConvexOn_glassoObj_posDef`, `loewnerBox`, `isCompact_loewnerBox`, `glassoSublevel_subset_loewnerBox`, `existsUnique_glassoMinimizer`, `glassoMinimizer`, `gistaInit`, `posDef_gistaInit` |
| `Papers/arxiv_2205_10027/FreeSetAndBounds.lean` | Sec. 4.1, Sec. 3.2 (QUIC Lemma 7) | `freeSet`, `freeMask`, `inner_sandwich_bounds_of_mem_loewnerBox`, `inv_mem_loewnerBox_of_mem_loewnerBox`, `inner_inv_sandwich_bounds_of_mem_loewnerBox`, `proxModelObj`, `proxNewtonObj`, `proxNewtonObj_eq`, `isMinOn_proxNewtonObj_compl_freeSet_zero`, `eq_zero_of_isMinOn_proxNewtonObj_compl_freeSet`, `isMinOn_proxNewtonObj_compl_freeSet_iff_eq_zero` |
| `Papers/arxiv_2205_10027/PreconditionedSubproblem.lean` | Sec. 4.2–4.3, Sec. 5 intro | `l1SubdiffSet`, `mem_l1SubdiffSet_iff_mem_clarkeGradSubdiff`, `l1SubdiffSet_eq_clarkeGradSubdiff`, `precondSubproblemObj`, `precondDirObj`, `pistaResidual`, `IsPistaDir`, `isPistaDir_iff_isMinOn_precondDirObj`, `isPistaDir_conj_iff_isMinOn_precondSubproblemObj`, `existsUnique_pistaExactDir`, `existsUnique_isMinOn_precondSubproblemObj`, `pistaExactDir`, `isSymm_pistaExactDir`, `pistaExactSubgrad` |
| `Papers/arxiv_2205_10027/FixedPoint.lean` | Sec. 5.1 (`coro:dec_positive`, `eq:min_sub_zero`, `lemma:fixed`, line 440 remark) | `tendsto_glassoObj_atTop_of_not_posDef`, `tendsto_glassoObj_atTop_of_boundary_posDef`, `posDef_of_continuousOn_glassoObj_le`, `posDef_segment_of_glassoObj_le`, `sublevelLowerBound_smul_one_le_glassoMinimizer`, `isMinOn_glassoObj_iff_exists_l1Subdiff`, `pistaExactDir_eq_zero_iff_eq_glassoMinimizer`, `exists_pistaExactDir_eq_zero_iff_forall` |
| `Papers/arxiv_2205_10027/SoftThresholdStep.lean` | Sec. 4.3 (`alg:pista_impl`), Appendix A | `l1ScalarSubdiff`, `eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff`, `softThreshold_piecewise_repaired`, `pistaDiagScale`, `pistaBlockExcl`, `pistaAuxB`, `pistaApproxSubgrad`, `pistaApproxSubgrad_minNorm_subgrad`, `pistaSoftThresholdDir`, `pistaApproxDir`, `pistaApproxStep`, `freeMask_hadamard_pistaExactDir_eq_softThreshold` |
| `Papers/arxiv_2205_10027/StepSizeAndDescent.lean` | Sec. 4.3.2 (`t_cond_pd`), Sec. 5.3 (`lemma:lipsithc_function_f`, `eq:Taylor_bound`, `lemma4.1`) | `frobenius_mul_le_l2_opNorm_mul_frobenius`, `subgradCube`, `pistaStepBoundSq`, `exists_posDef_step_bound`, `exists_posDef_step_bounded_below`, `exists_uniform_loewnerBox_step_bound`, `lipschitz_glassoGrad_on_loewnerBox`, `glassoSmooth_le_quadratic_on_loewnerBox`, `precondDirObj_descent_lower_bound`, `glassoObj_sub_pistaStep_ge_of_mem_loewnerBox`, `glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox`, `glassoObj_sub_pistaStep_ge_of_enlarged_loewnerBox` |
| `Papers/arxiv_2205_10027/Convergence.lean` | Sec. 4.3.2, Sec. 5 Corollary, Sec. 5.3 (Lemma 4.2, `lemma:BCD4.3`, QUIC Lemma 2, `coro:compact`) | `IsValidPistaStepSize`, `pistaExactIter`, `inv_step_mul_pistaExactDir_norm_sq_le`, `eq_glassoMinimizer_of_tendsto_subseq_of_descent`, `eq_glassoMinimizer_of_tendsto_subseq_of_bounded_steps`, `tendsto_glassoMinimizer_of_mem_loewnerBox`, `exists_loewnerBox_of_glassoSublevel`, `mem_glassoSublevel_and_loewnerBox_of_linesearch`, `exists_step_threshold_pistaExactIter_tendsto`, `exists_pistaExactSeq_from_gistaInit_tendsto`, `pistaConvergence_witness_finTwo` |
| `Papers/arxiv_2205_10027/Errata.lean` | Sec. 5.1 (`coro:dec_positive`), Appendix A.1 (`appendix:sol_1d_all`) | `counterexample_dec_positive_unconstrained`, `counterexample_sol_1d_boundary`, `counterexample_sol_1d_proof_reversal`, `sol_1d_subdiff_iff`, `neg_add_softThreshold_eq_of_lt`, `neg_add_softThreshold_eq_of_abs_le`, `neg_add_softThreshold_eq_of_lt_neg` |

## Verification

Build and check all modules under `Papers.arxiv_2205_10027`:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2205_10027'
```
