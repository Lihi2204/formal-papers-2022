# Black-Box Generalization: Stability of Zeroth-Order Learning (`arXiv:2202.06880v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Konstantinos E. Nikolakakis, Farzin Haddadpour,
Dionysios S. Kalogerias, and Amin Karbasi, *Black-Box Generalization: Stability of Zeroth-Order
Learning*, [`arXiv:2202.06880v2`](https://arxiv.org/abs/2202.06880), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer specifically to version `arXiv:2202.06880v2` of Konstantinos E. Nikolakakis,
Farzin Haddadpour, Dionysios S. Kalogerias, and Amin Karbasi, *Black-Box Generalization: Stability
of Zeroth-Order Learning*, using the manuscript's compiled shared-counter numbering (Lemma 1,
Lemma 2, Lemma 4, Theorem 5, Corollary 6, Theorem 7, Theorem 8, Lemma 9, Theorem 10, Lemma 11,
Lemma 12, Lemma 13, Theorem 14, Corollary 15).

1. **With-replacement mini-batch hit probability vs. expected hit multiplicity (Section 4,
   around Eq. (32) / Appendix E)**:
   - *Source claim*: For mini-batch sampling *with* replacement (`J_t : Fin m → Fin n`), the text
     states `ℙ(J_t ≠ J'_t) = m / n` and analyzes the differing-batch branch assuming at most
     one differing sample slot (`r ≤ 1`).
   - *Mathematical discrepancy*: For `m ≥ 2` and `n ≥ 2` under i.i.d. uniform sampling with
     replacement, the probability of hitting the differing coordinate `i*` at least once is
     `1 - (1 - 1 / n)^m < m / n`, while multiple slots in `J_t` can simultaneously equal `i*`
     (`r = batchHitCount J_t i* ∈ {0, 1, ..., m}`).
   - *Exact resolution*: The paper's final bound (Lemma 9 / Theorem 14, Eq. (61)) remains **100%
     true** because the exact expected hit multiplicity `𝔼[batchHitCount J_t i*]` equals `m / n`
     for *both* without-replacement (`Fin m ↪ Fin n`) and with-replacement (`Fin m → Fin n`)
     uniform sampling, and the linear contribution of `r = batchHitCount J_t i*` in Lemma 13
     (`lemma4_minibatch_zoss_growth_recursion`) averages directly via `𝔼[r] = m / n` without
     needing `r ≤ 1`. This is formalized in `theorem5_minibatch_zoss_stability`,
     `theorem5_minibatch_withoutReplacement`, and `theorem5_minibatch_withReplacement`.

2. **Convex constant-stepsize logarithmic regime stepsize cap (`2 / β`) (Theorem 7, Table 1 vs.
   Theorem 7 statement, `main.tex` line 759)**:
   - *Source discrepancy*: Table 1 lists only the logarithmic stepsize threshold
     `α ≤ log(1 + C β (1 - 1 / Γ_K^d)) / (T β (Γ_K^d - 1))` for the convex constant-stepsize
     case, omitting the `2 / β` co-coercivity upper bound required by Lemma 11 (`α_t β ≤ 2`) that
     appears in the formal statement of Theorem 7 (`main.tex` line 759).
   - *Formalization*: `theorem2_convex_unbounded_constant_log` and
     `theorem4_minibatch_{without,with}Replacement_convex_constant_log` faithfully enforce both
     caps via `min (...) (2 / β)`.

3. **Missing factor `e` inside `log(e T)` in Table 1 for Theorem 8 (Table 1 line 253 vs.
   Theorem 8, Eq. (27))**:
   - *Source typo*: Table 1 prints `log(T)` in the decreasing-stepsize unbounded-loss bound, whereas
     Theorem 8 (Eq. (27)) and its proof in Appendix C prove `min(C + β⁻¹, C log(e T))` (which is
     strictly positive at `T = 1`, where `log(1) = 0`).
   - *Formalization*: `theorem3_unbounded_decreasing`, `theorem3_canonical`,
     `theorem4_minibatch_{without,with}Replacement_decreasing`, and `corollary_GD_generalization`
     prove the exact `C * Real.log (Real.exp 1 * (T : ℝ))` bound from Eq. (27).

4. **Iterate index typos in Appendix proofs (Appendices B–E)**:
   - *Source typo*: Several display equations in the appendix proofs write `W_t = \tilde{G}(W_t)`
     instead of `W_{t+1} = \tilde{G}_t(W_t)` (an earlier `W_T` vs. `W_t` typo in Section 4 of `v1`
     was already corrected in `v2`).
   - *Formalization*: All recursive steps in `zossIterate`, `zossMiniBatchIterate`, and
     `fullBatchGDIterate` index `t + 1` from `t` consistently.

## Source & Attribution

- **Title**: *Black-Box Generalization: Stability of Zeroth-Order Learning*
- **Authors**: Konstantinos E. Nikolakakis, Farzin Haddadpour, Dionysios S. Kalogerias, and Amin Karbasi
- **Copyright**: Copyright © 2022 Konstantinos E. Nikolakakis, Farzin Haddadpour, Dionysios S. Kalogerias, and Amin Karbasi (retained under the upstream license)
- **Source**: <https://arxiv.org/abs/2202.06880> (`arXiv:2202.06880v2`, pinned to `v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2202_06880/` and accompanying documentation) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Paper Correspondence

All declarations live in `namespace Papers.arxiv_2202_06880`:

1. **[`Papers/arxiv_2202_06880/ZoSSAlgorithm.lean`](Papers/arxiv_2202_06880/ZoSSAlgorithm.lean)**:
   - Empirical/population risk and generalization error (`empiricalRisk`, `populationRisk`,
     `generalizationError`).
   - Single-query `K`-point ZoSS directional estimator `zossDir`, update rule `zossStep`, and
     trajectory `zossIterate` (Section 2, Eqs. (3)–(5)).
   - Quadratic Taylor remainder bound `norm_zossDir_sub_directionalEstimator_le`, Lemma 1
     (`lemma1_variance_reduction_zero_mean`), Lemma 2 (`lemma2_zoss_growth_recursion_same`,
     `lemma2_zoss_growth_recursion_same_convex`, `lemma2_zoss_growth_recursion_diff`), stopping-time
     burn-in event `eventDeltaZero`, conditional recurrence `cond_zossIterate_norm_sub_le`, and
     canonical product trajectory space `zossTrajectoryMeasure`.
2. **[`Papers/arxiv_2202_06880/SingleQueryStability.lean`](Papers/arxiv_2202_06880/SingleQueryStability.lean)**:
   - Lemma 4 (`lemma3_zoss_stability_nonconvex`) and Lemma 11 (`lemma6_zoss_stability_convex`,
     Appendix B/C).
   - Product-measure generalization bridges (`expected_lipschitz_generalization_le`,
     `expected_eventDeltaZero_split_le`).
   - Theorem 5 (`theorem1_nonconvex_bounded_decreasing_tight` for Eq. (15),
     `theorem1_nonconvex_bounded_decreasing` for Eq. (16), and `theorem1_canonical`).
3. **[`Papers/arxiv_2202_06880/SingleQueryStabilityAux.lean`](Papers/arxiv_2202_06880/SingleQueryStabilityAux.lean)**:
   - Corollary 6 (`corollary1_dimensional_free`, `corollary1_canonical`, Eq. (20)).
   - Theorem 7 (`theorem2_nonconvex_unbounded_constant_log`, `theorem2_convex_unbounded_constant_log`,
     `theorem2_nonconvex_unbounded_constant_exp`, `theorem2_unbounded_constant`, Eqs. (25)–(26)).
   - Theorem 8 (`theorem3_unbounded_decreasing`, `theorem3_canonical`, Eq. (27)).
   - Convex bounded decreasing-stepsize time-splitting bound (`theorem_convex_bounded_decreasing`).
4. **[`Papers/arxiv_2202_06880/MiniBatchZoSS.lean`](Papers/arxiv_2202_06880/MiniBatchZoSS.lean)**:
   - Mini-batch ZoSS update `zossMiniBatchStep` and trajectory `zossMiniBatchIterate` (Section 4).
   - Lemma 12 (`lemma5_minibatch_sgd_growth_recursion`) and Lemma 13
     (`lemma4_minibatch_zoss_growth_recursion`, `lemma4_minibatch_zoss_growth_recursion_convex`,
     `lemma4_minibatch_zoss_growth_recursion_same`,
     `lemma4_minibatch_zoss_growth_recursion_same_convex`,
     `lemma4_minibatch_zoss_growth_recursion_diff`).
   - Lemma 9 and Theorem 14 (`theorem5_minibatch_zoss_stability`,
     `theorem5_minibatch_convex_zoss_stability`, `theorem5_minibatch_withoutReplacement`,
     `theorem5_minibatch_withReplacement`, Eq. (61)).
5. **[`Papers/arxiv_2202_06880/MiniBatchGeneralization.lean`](Papers/arxiv_2202_06880/MiniBatchGeneralization.lean)**:
   - Unconditional mini-batch stability (Lemma 9, `theorem5_minibatch_uncond_stability`).
   - Theorem 10 (Section 4 / Appendix E) for both without-replacement (`Fin m ↪ Fin n`) and
     with-replacement (`Fin m → Fin n`) uniform mini-batch sampling across logarithmic, convex
     logarithmic, exponential, and decreasing stepsize schedules
     (`theorem4_minibatch_{without,with}Replacement_{constant_log,convex_constant_log,constant_exp,decreasing}`).
6. **[`Papers/arxiv_2202_06880/FullBatchGD.lean`](Papers/arxiv_2202_06880/FullBatchGD.lean)**:
   - Corollary 15 (Appendix D): deterministic full-batch gradient descent stability
     (`corollary_GD_stability`, Eq. (62)) and generalization (`corollary_GD_generalization`,
     Eq. (63)).
   - Concrete joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`
     (`nonvacuity_witness_bounded_nonconvex`, `nonvacuity_witness_convex_unbounded`).
7. **[`Papers/arxiv_2202_06880.lean`](Papers/arxiv_2202_06880/)**:
   - Barrel module re-exporting all six formalization modules.

## Shared `PaperLib` Prerequisites

Reusable, paper-independent foundations added to `PaperLib`:

- `PaperLib/Optimization/Generalization/Recurrence.lean`: linear recurrence unrolling and finite
  product-sum bounds (`unroll_linear_recurrence_Ico_zero`, `sum_const_prod_one_add_le_exp_sub_one`,
  `sum_const_prod_one_add_le_log_of_pos`, `sum_decreasing_prod_le_min`,
  `exists_time_split_le_max_generalization_bound`, `rpow_one_div_add_one_mul_le`).
- `PaperLib/Optimization/Generalization/Stability.lean`: leave-one-out coordinate replacement,
  uniform algorithmic stability generalization inequalities, single-step gradient descent
  expansivity/non-expansivity, and mini-batch coordinate hit multiplicities (`batchHitCount`).
- `PaperLib/Probability/Moments/GaussianDirectional.lean`: standard Gaussian norm moments and
  rank-1 Gaussian directional estimator conditional `L¹` variance reduction.

## Verification

Verified under standard Lean axioms (`#print axioms` / `lake exe axioms --module`):
`propext`, `Classical.choice`, and `Quot.sound` only (no custom axioms or `sorry`s).
