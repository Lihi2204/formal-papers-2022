# Robust Constraint Tightening for Data-Driven Predictive Control (`arXiv:2203.07055v1`)

Lean 4 formalization of Christian Klöppelt, Julian Berberich, Frank Allgöwer, and Matthias A.
Müller, *"A novel constraint tightening approach for robust data-driven predictive control"*,
`arXiv:2203.07055v1` (`eess.SY`, 2022).

This formalization covers all sound definitions, lemmas, state-feedback MPC stability theorems
(Theorem 1), difference-operator companion realizations, S-lemma estimation
results, and the Section 5 two-mass-spring benchmark under standard Lean axioms, and formally
refutes Theorem 2 under all standing hypotheses (omitting broken dependents of
Theorem 2).

## Refuted Key Results

- **Theorem 2 — literal output-constraint violation** (`paper_ck.tex:471`, `arXiv:2203.07055v1`): `Papers.arxiv_2203_07055.theorem2_of_literal_output_box_false` proves under all standing hypotheses of Subsection 4.1 that the literal output-feedback OCP (Eq. (51), Eq. (51g) at `paper_ck.tex:460`) fails closed-loop output constraint satisfaction `y₀ ∈ 𝕐` at `t = 0` due to the missing `+ w̃_max` term.
- **Theorem 2 — recursive infeasibility even after output-constraint repair** (`paper_ck.tex:471`, `arXiv:2203.07055v1`): `Papers.arxiv_2203_07055.theorem2_of_repaired_recursive_feasibility_false` proves under all standing hypotheses of Subsection 4.1 that even when `+ w̃_max` is restored to Eq. (51g) (`IsFeasibleOFRepaired`) and even with zero disturbance (`w̃ ≡ 0`), the OCP becomes infeasible at `t = n` (`feasibleSetOF = ∅` and `feasibleSetOFRepaired = ∅`) and admits no closed-loop execution `IsClosedLoopRunOF`.
- **Standing-hypothesis non-vacuity for Section 4 / Theorem 2**: `Papers.arxiv_2203_07055.of_standing_hypotheses_nonvacuous` proves joint non-vacuity of all Section 4 / Theorem 2 standing hypotheses on a controllable and observable 2-state shift system (`n = 2`, `ν = 2`).
- **Scope note on Theorem 2**: Theorem 2 (`paper_ck.tex:471–539`) is the sole numbered theorem of Subsection 4.1 and has no downstream dependent corollaries or theorems in the paper (Subsection 4.2 and Section 5 are independent and verified). Accordingly, Theorem 2 is refuted directly via `Papers.arxiv_2203_07055.theorem2_of_literal_output_box_false` and `Papers.arxiv_2203_07055.theorem2_of_repaired_recursive_feasibility_false` rather than wrapped conditionally.

## Formalization Notes

1. **Full-horizon vs. per-step slack norm in the state-feedback OCP (Eqs. (8e)–(8f))**:
   In `paper_ck.tex:162–163` (`arXiv:2203.07055v1`), the
   tightened state and input constraints Eqs. (8e)–(8f) literally write
   per-step slack norms `‖σ_k(t)‖_∞` over `k = 0, ..., L - 1`, leaving the terminal slack
   component `σ_L(t)` unconstrained (whereas Lemma 2, Eq. (17), and the proof of Theorem 1 at
   `paper_ck.tex:231,252,335,366` use the full-horizon norm
   `‖σ*(t)‖_∞ = sup_{0 ≤ k ≤ L} ‖σ_k^*(t)‖_∞`). Lemma 2 (Eq. (17)) literally uses the
   full-horizon norm `‖σ*(t)‖_∞` and still holds; however, replacing `‖σ*(t)‖_∞` by the
   per-step slack norm `sup_{k < L} ‖σ_k*(t)‖_∞` fails at step `L` under the literal per-step
   slack constraints (`IsLiteralPerStepSigmaFeasibleSF`), as proved in
   `Papers.arxiv_2203_07055.erratum_ocp_sf_per_step_sigma_false`. The sharp repair using the
   full-horizon norm `‖σ(t)‖_∞` (`‖z.2.1‖`) is implemented in `IsFeasibleSF` (`StateFeedbackOCP.lean`)
   and used in `prediction_error_bound_sf` and `state_feedback_mpc_guarantees`.
2. **Terminal prediction-error subscript (Eq. (15), Eq. (34))**:
   In `paper_ck.tex:207–208, 211–212` and `paper_ck.tex:331`
   (`arXiv:2203.07055v1`), the state-tightening (`a_{α,k+n}`, `a_{σ,k+n}`) and input-tightening
   (`b_{α,k+n}`, `b_{σ,k+n}`) recursions as well as the candidate input norm bound use index
   `L - 1` instead of `L`. Counterexamples are proved in
   `Papers.arxiv_2203_07055.erratum_tight_constants_L_minus_one_strict_lt` and
   `Papers.arxiv_2203_07055.erratum_input_bound_terminal_L_minus_one_false`. The sharp
   repair using `L` is incorporated into `stateTighteningTuple` and `inputTighteningTuple`
   (`Defs.lean`) and proved in `Papers.arxiv_2203_07055.candidate_input_l1_le` and
   `Papers.arxiv_2203_07055.state_feedback_mpc_guarantees`. (Similarly, `cPeConstant` in
   `Defs.lean` uses the `(N + 1 - L)`-column block Hankel matrix `H_1(x̂^d_{[0, N - L]})` matching
   `paper_ck.tex:243` rather than the `N - L - 1` index typo at `paper_ck.tex:181`.)
3. **Slack bound horizon index (Eq. (15), Eq. (33))**:
   In `paper_ck.tex:215` and `paper_ck.tex:326` (`arXiv:2203.07055v1`),
   the slack bound uses `d̄_{N-1}` instead of `d̄_N`. A counterexample is proved in
   `Papers.arxiv_2203_07055.erratum_sigma_bound_dBar_N_minus_one_false`. The sharp repair
   using `d̄_N` is proved in `Papers.arxiv_2203_07055.candidate_sigma_linfty_le` and propagated
   into `state_feedback_mpc_guarantees`.
4. **Open-loop prediction error proof typo (Lemma 2, Eq. (22))**:
   While Lemma 2 (Eq. (17), `paper_ck.tex:227–234`, `arXiv:2203.07055v1`)
   holds (`Papers.arxiv_2203_07055.prediction_error_bound_sf`), an intermediate inequality
   in its proof (Eq. (22), `paper_ck.tex:248`) writes `d̄_{N - L - 1}` instead of
   `d̄_{N - L + k}` (whereas the immediately following step in Eq. (24) correctly uses
   `d̄_{N - L + k}`). This local proof typo is witnessed by
   `Papers.arxiv_2203_07055.erratum_pred_error_proof_dBar_sub_false`, and our proof of
   `prediction_error_bound_sf` directly uses `d̄_{N - L + k}`.
5. **Multi-step `n`-step execution vs. intermediate time steps (Theorem 1, Theorem 1(i))**:
   In `paper_ck.tex:264–278` (`arXiv:2203.07055v1`), the `n`-step MPC
   scheme applies `n`-step blocks at decision times `t = m n` (`m ∈ ℕ`), where recursive
   feasibility holds (`Papers.arxiv_2203_07055.state_feedback_mpc_guarantees`, supported by the
   non-degenerate 2-state witness `Papers.arxiv_2203_07055.sf_standing_hypotheses_nonvacuous`),
   whereas intermediate steps `t ∉ n ℕ` can become infeasible when `n ≥ 2`
   (`Papers.arxiv_2203_07055.erratum_sf_intermediate_step_infeasible`).
6. **S-lemma LMI dimension factors (Eq. (67))**:
   In `paper_ck.tex:565–571` (`arXiv:2203.07055v1`), the LMI
   block `P₂` literally writes `n w̃_max² N` using state dimension `n` and total horizon `N`
   instead of output dimension `p` and sample count `N - n` (`p w̃_max² (N - n)`), and
   `paper_ck.tex:571` writes `η ≤ √n σ̄` instead of the column-dimension factor `√c σ̄` in
   `‖M‖_∞ ≤ √c ‖M‖₂`. Counterexamples showing both literal formulas fail are proved in
   `Papers.arxiv_2203_07055.erratum_estimation_eta_energy_bound_false` and
   `Papers.arxiv_2203_07055.erratum_estimation_eta_l2_linfty_false`, and the sharp
   dimension-scaled LMI theorem is proved in `Papers.arxiv_2203_07055.sLemma_eta_sharp_repair`.
7. **Output-feedback recursive feasibility and output constraint tightening (Theorem 2, Eq. (51g))**:
   In `paper_ck.tex:460` (`arXiv:2203.07055v1`), the output
   constraint tightening Eq. (51g) omits the additive `+ w̃_max` disturbance term
   needed at `k = 0` (`y₀ = C̃_K ξ₀ + D ν₀ + w̃₀`), so closed-loop output constraint satisfaction
   `y₀ ∈ 𝕐` fails under the standing hypotheses
   (`Papers.arxiv_2203_07055.theorem2_of_literal_output_box_false`). Moreover, even when `+ w̃_max`
   is restored to Eq. (51g) (`IsFeasibleOFRepaired`) and even with zero disturbance (`w̃ ≡ 0`),
   the output-feedback OCP becomes infeasible at `t = n` because `‖Ã_K‖_∞ > 1` state growth
   combines with Eq. (51g) only constraining `k = 0, ..., L - n - 1` (for `L = 2n`)
   (`Papers.arxiv_2203_07055.theorem2_of_repaired_recursive_feasibility_false`, alongside joint
   standing-hypothesis non-vacuity `Papers.arxiv_2203_07055.of_standing_hypotheses_nonvacuous`).
   Accordingly, Theorem 2 is refuted rather than wrapped conditionally.
8. **Numerical example trajectories (Section 5, `paper_ck.tex:573–628`)**:
   The discretized 4-state, 1-input two-mass-spring system `(A, B, K)` and its `ℓ∞`-induced
   operator-norm contraction are formally verified (`twoMassSpringA`, `twoMassSpringB`,
   `twoMassSpringK`, `twoMassSpringAK`, `maxRowL1Norm_twoMassSpringA`,
   `maxRowL1Norm_twoMassSpringAK_lt`). Numerical trajectories and solver curves plotted in Figures
   1–3 were generated externally via YALMIP/MOSEK and are not part of the formal theorem statements.
9. **Canonical instantiation of system constants in Theorem 1 (`state_feedback_mpc_guarantees`)**:
   While Lemma 2 (`Papers.arxiv_2203_07055.prediction_error_bound_sf`) is proved for arbitrary
   overapproximations satisfying `IsPowerBound` and `IsDisturbanceBound`, our formalized
   Theorem 1 (`Papers.arxiv_2203_07055.state_feedback_mpc_guarantees`) instantiates `rhoA`,
   `dBar`, and `Gamma` with `canonicalPowerBound`, `canonicalDisturbanceBound`, and the
   constructive controllability-Gramian `Classical.choose` gain (from
   `exists_hasDeadbeatGain_of_isControllable`), rather than arbitrary overapproximations
   `IsPowerBound` / `IsDisturbanceBound` / `HasDeadbeatGain`. In addition, the offline data
   `nu_d` and `xHat_d` (and hence `cPe`) are fixed upfront in the theorem context matching
   Assumption 1, before choosing the disturbance bound `wBar`.

## Source & Attribution

- **Title**: *A novel constraint tightening approach for robust data-driven predictive control*
- **Author(s)**: Christian Klöppelt, Julian Berberich, Frank Allgöwer, Matthias A. Müller
- **Copyright**: Copyright © 2022 Christian Klöppelt, Julian Berberich, Frank Allgöwer, Matthias A. Müller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07055 (`arXiv:2203.07055v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Source Correspondence

### Reusable `PaperLib` Modules

- `PaperLib.Optimization.Control.Willems.Basic`: block Hankel matrices (`Matrix.colBlockHankel`),
  sequential persistency of excitation (`Matrix.IsColPersistentlyExciting`), discrete-time LTI
  input-output trajectories (`Matrix.seqLtiOutput`, `Matrix.IsLtiTrajectory`,
  `Matrix.seqLtiBehavior`), and column-shift invariants.
- `PaperLib.Optimization.Control.Willems.FundamentalLemma`: general Willems' fundamental lemma
  (`Matrix.seq_willems_fundamental_lemma`) for controllable discrete-time LTI systems.
- `PaperLib.Optimization.Control.Willems.Witnesses`: non-vacuity witnesses for sequential
  persistency of excitation and Willems' fundamental lemma.

### Paper Modules (`Papers.arxiv_2203_07055`)

| Paper Section / Reference | Lean Declaration(s) | Module |
| --- | --- | --- |
| Eq. (1), Eq. (4) | `preStabMatrix`, `preStabInput`, `IsDisturbedStateTrajectory` | `Defs.lean` |
| Lemma 1 | `willems_lemma_paper` | `StateFeedbackOCP.lean` |
| Eqs. (6)–(7), Remark 1 | `cumulatedDisturbance`, `undisturbedState`, `effDisturbanceWithMeasNoise` | `Defs.lean` |
| Eq. (8) (Eqs. (8a)–(8f)) | `DecisionSF`, `stageCostSF`, `objectiveSF`, `IsFeasibleSF`, `optimalValueSF`, `exists_optimal_sf` | `StateFeedbackOCP.lean` |
| Eqs. (9)–(13) | `canonicalPowerBound`, `canonicalDisturbanceBound`, `norm_cumulatedDisturbance_le`, `HasDeadbeatGain`, `exists_hasDeadbeatGain_of_isControllable`, `cPeConstant` | `Defs.lean` |
| Eqs. (14)–(15) | `cAlpha`, `cSigma`, `aU`, `aAlpha`, `aSigma`, `aC`, `bU`, `bAlpha`, `bSigma`, `bC` | `Defs.lean` |
| Lemma 2 (Eq. (17)) | `openLoopPredictedState`, `prediction_error_bound_sf` | `StateFeedbackOCP.lean` |
| Eqs. (30)–(35) | `IsClosedLoopRunSF`, `candidateDecisionSF`, `candidate_input_l1_le`, `candidate_alpha_l1_le`, `candidate_sigma_linfty_le`, `candidate_prefix_constraints_sf` | `StateFeedbackCandidate.lean` |
| Theorem 1 (Theorem 1(i)–(ii)) | `state_feedback_mpc_guarantees`, `sf_standing_hypotheses_nonvacuous` | `StateFeedbackStability.lean` |
| Section 3 & Subsection 4.2 formalization-note counterexamples | `erratum_ocp_sf_per_step_sigma_false`, `erratum_tight_constants_L_minus_one_strict_lt`, `erratum_sigma_bound_dBar_N_minus_one_false`, `erratum_pred_error_proof_dBar_sub_false`, `erratum_sf_intermediate_step_infeasible`, `erratum_input_bound_terminal_L_minus_one_false` | `StateFeedbackErrata.lean`, `StateFeedbackSlackErratum.lean` |
| Subsection 3.3, Eq. (43) | `IsFeasibleGammaEst`, `gammaEstInnerObj`, `noisyCpeApprox`, `hankelInputDistState_eq_undist_of_zero_noise`, `gammaEst_feasible_steers_to_zero_of_zero_noise` | `EstimationAndExamples.lean` |
| Subsection 4.1 (Eqs. (45)–(50)) | `ExtIdx`, `assembleExtState`, `IsDiffOpTrajectory`, `extCompanionA`, `extCompanionB`, `extCompanionC`, `extCompanionE`, `extCompanion_step_eq`, `cumulatedDisturbanceOF`, `norm_cumulatedDisturbanceOF_le` | `OutputFeedbackOCP.lean` |
| Eq. (51) (Eqs. (51c)–(51g)) | `DecisionOF`, `stageCostOF`, `objectiveOF`, `IsFeasibleOF`, `optimalValueOF`, `exists_optimal_of` | `OutputFeedbackOCP.lean` |
| Subsection 4.1, Eq. (52) | `IsIossLyapMatrixOF`, `iossLyapWeightedOF`, `compositeLyapWeightedOF`, `candidateDecisionOF`, `candidateAlphaOF_hankel_eq`, `IsClosedLoopRunOF` | `OutputFeedbackBlockStep.lean` |
| Theorem 2 refutations | `theorem2_of_literal_output_box_false`, `theorem2_of_repaired_recursive_feasibility_false`, `of_standing_hypotheses_nonvacuous` | `OutputFeedbackRefutation.lean` |
| Subsection 4.2, Eq. (67) | `euclidNormSq_le_card_mul_linftySq`, `sLemma_lmi_quad_bound`, `maxRowL1Norm_le_sqrt_card_mul_opNorm`, `sLemma_eta_sharp_repair` | `EstimationAndExamples.lean`, `StateFeedbackErrata.lean` |
| Section 5 | `twoMassSpringA`, `twoMassSpringB`, `twoMassSpringK`, `twoMassSpringAK`, `maxRowL1Norm_twoMassSpringA`, `maxRowL1Norm_twoMassSpringAK_lt` | `EstimationAndExamples.lean` |
