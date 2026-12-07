# Improved Maximum-Likelihood Quantum Amplitude Estimation (`arXiv:2209.03321`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Adam Callison and Dan E. Browne, *Improved maximum-likelihood quantum amplitude estimation* (`arXiv:2209.03321`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved maximum-likelihood quantum amplitude estimation*
- **Author(s)**: Adam Callison, Dan E. Browne
- **Copyright**: Copyright © 2022 Adam Callison, Dan E. Browne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03321 (`arXiv:2209.03321`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

This formalization covers all analytical definitions, theorems, derivations, algorithm invariants, and worked schedule computations in `arXiv:2209.03321` (Sections 2–5 and Appendices A–B), under standard Lean axioms:

- **Asymptotic Gaussian model**: Following the paper's own analysis (`main.tex:75, 254, 408, 621–632, 775`), the Section 3 precision, shot-count, and speedup formulas are proved as exact theorems for the asymptotic Gaussian law `ProbabilityTheory.gaussianReal a I(a)⁻¹` (rather than assuming a separate unproved Bernstein–von Mises heuristic); Section 4 (`ExceptionalValues.lean`) rigorously establishes both the failure of Bernstein–von Mises log-likelihood regularity at exceptional angles and its `C^∞` recovery away from them.
- **Numerical simulations**: Empirical Monte Carlo scatter and quantile plots (Sections 3.2 and 5.1, Figs. 3–7) are outside formal theorem scope, while the exact mathematical formulas underlying them (`eq:exceptional_values` and the concrete `d = 16` and `d = 50` schedules) are formally verified.
- **Canonical upstream carriers**:
  - `CslibFrontier` (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `CslibFrontier.Foundations.Quantum.Measurement`): `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`.
  - `TauCeti` (`TauCeti.Analysis.SpecialFunctions.Erf.Basic`, `TauCeti.Probability.Distributions.Gaussian.Cdf`): `TauCeti.Real.erf`, `TauCeti.Real.erfc`, `Real.erfInv`, `TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one`, `TauCeti.Probability.cdf_gaussianReal_zero_one`.
  - `Mathlib`: `ProbabilityTheory.binomial`, `ProbabilityTheory.gaussianReal`, `MeasureTheory.Measure.pi`, `ProbabilityTheory.iIndepFun_pi`, `Real.arcsin`, `Real.logb`.

## Modules and Source Mapping

| Source item (`main.tex`) | Lean module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| §2.1–2.2 Problem definition, `Ô`, `|A⟩`, `θ_a`, `Q̂` (`main.tex:94–139`, `eq:groverQ`) | `GroverQAE.lean` | `goodOracle`, `preparedState`, `targetAmplitude`, `amplitudeAngle`, `groverIterator`, `groverIterator_eigenvectorPlus`, `groverIterator_eigenvectorMinus`, `groverEigenvectors_orthonormal`, `span_groverEigenvectors_eq` |
| §2.2 Conventional QAE precision & call count (`main.tex:161–178`) | `GroverQAE.lean` | `RelativePrecision`, `AdditivePrecision`, `sin_sq_min_pi_sub`, `abs_sin_sq_sub_sin_sq_le`, `conventionalQAECalls_eq` |
| §2.5 Grover iteration `Q̂^d |A⟩` & `p_d(θ_a)` (`main.tex:280–293`, `eq:Qdj_action`, `eq:goodstateprob`) | `GroverQAE.lean` | `groverIterator_pow_apply`, `goodProb`, `goodProbAmp`, `measureProb_groverIterator_pow`, `witnessUnitary_targetAmplitude` |
| §2.5 & Appendix A Likelihoods & Fisher information (`main.tex:295–366, 798–870`, `eq:singledepth_lf`, `eq:lf`, `eq:fisher_info_predef`, `eq:fisher_info`) | `FisherInformation.lean` | `singleDepthLikelihood`, `recordLikelihood`, `binomialRecordMeasure`, `hasDerivAt_goodProbAmp`, `deriv_goodProbAmp_sq`, `hasDerivAt_log_singleDepthLikelihoodAmp`, `binomial_variance`, `singleShot_fisherInfo_eq`, `singleDepth_fisherInfo_eq`, `weightedRecord_fisherInfo_eq`, `record_fisherInfo_eq` |
| §2.5.1 Exponential schedule `D_EXP` sums & RMSE (`main.tex:349–396`, `eq:expsched`–`eq:epsilonscaling`) | `PrecisionScaling.lean` | `expSchedule`, `scheduleSum1_expSchedule`, `scheduleSum2_expSchedule`, `scheduleSum1_expSchedule_bounds`, `scheduleSum2_expSchedule_bounds`, `sqrt_sum1_div_sum2_expSchedule_le`, `gaussian_rmse_eq_mlqae` |
| §3 Targeting precision `(ε, δ)` & small-`δ` scaling (`main.tex:412–445`, `eq:fisher_info_from_eps_delta`–`eq:epsilondeltascaling`) | `PrecisionScaling.lean` | `requiredFisherInfo`, `requiredShotsAt`, `requiredShots`, `gaussianReal_Icc_precision_eq_erf`, `gaussian_precision_prob_eq_iff`, `requiredShotsAt_le_requiredShots`, `requiredShots_worstCase_guarantee`, `erfInv_sq_le_log_inv`, `tendsto_erfInv_sq_div_log_sqrt_pi_div`, `eps_sqrt_requiredCalls_expSchedule_le` |
| §3.1 Depth-limited trade-off & speedup factor `R_d` (`main.tex:447–505`, `eq:kpscaling`, `eq:speedupfactorscaling`) | `PrecisionScaling.lean` | `depthLimited_calls_bound`, `classical_scheduleSums`, `requiredCalls_classical_div_eq_speedupFactor`, `speedupFactor_expSchedule`, `speedupFactor_expSchedule_bounds`, `tendsto_speedupFactor_expSchedule_div` |
| Appendix B Generalized exponential base `ν → 2` (`main.tex:473–478, 871–907`, `eq:expschednu`) | `PrecisionScaling.lean` | `expScheduleNu`, `IsOptimalExpBase`, `nuLower_pow`, `nuUpper_pow`, `exists_optimalExpBase`, `optimalExpBase_bounds`, `tendsto_nuLower`, `tendsto_nuUpper`, `tendsto_optimalExpBase`, `expScheduleNu_fifty` |
| §3.2 & §4 Exceptional values & Bernstein–von Mises breakdown (`main.tex:536–541, 571–634`, `eq:exceptional_values`) | `ExceptionalValues.lean` | `exceptionalAngle`, `exceptionalAmplitude`, `goodProbAmp_eq_zero_or_one_iff`, `goodProbAmp_zero_depth_strict`, `goodProb_exceptionalAngle_symm`, `singleDepthLikelihood_exceptionalAngle_symm`, `exists_mirror_angle_same_likelihood`, `recordLikelihood_exceptionalAngle_eq_zero`, `tendsto_log_singleDepthLikelihood_atBot`, `not_differentiableAt_log_singleDepthLikelihood`, `contDiffOn_log_recordLikelihood` |
| §5 Depth jittering heuristic (Algorithm 1) & weighted analysis (`main.tex:635–734`, `alg:depthjitter`, `eq:SD1jitter`, `eq:SD2jitter`) | `DepthJittering.lean` | `depthJitter`, `depthJitter_spec`, `depthJitter_exp16`, `depthJitter_exp50`, `weightedScheduleSum1`, `weightedScheduleSum2`, `weightedScheduleSums_uniform`, `symmetricBlock_weighted_mean_linear`, `symmetricBlock_weighted_mean_sq`, `topBlock_weighted_mean_linear`, `ceilShotAlloc_fisherInfo_ge`, `actualCalls_bounds`, `tendsto_jittered_actualCalls_ratio` |

## Formalization Notes

Three minor typographical or intermediate-step discrepancies in `main.tex` (`arXiv:2209.03321`) were clarified during formalization; each is documented with a compiling witness theorem under standard Lean axioms, and none affects the paper's main analytical conclusions:

1. **Second coefficient in `eq:Qdj_action` (`main.tex:284`; also repeated ket label at `main.tex:280`)**: The displayed equation prints `Q̂^{d_j} |A⟩ = sin[(2 d_j + 1) θ_a] |A_G⟩ + sin[(2 d_j + 1) θ_a] |A_B⟩` with `sin` on both terms rather than `cos` on `|A_B⟩`. As shown by `Papers.arxiv_2209_03321.grover_action_literal_sin_sin_false` (on the concrete `1`-qubit witness `witnessUnitary` with `a = 1/4`, `θ_a = π/6`, `d = 0`), the literal `sin + sin` vector has squared norm `1/2 ≠ 1`. The repaired identity `Papers.arxiv_2209_03321.groverIterator_pow_apply` proves `Q̂^d |A⟩ = sin[(2d + 1) θ_a] |A_G⟩ + cos[(2d + 1) θ_a] |A_B⟩`, which yields `eq:goodstateprob` (`measureProb_groverIterator_pow`).
2. **Maximum-depth index in `D_EXP` (`main.tex:384`)**: For `D_EXP = {d_0 = 0} ∪ {d_j = 2^{j-1}}_{j=1}^{q-1}` (`main.tex:380`), the maximum depth is `d_{q-1} = 2^{q-2}`, whereas the prose writes `d ≡ d_{q-2}`. As witnessed by `Papers.arxiv_2209_03321.expSchedule_index_typo_counterexample` at `q = 3` (`D_EXP = [0, 1, 2]`), `S_{D_EXP}^{(1)} = 9`, whereas substituting `d_{3-2} = d_1 = 1` into `4d + log₂ d` gives `4`. With `d = d_{q-1} = 2^{q-2}`, both closed forms `eq:SD1exp` and `eq:SD2exp` hold identically (`scheduleSum1_expSchedule`, `scheduleSum2_expSchedule`).
3. **Sign in intermediate derivative step of Appendix A (`main.tex:838, 845`)**: In computing `(∂/∂ã) p_{d_j}(ã)`, the step replacing `sin[(2 d_j + 1) θ_ã] cos[(2 d_j + 1) θ_ã]` with `+√(p_{d_j}(ã) [1 - p_{d_j}(ã)])` omits the sign factor `sgn(sin · cos)`. As witnessed by `Papers.arxiv_2209_03321.deriv_goodProbAmp_sign_counterexample` at `d = 1`, `a = 1/2`, the true derivative is `-3` while the positive square-root expression equals `+3`. Because the score function is squared at `main.tex:854` (`deriv_goodProbAmp_sq`), the sign cancels and the resulting Fisher information identity (`singleShot_fisherInfo_eq`, `record_fisherInfo_eq`) holds exactly.
