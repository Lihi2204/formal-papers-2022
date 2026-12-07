# Input-to-State Safety with Input Delay in Longitudinal Vehicle Control (`arXiv:2205.14567v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, control barrier function (CBF) conditions, predictor-feedback safety guarantees, tunable input-to-state safety (TISSf) theorems, prediction-error robustness bounds, and connected automated truck (CAT) application in Tamas G. Molnar, Anil Alan, Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, *Input-to-State Safety with Input Delay in Longitudinal Vehicle Control* (`arXiv:2205.14567v2`).

## Formalization Notes

The notes below record a minor inequality discrepancy identified while formalizing the compiled source `tds2022.tex` (`arXiv:2205.14567v2`, *Input-to-State Safety with Input Delay in Longitudinal Vehicle Control* by Tamas G. Molnar, Anil Alan, Adam K. Kiss, Aaron D. Ames, and Gábor Orosz).

### 1. Strict Positivity of $\frac{\partial \gamma}{\partial h}$ in Appendix A, Eq. `(A.4)`

- **Source location**: `tds2022.tex` (`arXiv:2205.14567v2`), Appendix A, unlabeled display Eq. `(A.4)`, lines 759–764.
- **Compiled source statement**: Under the hypotheses of Theorems 3 and 4 ($\alpha \in \mathcal{K}_{\infty}^{\rm e}$ with $\alpha^{-1} \in \mathcal{K}_{\infty}^{\rm e}$ continuously differentiable, and $\sigma : \mathbb{R} \to \mathbb{R}_{>0}$ continuously differentiable with $\sigma'(r) \le 0$ for all $r \in \mathbb{R}$), Eq. `(A.4)` writes
  $$\frac{\partial \gamma}{\partial h}(h(x_{\rm p}), \delta) = -\frac{\mathrm{d}\alpha^{-1}}{\mathrm{d}r}\!\left(-\frac{\delta^2}{4\sigma(h(x_{\rm p}))}\right)\frac{\delta^2 \sigma'(h(x_{\rm p}))}{4\sigma(h(x_{\rm p}))^2} > 0,$$
  stating in prose that "the derivative of $\alpha^{-1} \in \mathcal{K}_{\infty}^{\rm e}$ above is positive while $\sigma'(h(x_{\rm p})) \le 0$."
- **Note**: The product of a nonnegative quantity $(\alpha^{-1})'(\cdot) \ge 0$ and a nonpositive quantity $\sigma'(h(x_{\rm p})) \le 0$ with a minus sign and $\delta^2 \ge 0$ is nonnegative ($\ge 0$), rather than strictly positive ($> 0$):
  1. When $\delta = 0$ (the zero-disturbance boundary case) or $\sigma'(h(x_{\rm p})) = 0$ (permitted by $\sigma'(r) \le 0$), the right-hand side vanishes.
  2. Even when $\delta > 0$ and $\sigma'(r) < 0$ for all $r \in \mathbb{R}$, a continuously differentiable extended class-$\mathcal{K}_\infty$ function $\alpha^{-1}$ is strictly increasing rather than everywhere strictly positive-derivative, so $(\alpha^{-1})'$ can vanish at isolated inflection points. For example, taking $n = m = 1$, $h(x) = x_0$, $f(t, x) = 0$, $g(t, x) = I_1$, $\sigma(r) = \mathrm{e}^{-r}$ (which satisfies $\sigma(r) > 0$ and $\sigma'(r) = -\mathrm{e}^{-r} < 0$ everywhere), $\delta = 2 > 0$, $x = 0$, and $\alpha(r) = \mathrm{sgn}(r + 1)|r + 1|^{1/3} - 1$ (whose inverse $\alpha^{-1}(y) = (y + 1)^3 - 1$ belongs to $\mathcal{K}_{\infty}^{\rm e}$ and is $C^\infty$), all hypotheses of Theorems 3 and 4 hold, yet $(\alpha^{-1})'(-1) = 0$ and hence $\frac{\partial \gamma}{\partial h}(h(0), 2) = 0$.
- **Formalization & repair**:
  - Formal counterexample: `Papers.arxiv_2205_14567.appendix_eq_A4_strict_pos_counterexample` in [DelayedInputToStateSafety.lean](Papers/arxiv_2205_14567/DelayedInputToStateSafety.lean).
  - Adjusted formulation: `Papers.arxiv_2205_14567.deriv_issfMargin_nonneg` in [InputToStateSafety.lean](Papers/arxiv_2205_14567/InputToStateSafety.lean) and `Papers.arxiv_2205_14567.appendix_eq_A4_repaired` in [DelayedInputToStateSafety.lean](Papers/arxiv_2205_14567/DelayedInputToStateSafety.lean) prove the sharp nonnegativity bound
    $$\frac{\partial \gamma}{\partial h}(h(x), \delta) \ge 0 \qquad \text{and} \qquad 1 + \frac{\partial \gamma}{\partial h}(h(x), \delta) \ge 1 > 0,$$
    which suffices for the equivalence between Eqs. `(A.2)` and `(A.5)` and preserves Theorems 3 and 4 verbatim.

## Source & Attribution

- **Title**: *Input-to-State Safety with Input Delay in Longitudinal Vehicle Control*
- **Author(s)**: Tamas G. Molnar, Anil Alan, Adam K. Kiss, Aaron D. Ames, Gabor Orosz
- **Copyright**: Copyright © 2022 Tamas G. Molnar, Anil Alan, Adam K. Kiss, Aaron D. Ames, Gabor Orosz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14567 (`arXiv:2205.14567v2`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled definitions, lemmas, propositions, theorems, and remarks in `tds2022.tex` (`arXiv:2205.14567v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2205_14567`. Numerical ODE simulations and trajectory plots (`Figs. 1–3`) are not re-executed in Lean, while the concrete Table 1 parameter regime and steady highway cruising equilibrium are formally verified (`table1_truck_joint_nonvacuity`).
- **Source discrepancy note**: Appendix A, unlabeled display Eq. `(A.4)` states $\frac{\partial\gamma}{\partial h}(h(x_{\rm p}), \delta) > 0$, whereas the sharp bound is $\frac{\partial\gamma}{\partial h}(h(x_{\rm p}), \delta) \ge 0$ (yielding $1 + \frac{\partial\gamma}{\partial h} \ge 1 > 0$). Both a formal counterexample to strict positivity and the adjusted formulation are proved; see `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2205_14567/Preliminaries.lean) | Extended class-$\mathcal{K}_\infty$ functions (`IsExtendedClassKInf`), Euclidean spaces `State n` and `Input m`, `safeSet`, Lie derivatives (`lieDerivF`, `lieDerivG`, `lieDerivGTranspose`, `barrierDeriv`, `supBarrierDeriv`), `IsCaratheodorySol`, chain rule, and last-exit comparison |
| [DelayFreeSafety.lean](Papers/arxiv_2205_14567/DelayFreeSafety.lean) | Delay-free CBFs (`IsCBFWith`, `IsCBF`) and forward invariance (`safety_of_cbf`, `safety_of_cbfWith`, `safety_of_cbf_classical`) via Nagumo's viability theorem |
| [DelaySafety.lean](Papers/arxiv_2205_14567/DelaySafety.lean) | Input history space $\mathcal{B}$ (`InputHistory`), predictor semi-flow $\Psi$ (`predictorFlow`), delay CBFs (`IsDelayCBFWith`, `IsDelayCBF`), predictor safety (`safety_of_delay_cbf`, `safety_of_delay_cbfWith`), and $\tau = 0$ reduction |
| [InputToStateSafety.lean](Papers/arxiv_2205_14567/InputToStateSafety.lean) | Delay-free TISSf-CBFs (`IsTISSfCBFWith`, `IsTISSfCBF`), ISSf margin $\gamma(r, \delta)$ (`issfMargin`), thickened safe set $S_\delta$ (`issfSafeSet`), TISSf controller modification (`tissfModify`), and `safety_of_tissf_cbf` |
| [DelayedInputToStateSafety.lean](Papers/arxiv_2205_14567/DelayedInputToStateSafety.lean) | Disturbed predictor semi-flow $\Psi_d$ (`disturbedPredictorFlow`), delayed TISSf-CBFs (`IsDelayTISSfCBF`), predictor TISSf safety (`safety_of_delay_tissf_cbf`), prediction-error robustness (`safety_of_approx_predictor_tissf_cbf`, `safety_of_approx_predictor_lipschitz_error`), and Appendix A Eq. `(A.4)` counterexample/repair |
| [TunableGainTISSf.lean](Papers/arxiv_2205_14567/TunableGainTISSf.lean) | Exponential and reciprocal tunable gains (`expTunableGain`, `reciprocalGain`), TISSf controller modification (`safety_of_tissfModify`), Remark 2 violation bounds (`issfSafeSet_subset_gt_of_large_gain`), and zero-horizon delay-free TISSf reduction (`safety_of_delayFree_as_approx_predictor`) |
| [VehicleControl.lean](Papers/arxiv_2205_14567/VehicleControl.lean) | CAT longitudinal dynamics (`truckDrift`, `truckInputMatrix`, `truckBarrier`), nominal car-following controller (`truckNominalCtrl`), and delay-free / predictor-feedback CAT safety (`safety_truck_delayFree`, `safety_truck_delay`) |
| [ActuatorLagVehicleControl.lean](Papers/arxiv_2205_14567/ActuatorLagVehicleControl.lean) | 4-state unmodeled actuator lag projection (`lagTruck_projects_to_disturbed_truck`, `lagTruck_disturbance_bound`), frozen-acceleration predictor (`frozenPredictorFlow`), TISSf CAT safety theorems, and Table 1 joint witness (`table1_truck_joint_nonvacuity`) |

## Source-to-Lean Correspondence

Under the `ifacconf` document class used in `tds2022.tex`, definitions, theorems, and remarks are numbered sequentially across the entire paper (Definitions 1–4, Theorems 1–4, Remarks 1–2) rather than by section.

| Paper Reference (`tds2022.tex`) | Lean Declaration (`Papers.arxiv_2205_14567.*`) |
|:--- |:--- |
| Section 2, Eqs. `(1)–(4)` & Problem Statement 1 | `truckDrift`, `truckInputMatrix`, `truckBarrier`, `isCBFWith_truck`, `isDelayCBFWith_truck` |
| Section 3.1, Eqs. `(5)–(7)` & Footnote 1 | `closedLoopField`, `safeSet`, `lieDerivF`, `lieDerivG`, `barrierDeriv`, `supBarrierDeriv`, `IsExtendedClassKInf` |
| Section 3.1, Definition 1 (Eq. `(8)`) | `IsCBFWith`, `IsCBF` |
| Section 3.1, Theorem 1 (Eq. `(9)`) | `safety_of_cbf`, `safety_of_cbfWith`, `safety_of_cbf_classical` |
| Section 3.2, Eqs. `(10)–(14)` | `InputHistory`, `historyShift`, `predictorFlow`, `predictorFlow_eq_add_intervalIntegral`, `trajectory_eq_predictorFlow` |
| Section 3.2, Definition 2 (Eq. `(15)`) | `IsDelayCBFWith`, `IsDelayCBF`, `isDelayCBF_zero_iff` |
| Section 3.2, Theorem 2 (Eq. `(16)`) | `safety_of_delay_cbf`, `safety_of_delay_cbfWith`, `safety_delay_zero_reduction` |
| Section 3.3, Eqs. `(17)–(19)` & Table 1 | `speedPolicy`, `rangePolicy`, `truckNominalCtrl`, `barrierDeriv_truckNominalCtrl_ge`, `safety_truck_delayFree`, `safety_truck_delay`, `table1_truck_joint_nonvacuity` |
| Section 4.1, Eqs. `(20)–(23)` | `disturbedClosedLoopField`, `issfMargin`, `issfBarrier`, `issfSafeSet` |
| Section 4.1, Definition 3 (Eq. `(24)`) | `IsTISSfCBFWith`, `IsTISSfCBF`, `expTunableGain`, `reciprocalGain` |
| Section 4.1, Theorem 3 (Eqs. `(25)–(26)`) | `tissfModify`, `safety_of_tissf_cbf`, `safety_of_tissf_cbfWith`, `safety_of_tissfModify` |
| Section 4.2, Eqs. `(27)–(28)` | `disturbedPredictorFlow`, `trajectory_eq_disturbedPredictorFlow` |
| Section 4.2, Definition 4 (Eq. `(29)`) | `IsDelayTISSfCBFWith`, `IsDelayTISSfCBF`, `isDelayTISSfCBF_zero_iff` |
| Section 4.2, Theorem 4 (Eq. `(30)`) | `safety_of_delay_tissf_cbf`, `safety_of_delay_tissf_cbfWith` |
| Section 4.2, Remark 1 & Remark 2 | `idealInputOfTraj`, `effectiveDisturbance`, `safety_of_approx_predictor_tissf_cbf`, `safety_of_approx_predictor_lipschitz_error`, `issfSafeSet_subset_gt_of_large_gain`, `safety_of_delayFree_as_approx_predictor` |
| Section 4.3, Eqs. `(31)–(32)` | `lagTruck_projects_to_disturbed_truck`, `frozenPredictorFlow`, `truckTissfDelayFreeCtrl`, `safety_truck_tissf_delayFree`, `safety_truck_tissf_delay_ideal`, `safety_truck_tissf_delay_approx` |
| Appendix A, Eqs. `(A.1)–(A.9)` | `fderiv_issfBarrier_apply`, `deriv_issfMargin_nonneg`, `barrierDeriv_disturbed_ge`, `issfBarrier_fderiv_nonneg_of_nonpos`, `issfSafeSet_invariant_along_shifted`, `appendix_eq_A4_strict_pos_counterexample`, `appendix_eq_A4_repaired` |
