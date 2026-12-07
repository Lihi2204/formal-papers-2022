# Discrete-Time Flatness and Linearization Along Trajectories (`arXiv:2210.09247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bernd Kolar, Johannes Diwold, Conrad Gstöttner, and Markus Schöberl**,
*"Discrete-time Flatness and Linearization along Trajectories"*, `arXiv:2210.09247v1`, published in
*IFAC-PapersOnLine* 56(2), 2023, pp. 2877–2882 (`DOI: 10.1016/j.ifacol.2023.10.1405`).

## Source & Attribution

- **Title**: *Discrete-time Flatness and Linearization along Trajectories*
- **Author(s)**: Bernd Kolar, Johannes Diwold, Conrad Gstöttner, Markus Schöberl
- **Copyright**: Copyright © 2022 Bernd Kolar, Johannes Diwold, Conrad Gstöttner, Markus Schöberl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09247 (`arXiv:2210.09247v1`); DOI: https://doi.org/10.1016/j.ifacol.2023.10.1405; *IFAC-PapersOnLine* Volume 56, Issue 2, 2023, Pages 2877–2882.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2210_09247.lean` and `Papers/arxiv_2210_09247/*.lean`) and companion `README.md` file are an AI-generated mathematical formalization adapted from `arXiv:2210.09247v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, examples, and statement-discrepancy repairs in
`IFAC_2023.tex` (`arXiv:2210.09247v1`) are formalized inside `namespace Papers.arxiv_2210_09247`.
Two minor compiled-source statement discrepancies and their formal repairs (with compiling nonlinear
counterexamples) are documented under [`## Formalization Notes`](#formalization-notes).

## Formalization Notes

Two minor statement discrepancies in `arXiv:2210.09247v1` (`IFAC_2023.tex`) were identified and
resolved with both compiling counterexamples under all standing hypotheses and sharp formal
repairs:

1. **State summation index in the trajectory-evaluated linearized difference-equation identity
   (`IFAC_2023.tex:623`, `arXiv:2210.09247v1`)**: After deriving the un-evaluated identity with
   Einstein contraction over $s$ (`IFAC_2023.tex:614-616`), the trajectory-evaluated display at
   line 623 prints the free row index $i$ in place of the contracted state index $s$ inside
   $F_{x,j}^{i,\alpha^j}(k)$. On the smooth, globally submersive $2$-state, $1$-input autonomous
   shift system $f(k, x, u) = (x^2, u^1)$ around equilibrium $(0, 0)$ with $g(k, x, u) = x^1$,
   $\varphi(k, x, u) = x^1$, $F_x(k, y, y_{[1]}) = (y, y_{[1]})$, and
   $F_u(k, y, y_{[1]}, y_{[2]}) = y_{[2]}$ ($r^1 = 2$), the uncontracted right-hand side evaluates
   to $0 \neq 1$ at $k = 0$, $i = 0$, $\Delta y = (0, 1, 0)$
   (`Papers.arxiv_2210_09247.exists_locallyFlatOutputAlong_refuting_uncontracted_state_index`).
   Contracting $A_s^i(k)$ with $F_{x,j}^{s,\alpha^j}(k)$ (matching line 615) restores the exact
   identity (`Papers.arxiv_2210_09247.IsLocallyFlatOutputAlong.linParam_diff_eq_sum`).
2. **Same-step matrix product $A(k) B(k) = 0$ vs. adjacent-step product $A(k + 1) B(k) = 0$ for
   time-varying reachability (`IFAC_2023.tex:740-743`, `arXiv:2210.09247v1`)**: In Section 4.2,
   non-reachability of the linearized time-varying system is deduced from $A(k) B(k) = 0$ for all
   $k$. For discrete-time linear time-varying systems $\Delta x(k + 1) = A(k)\Delta x(k) +
   B(k)\Delta u(k)$ with $m < n$, the same-step identity $A(k) B(k) = 0$ for all
   $k \in \mathbb{Z}$ does not preclude submersivity, uniform $2$-step reachability, linear
   flatness, or nonlinear local flatness around an equilibrium
   (`Papers.arxiv_2210_09247.exists_submersive_reachable_flat_ltv_with_A_mul_B_eq_zero`,
   `Papers.arxiv_2210_09247.exists_locallyFlatAroundEquilibrium_with_linStateMat_mul_linInputMat_eq_zero`).
   The adjacent-step annihilation condition $A(k + 1) B(k) = 0$ collapses every positive-horizon
   zero-state rollout to $\mathrm{im}(B(k_0 + N - 1))$
   (`Papers.arxiv_2210_09247.ltvRollout_zero_of_mul_succ_eq_zero`), precluding steerability,
   uniform reachability, linear flatness, and nonlinear local flatness
   (`Papers.arxiv_2210_09247.not_isLinearSteerableBetween_of_mul_succ_eq_zero`,
   `Papers.arxiv_2210_09247.not_isLinearFlat_of_mul_succ_eq_zero`,
   `Papers.arxiv_2210_09247.not_isLocallyFlatAlong_of_mul_succ_eq_zero`). Because the
   Section 4.2 system `nonFlatSys` satisfies $A(k_1) B(k_2) = 0$ for all $k_1, k_2 \in \mathbb{Z}$
   (`Papers.arxiv_2210_09247.nonFlatSys_linStateMat_mul_linInputMat_eq_zero`), all Section 4.2
   non-reachability and non-flatness conclusions hold as stated.

## Module Map

All modules are re-exported by [`Papers/arxiv_2210_09247.lean`](Papers/arxiv_2210_09247/):

| Module | Paper Section | Mathematical Content |
| :--- | :--- | :--- |
| [`DiscreteSystems.lean`](Papers/arxiv_2210_09247/DiscreteSystems.lean) | Section 2 (`eq:sys`–`eq:backward_shift_operator`) | Jacobians (`jacobianMatrix`, `jacobianStateMatrix`, `jacobianInputMatrix`, `jacobianSplitMatrix`, `jacobianExtMatrix`), rank/determinant criteria, `IsDiscreteTrajectory`, `IsSubmersiveAt`, `IsSubmersiveAlong`, `IsRegularExtensionAt`, `IsSystemExtensionAlong`, existence of regular extensions and smooth local inverses, state-only local inversion when $\mathrm{rank}(\partial_x f) = n$ (`exists_stateInverse_along_of_rank_jacobianStateMatrix_eq`), `ShiftCoord`, and shift operators `shiftOp`, `iterShiftOp`, `backwardShiftOp`. |
| [`ShiftLinearization.lean`](Papers/arxiv_2210_09247/ShiftLinearization.lean) | Section 3 (`eq:v_lin`–`eq:lin_after_shift`) | Coordinate partial derivatives (`partialZeta`, `partialX`, `partialU`), un-evaluated Lie-derivative linearization `linDeriv` and sum expansion, linearized shifts `shiftLinOp` and `iterShiftLinOp`, partial-derivative commutation rules, and `linDeriv_iterShiftOp_eq_iterShiftLinOp`. |
| [`LtvSystems.lean`](Papers/arxiv_2210_09247/LtvSystems.lean) | Section 3 (`eq:sys_lin_traj`–`eq:Delta_zeta`) & Section 4.2 | Reuses canonical discrete-time LTV rollout, state-transition, variation-of-constants, trajectory, reachability, and adjacent-step annihilation declarations from `PaperLib.Optimization.Control.Controllability.DiscreteTimeVarying` (`ltvRollout`, `ltvStateTransition`, `IsLinearTrajectory`, `IsLinearSteerableBetween`, `IsUniformlyLinearReachable`, `IsLinearReachable`), develops jet spaces (`FlatJet`, `FlatStateJet`), `IsLinearFlatOutput`, `IsLinearFlat`, trajectory equivalence `IsLinearFlatOutput.trajectoryEquiv`, unique linear jet sum expansions, `not_isLinearFlat_of_mul_succ_eq_zero`, and the $2$-periodic flat LTV witness with $A(k)B(k)=0$. |
| [`NonlinearFlatness.lean`](Papers/arxiv_2210_09247/NonlinearFlatness.lean) | Section 2 (`def:Flatness`–`eq:parameterization_identity`) & Section 3 | Trajectory-linearized matrices (`linStateMat`, `linInputMat`, `extStateMat`, `extInputMat`), backward state/input propagation, `IsEquilibrium`, `IsLocallyFlatOutputAlong`, `IsLocallyFlatAlong`, `IsLocallyFlatAroundEquilibrium`, local trajectory correspondence (`trajectory_param_eventually`, `param_trajectory_eventually`), local uniqueness of $(F_x, F_u)$, Jacobian rank $n+m$ and $n$ theorems, and local reachability within $\max_j r^j$ steps (`IsLocallyFlatOutputAlong.isLocallyReachableWithHorizon`). |
| [`BackwardShifts.lean`](Papers/arxiv_2210_09247/BackwardShifts.lean) | Section 2 (`eq:flat_output_traj_xu`–`eq:backward_shift_operator`) | Two-sided $(x, u)$ trajectory windows (`StateInputWindow`), smooth local equivalence with $(\zeta, x, u)$ shift coordinates, $(x, u)$-window flat-output lift `flatOutputOfXU`, iterated backward shifts `iterBackwardShiftCoord` and `iterBackwardShiftOp`, and local cancellation `iterBackwardShiftCoord_iterForwardShiftCoord_eventuallyEq`. |
| [`TwoSidedFlatness.lean`](Papers/arxiv_2210_09247/TwoSidedFlatness.lean) | Section 2 (`eq:flat_param_traj`, `fig:One-to-one`, lines 322–328) | Two-sided flat-output jet spaces (`FlatTwoSidedJet`, `FlatTwoSidedStateJet`), `IsTwoSidedFlatOutputAlong`, componentwise backward flat-output shift `shiftFlatOutputBackward`, and reduction to forward-shift flatness (`IsTwoSidedFlatOutputAlong.toForward`). |
| [`TwoSidedReductions.lean`](Papers/arxiv_2210_09247/TwoSidedReductions.lean) | Section 2 (`eq:flat_output_traj_xu`, `eq:parameterization_identity`, lines 328–338) | General two-sided flatness (`IsGeneralTwoSidedFlatOutputAlong`), proof that the difference-equation identity forces local independence of $F_x$ from the highest forward shifts $y_{[R_2]}$ (`fx_indep_top_shift_eventuallyEq`), reduction to `IsTwoSidedFlatOutputAlong` and `IsLocallyFlatOutputAlong`, and $(x, u)$-window two-sided flat-output lift `IsTwoSidedFlatOutputAlong.ofXU`. |
| [`LinearizationTheorem.lean`](Papers/arxiv_2210_09247/LinearizationTheorem.lean) | Section 3 (`eq:param_lin_initial`–`eq:identity_param_nonlinear`, lines 410–627) | Linearized flat output `linFlatOutput` and parameterizations `linParamState`, `linParamInput`, chain-rule and trajectory shift-commutation identities, $y$-shift operator `shiftFlatStateOp` and linearized difference-equation identities (`linParam_diff_eq`, `partialFlatState_succ_eq_zero`, `partialFlatState_succ_eq_succ`, `linParam_diff_eq_sum`), main theorem `IsLocallyFlatOutputAlong.isLinearFlatOutput` / `.isLinearFlat` / `.isUniformlyLinearReachable`, two-sided corollaries, and necessary flatness condition `not_isLocallyFlatAlong_of_mul_succ_eq_zero`. |
| [`FlatExample.lean`](Papers/arxiv_2210_09247/FlatExample.lean) | Section 4.1 (`eq:Product_Example`–`eq:Product_Example_Flat_Output_Linearized`) | Three-state, two-input bilinear system `productSys`, exact $T = 1$ zero-order-hold continuous-time flow `productContFlow`, global regular extension `productExt` and inverse `productExtInv`, flat output `productFlatOutput` and rational parameterization (`productParamState`, `productParamInput`), equilibrium singularity and non-flatness (`productSys_not_isLocallyFlatAroundEquilibrium`), local flatness and $3$-step reachability along the polynomial reference trajectory (`productSys_isLocallyFlatOutputAlong`), two-sided and $(x, u)$-window flatness certificates with $r_1 = (1, 0), r_2 = (2, 2)$ (`productSys_isTwoSidedFlatOutputAlong_ofXU`, `productSys_isGeneralTwoSidedFlatOutputAlong`), and agreement of Fréchet-linearized maps with the explicit LTV maps (`linFlatOutput_productRef_eq`, `linParamState_productRef_eq`, `linParamInput_productRef_eq`, `productLinSys_isLinearFlatOutput`). |
| [`NonFlatExample.lean`](Papers/arxiv_2210_09247/NonFlatExample.lean) | Section 4.2 (`eq:Non_Flat_Sys`, lines 728–751) & Formalization Note Witnesses | Three-state, two-input nonlinear system `nonFlatSys`, exact submersivity characterization $\cos(x_0 - x_2) \neq 0$, explicit linearization matrices and universal two-time annihilation $A(k_1) B(k_2) = 0$, linear and nonlinear non-reachability and non-flatness along all trajectories and equilibria (`nonFlatSys_not_isLinearReachable`, `nonFlatSys_not_isLocallyFlatAlong`, `nonFlatSys_not_isLocallyReachable`), and smooth submersive nonlinear counterexamples for both compiled-source statement discrepancies. |
