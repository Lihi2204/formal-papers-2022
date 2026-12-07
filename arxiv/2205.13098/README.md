# Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex Optimization (`arXiv:2205.13098v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `arxiv.tex` (`arXiv:2205.13098v1`; note that `main.tex` in the same source folder is an uncompiled earlier draft). All formalized definitions and theorems are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

- **Covered theory**: All mathematical definitions, propositions, lemmas, theorems, algorithms, and appendix threshold characterizations from the compiled paper are formalized, including:
  - Variational WGD identity (`\ref{prop:wgd_var}`), plus an explicit 1D Gaussian joint-satisfiability witness.
  - Exact two-layer squared-ReLU gradient everywhere (`\ref{eq:twolayerNN}`), Laplacian away from activation hyperplanes (`\ref{equ:laplace}`), rescaled cubic-regularized primal equivalence (`\ref{prop:reform}`), and Lagrangian dual weak duality (`\ref{prop:dual}`).
  - Trust-region SDP weak/strong duality (`\ref{lem:SDP_d}`), relaxed dual lower bounds (`\ref{prop:dual_relax}`), relaxed bi-dual weak/strong duality (`\ref{prop:bidual}`), explicit primal-to-bidual rank-1 matrix lifting (`\ref{thm:map}`), primal–dual KKT recovery `Z = -\Lambda - Y`, regularization threshold characterizations (`\ref{app:reg}`), and CNWD step invariants (`\ref{alg:cnwd}`).
- **Source statement repairs**: Four compiled-source discrepancies (`\ref{prop:dual_relax}`, unconditional Slater feasibility in `\ref{prop:bidual}`, `\ref{thm:map}` and `(607-611)`, and the `\tilde{A}_j(Y)` sign in `\ref{app:reg}`) are documented with compiling counterexamples in `## Formalization Notes` and proved in their exact amended forms (including both sharp conventions for `\ref{prop:dual_relax}` and `\ref{thm:map}`).
- **Out of formalizable scope**: Empirical and PDE/COVID-19 numerical experiments (Section 4 and Appendix B) and heuristic discussion remarks (such as Cover's arrangement-count upper bound remark) contain no new mathematical theorems to formalize.

## Formalization Notes

All references below are to the compiled paper source `arxiv.tex` (`arXiv:2205.13098v1`, *Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex Optimization*, Yifei Wang, Peng Chen, Mert Pilanci, Wuchen Li). (`main.tex` in the same source folder is an uncompiled earlier draft and is not cited here.) Each entry documents a statement discrepancy under the paper's standing assumptions, references a compiling counterexample in `Papers/arxiv_2205_13098/PrimalToBidualMap.lean`, and identifies the corresponding amended theorems verified under standard Lean axioms.

---

### 1. Relaxed Dual SDP Lower Bound (`Proposition \ref{prop:dual_relax}`, `arxiv.tex:504, 508-534`)

- **Compiled statement**: At `arxiv.tex:504`, the paper sets the squared-ReLU second derivative at `0` to the left limit `\psi''(0) = 0` (`squaredReluSecondDerivLeft`). At `arxiv.tex:508-510`, it defines the hyperplane arrangement set `\mathcal{S} = \{\mathrm{diag}(\mathbb{I}(Xw \ge 0)) \mid w \in \mathbb{R}^d,\, w \ne 0\}` (`arrangementFinset X`). Proposition `\ref{prop:dual_relax}` (`arxiv.tex:518-534`) then asserts that the optimal value of `(cvx_nn:d_relax)` is a lower bound on the dual problem `(cvx_nn:d)` and hence on `(cvx_nn:p)`.
- **Note**: For sample points `x_n` lying on the boundary hyperplane `w^T x_n = 0`, `squaredReluSecondDerivLeft` contributes `0` in `(cvx_nn:d)`, whereas `D_{nn} = \mathbb{I}(w^T x_n \ge 0) = 1` contributes `2` to `2\,\mathrm{tr}(D)` in `B_j` (`homogBiasQuadMat D`) inside `(cvx_nn:d_relax)`. When every non-zero `w` activates some hyperplane weakly (`w^T x_n \ge 0`), the relaxed dual LMI shifts the allowable dual range and can become strictly looser than `(cvx_nn:d)` rather than a tightening.
- **Counterexample (`erratum_prop_dual_relax_counterexample`)**: Take `N = 3`, `d = 2`,
  `X = [[1, 0], [-1, 0], [0, 1]]`, `Y = [[-1, 0], [1, 0], [0, -4]]`, and `\tilde\beta = 4`.
  1. For `w = (0, 1)`, `Xw = (0, 0, 1)^T`, so `\psi''(0) = 0` gives `dualConstraintTerm squaredReluSecondDerivLeft X \Lambda w = 2 - 2\Lambda_{2,1}`. Feasibility in `(cvx_nn:d)` requires `|2 - 2\Lambda_{2,1}| \le 4`, i.e., `\Lambda_{2,1} \le 3`, forcing `dualObj Y \Lambda \le -1/2` for all dual-feasible `\Lambda`.
  2. By contrast, every `D \in arrangementFinset X` satisfies `D_{00} = 1` or `D_{11} = 1`, which makes `\Lambda_0 = -Y` feasible for `(cvx_nn:d_relax)` with `dualObj Y \Lambda_0 = 0 > -1/2`.
- **Repairs**:
  - **Repair A (`prop_dual_relax_right`, `prop_dual_relax_lower_bound_right` in `RelaxedDualAndBidual.lean`)**: Keep `\mathcal{S}` (`arrangementFinset X`) and use the right second derivative `\psi''(0) = 2` (`squaredReluSecondDerivRight`) with `0 < d`, so `2\,\mathbb{I}(w^T x_n \ge 0) = \psi''(w^T x_n)` everywhere.
  - **Repair B (`prop_dual_relax_strict`, `prop_dual_relax_lower_bound_strict` in `RelaxedDualAndBidual.lean`)**: Keep `\psi''(0) = 0` (`squaredReluSecondDerivLeft`) and replace `\mathcal{S}` by the strict arrangement set `\mathcal{S}_> = \{\mathrm{diag}(\mathbb{I}(Xw > 0)) \mid w \in \mathbb{R}^d\}` (`strictArrangementFinset X`), matching `2\,\mathbb{I}(w^T x_n > 0) = \psi''(w^T x_n)`.

---

### 2. Unconditional Slater Condition for `(cvx_nn:d_relax)` (`Proposition \ref{prop:bidual}`, `arxiv.tex:538-549, 1125-1126`)

- **Compiled statement**: Immediately after `\ref{prop:bidual}`, `arxiv.tex:549` asserts unconditionally: *"As (cvx_nn:d_relax) is a convex problem and the Slater's condition is satisfied, the optimal values of (cvx_nn:d_relax) and (cvx_nn:bidual) are same."*
- **Note**: For sufficiently small `\tilde\beta` (`\tilde\beta < \tilde\beta_1`, and in general `\tilde\beta \le \tilde\beta_1`), the relaxed dual SDP `(cvx_nn:d_relax)` is infeasible (hence fails Slater's condition), while the relaxed bi-dual `(cvx_nn:bidual)` always remains feasible at `(0, 0, 0)` (`zero_isRelaxedBidualFeasible`). In addition, the Lagrangian display in the proof (`arxiv.tex:1125-1126`) prints `\frac{\tilde\beta}{2}` in place of `\tilde\beta`, whereas the stated bi-dual `(cvx_nn:bidual)` (`arxiv.tex:543`) has the consistent `\tilde\beta` coefficient.
- **Counterexample (`erratum_prop_bidual_slater_counterexample`)**: Take `N = d = 2`, `X = I_2`, and `\tilde\beta = 1`. At `D = \mathrm{diag}(1, 0) \in arrangementFinset X` and `w = (0, -1)^T`, the quadratic form of the second LMI in `(cvx_nn:d_relax)` evaluates to `-2 r^{(j,+)}_1 - 1 \le -1 < 0` for every `\Lambda` and `r^{(j,+)} \ge 0`. Hence `(cvx_nn:d_relax)` is infeasible and `HasRelaxedDualSlater` fails at `\tilde\beta = 1`.
- **Repairs (`RelaxedDualAndBidual.lean`)**:
  - Weak duality holds unconditionally (`prop_bidual_weak_duality`).
  - Strong duality and bi-dual attainment hold explicitly under `HasRelaxedDualSlater S X \tilde\beta` (`prop_bidual_strong_duality`, `prop_bidual_optimal_kkt`).
  - Slater strict feasibility holds explicitly whenever `\tilde\beta > 2N + 2` on 0/1-diagonal arrangement sets (`hasRelaxedDualSlater_arrangementFinset_of_large_beta`, `hasRelaxedDualSlater_strictArrangementFinset_of_large_beta`) and more sharply whenever `\tilde\beta > regLowerThreshold S X` (`hasRelaxedDualSlater_of_gt_regLowerThreshold`, `bidual_strong_duality_of_gt_regLowerThreshold`).

---

### 3. Primal-to-Bidual Lifting and Objective Bound (`Theorem \ref{thm:map}` and `(607-611)`, `arxiv.tex:602-611, 1140-1199`)

- **Compiled statement**: Under the paper's standing choices `\psi''(0) = 0` (`arxiv.tex:504`) and `\mathcal{S}` (`arxiv.tex:509`), `\ref{thm:map}` states that every feasible `(Z, W, \alpha)` of `(cvx_nn:p)` maps to a feasible `(Z, \{S^{(j,+)}, S^{(j,-)}\}_{j=1}^p)` of `(cvx_nn:bidual)` with the exact same objective value, yielding the global optimality inequality `(607-611)`. (In the proof at `arxiv.tex:1192`, the boundary-zero mismatch is masked by writing `\mathbb{I}(x_n^T w_i \ge 0)` in place of `\frac{1}{2}\psi''(w_i^T x_n)`.)
- **Note**: For any neuron with `w_i^T x_n = 0` and `\alpha_i \ne 0`, `primalSlackObj squaredReluSecondDerivLeft` omits `2\alpha_i \Vert w_i\Vert^2`, whereas the bi-dual trace `\mathrm{tr}(\tilde B_j (S^{(j,+)} - S^{(j,-)}))` over `D_j \in arrangementFinset X` includes it. In fact, the infimum of `(cvx_nn:p)` under `squaredReluSecondDerivLeft` can be strictly smaller than the infimum of `(cvx_nn:bidual)` over `arrangementFinset X`, so neither `\ref{thm:map}` nor `(607-611)` holds under those combined conventions.
- **Counterexample (`erratum_thm_map_counterexample`)**: Take `N = 3`, `d = 2`, `m = 1`,
  `X = [[1, 0], [-1, 0], [0, 1]]`, `Y = [[0, 0], [0, 0], [0, -100]]`, `\tilde\beta = 10`,
  `W_0 = (0, 1)`, `\alpha_0 = 47`, and `Z = [[0, 0], [0, 0], [0, 94]]`.
  1. `(Z, W, \alpha)` is feasible for `(cvx_nn:p)` with `primalSlackObj squaredReluSecondDerivLeft = -4418`.
  2. On the other hand, `\Lambda = [[0, 0], [0, 0], [0, 7]]` is feasible for `(cvx_nn:d_relax)` over `arrangementFinset X` at `\tilde\beta = 10` with `dualObj Y \Lambda = -8649 / 2 = -4324.5`. By weak duality (`prop_bidual_weak_duality`), every feasible `(Z', S^+, S^-)` of `(cvx_nn:bidual)` has objective `\ge -4324.5 > -4418`.
- **Repairs (`PrimalToBidualMap.lean`)**:
  - **Repair A (`thm_map_right`, `thm_map_optimal_bound_right`)**: Under `\psi''(0) = 2` (`squaredReluSecondDerivRight`), `arrangementFinset X`, and `0 < d`, using `neuronArrangement hd X (W i)` (assigning zero weights to an arbitrary arrangement element in `arrangementFinset X`, since zero weights contribute `0` to `S^{(j,\pm)}` and `Z` and vanish in the Laplacian).
  - **Repair B (`thm_map_strict`, `thm_map_optimal_bound_strict`)**: Under `\psi''(0) = 0` (`squaredReluSecondDerivLeft`) and `strictArrangementFinset X`, holding unconditionally for all `d`.

---

### 4. Sign in Upper Regularization Threshold SDP (`Appendix \ref{app:reg}`, `arxiv.tex:920-932`)

- **Compiled statement**: In Appendix `\ref{app:reg}`, the SDP defining `\tilde\beta_2` (`arxiv.tex:920-928`) imposes `\tilde A_j(Y) + \tilde B_j + \dots \succeq 0` and `-\tilde A_j(Y) - \tilde B_j + \dots \succeq 0`, claiming (`arxiv.tex:931`) that for `\tilde\beta \ge \tilde\beta_2`, the optimal value of `(cvx_nn:d_relax)` is `0` (achieved at `\Lambda = Y`, printed `\mathfrak{Y}`).
- **Note**: The relaxed dual objective is `-\frac{1}{2}\Vert\Lambda + Y\Vert_F^2`, which vanishes if and only if `\Lambda = -Y` (`dualObj_eq_zero_iff_eq_neg`), not `\Lambda = Y`. Because `\tilde A_j(\Lambda)` is linear in `\Lambda`, checking feasibility at `\Lambda = Y` does not test feasibility of `\Lambda = -Y` unless `Y = 0`.
- **Counterexample (`erratum_app_reg_upper_threshold_counterexample`)**: Take `N = d = 1`, `X = [[1]]`, `Y = [[10]]`, and `\tilde\beta = 18`. Then `\Lambda = Y = [[10]]` is feasible in `IsRegFixedFeasible (arrangementFinset X) X Y 18` (since `|2 - 2\cdot 10| = 18`), so `\tilde\beta_2 \le 18`, yet every relaxed-dual feasible `\Lambda` satisfies `2 - 2\Lambda_{00} \le 18` (i.e., `\Lambda_{00} \ge -8`), forcing `dualObj Y \Lambda \le -2` (attained at `\Lambda = [[-8]]`) rather than `0`.
- **Repairs (`Defs.lean`, `RelaxedDualAndBidual.lean`)**: Defining `regUpperThreshold S X Y` via `IsRegFixedFeasible S X (-Y) \tilde\beta` yields the exact zero-optimum characterization: `dualOptVal_zero_of_isRegFixedFeasible`, `exists_dualObj_eq_zero_iff_isRegFixedFeasible`, `dualOpt_fixed_of_gt_regUpperThreshold`, `regLowerThreshold_le_regUpperThreshold`, and fixed-particle behavior `cnwdStep_some_neg_rhs` at `\Lambda = -Y`.

## Source & Attribution

- **Title**: *Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex Optimization*
- **Author(s)**: Yifei Wang, Peng Chen, Mert Pilanci, Wuchen Li
- **Copyright**: Copyright © 2022 Yifei Wang, Peng Chen, Mert Pilanci, Wuchen Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13098 (`arXiv:2205.13098v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2205_13098.lean`](Papers/arxiv_2205_13098/) — root export module importing all four submodules.
- [`Defs.lean`](Papers/arxiv_2205_13098/Defs.lean) — squared-ReLU activation/derivatives, two-layer network operators, primal/dual/relaxed-dual/bidual objectives and feasibility predicates, arrangement sets, SDP blocks, regularization thresholds, CNWD step transition, and non-vacuity witness (`exists_nondegenerate_feasible_witness`).
- [`VariationalAndPrimalDual.lean`](Papers/arxiv_2205_13098/VariationalAndPrimalDual.lean) — variational WGD (`prop_wgd_var`, `prop_wgd_var_inf_eq`, `prop_wgd_var_gaussian_witness`), squared-ReLU calculus (`hasGradientAt_twoLayerNet`, `laplacian_twoLayerNet_left`/`_right`), rescaled primal equivalence (`prop_reform`), and dual weak duality (`prop_dual`, `prop_dual_eq_iff`, `primalDualLagrangian_inf_eq_dualObj`).
- [`RelaxedDualAndBidual.lean`](Papers/arxiv_2205_13098/RelaxedDualAndBidual.lean) — trust-region SDP duality (`trustRegion_weak_duality`, `lem_SDP_d_strong_duality`, `lem_SDP_d_lower_bound_iff`), repaired relaxed dual lower bounds (`prop_dual_relax_right`, `prop_dual_relax_strict`, `prop_dual_relax_lower_bound_right`, `prop_dual_relax_lower_bound_strict`), relaxed bi-dual duality and KKT recovery (`prop_bidual_weak_duality`, `prop_bidual_strong_duality`, `eq_neg_sub_of_dualObj_eq_relaxedBidualObj`, `prop_bidual_optimal_kkt`), threshold characterizations (`regLowerThreshold_*`, `hasRelaxedDualSlater_of_gt_regLowerThreshold`, `regUpperThreshold_*`, `dualOpt_fixed_of_gt_regUpperThreshold`), and CNWD step lemmas (`cnwdStep_*`).
- [`PrimalToBidualMap.lean`](Papers/arxiv_2205_13098/PrimalToBidualMap.lean) — explicit primal-to-bidual lifting (`thm_map_right`, `thm_map_strict`, `thm_map_optimal_bound_right`, `thm_map_optimal_bound_strict`) and compiling counterexamples for all four formalization notes.
- [Formalization Notes](#formalization-notes) — detailed record of verified source statement discrepancies, compiling counterexamples, and amended theorems.

## Correspondence with Source

| Source reference (`arxiv.tex`) | Formalized declaration(s) | Status |
|:--- |:--- |:--- |
| `\ref{prop:wgd_var}` (`L245-250`) | `prop_wgd_var`, `prop_wgd_var_obj_eq`, `prop_wgd_var_le_iff`, `prop_wgd_var_inf_eq` | Faithful |
| `\ref{eq:twolayerNN}`, `\ref{equ:laplace}` (`L415-429`) | `twoLayerNet`, `hasGradientAt_twoLayerNet`, `laplacian_twoLayerNet_left`/`_right` | Faithful |
| `\ref{prop:reform}` (`L460-470`) | `prop_reform`, `prop_reform_primal_to_rescaled`, `prop_reform_rescaled_to_primal` | Faithful |
| `\ref{prop:dual}` (`L484-493`) | `prop_dual`, `prop_dual_eq_iff`, `primalDualLagrangian_inf_eq_dualObj` | Faithful |
| `\ref{lem:SDP_d}` (`L1057-1070`) | `trustRegion_weak_duality`, `lem_SDP_d_strong_duality`, `lem_SDP_d_lower_bound_iff` | Faithful (and strong duality proved) |
| `\ref{prop:dual_relax}` (`L518-534`) | `prop_dual_relax_right`, `prop_dual_relax_strict`, `erratum_prop_dual_relax_counterexample` | Repaired (two sharp versions; see `## Formalization Notes`) |
| `\ref{prop:bidual}` (`L538-549`) | `prop_bidual_weak_duality`, `prop_bidual_strong_duality`, `erratum_prop_bidual_slater_counterexample` | Repaired (conditional on Slater / `\tilde\beta > \tilde\beta_1`) |
| `\ref{thm:map}`, `(607-611)`, `L626` (`L602-627`) | `thm_map_right`, `thm_map_strict`, `thm_map_optimal_bound_*`, `prop_bidual_optimal_kkt`, `erratum_thm_map_counterexample` | Repaired (two sharp versions; see `## Formalization Notes`) |
| `\ref{alg:cnwd}` (`L678-696`) | `cnwdStep`, `cnwdStep_some_eq`, `cnwdStep_none_fixed`, `cnwdStep_beta_*` | Faithful |
| `\ref{app:reg}` (`L898-932`) | `regLowerThreshold_*`, `regUpperThreshold_*`, `dualOpt_fixed_of_gt_regUpperThreshold`, `erratum_app_reg_upper_threshold_counterexample` | Repaired (`-Y` in upper threshold SDP) |
