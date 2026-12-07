# Optimal Control of Nutrition and Propulsion Force in a Long Distance Running Race

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cameron Cook, Suzanne Lenhart, William Hager, and Guoxun Chen,
*Optimally Controlling Nutrition and Propulsion Force in a Long Distance Running Race*
(`arXiv:2208.10927`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record statement or proof-step discrepancies found while formalizing Cameron Cook,
Suzanne Lenhart, William Hager, and Guoxun Chen, *Optimally Controlling Nutrition and Propulsion
Force in a Long Distance Running Race* (`arXiv:2208.10927`), together with compiling Lean 4
counterexamples and amended results.

### 1. Section 4.2 Displayed Fat-Equation Integral Inequality (`SIAPRunningCookResubmit7_7.tex:764`)

- **Source location**: Section 4.2 (*Existence of the optimal control*), proof of the existence
  theorem, `SIAPRunningCookResubmit7_7.tex`, line 764 (`arXiv:2208.10927`).
- **Note**: In verifying that the limit `(f^*, V^*, E_F^*)` of a maximizing subsequence
  satisfies the fat-energy integral equation, the compiled proof displays the bound

  $$\left|\int_0^t \frac{f^n V^n}{1000}(1 - \mathrm{glyc}(V^n))\,ds - \int_0^t \frac{f^* V^*}{1000}(1 - \mathrm{glyc}(V^*))\,ds\right| \le \|f^n\|_2 \|V^n - V^*\|_2 + \left|\int_0^t V^*(f^n - f^*)\,ds\right|.$$

  This inequality omits three factors present on the left-hand side:
  1. the unit-conversion scaling factor $a = \frac{1}{1000}$,
  2. the $(1 - \mathrm{glyc}(\cdot))$ factor inside the $L^2$ difference norm (writing
     $\|V^n - V^*\|_2$ instead of $\|W(V^n) - W(V^*)\|_2$ for $W(v) = v(1 - \mathrm{glyc}(v))$), and
  3. the $(1 - \mathrm{glyc}(V^*))$ weight inside the weak-$L^2$ convergence integral.

  Omitting $(1 - \mathrm{glyc}(\cdot))$ from the $L^2$ difference term makes the displayed inequality
  fail even for smooth strictly increasing $\mathrm{glyc} \in [0.1, 1)$ and admissible controls on
  the paper's exact standing parameters: a small change in force $f_1 - f_2$ on a steep transition
  region of $\mathrm{glyc}$ keeps both $\|V_1 - V_2\|_2$ and $\left|\int_0^t V_2(f_1 - f_2)\,dr\right|$
  small while changing $\mathrm{glyc}(V_1)$ relative to $\mathrm{glyc}(V_2)$ substantially, making
  the difference of the fat-expenditure integrals exceed the displayed right-hand side.
- **Compiling Lean counterexample**: `Papers.arxiv_2208_10927.sec42_displayed_ineq_counterexample`
  in [`Papers/arxiv_2208_10927/Estimate.lean`](Papers/arxiv_2208_10927/Estimate.lean) constructs an explicit counterexample
  on the exact Table 2 marathon standing parameters (`τ = 1/60`, `a = 1/1000`, `c₃ = 1/55`,
  `c₄ = 1/6`, `d = 5/1000`, `E_G(0) = 144`, `E_F(0) = 3439`, `f_max = 36000`, `T = 120`, zero
  nutrition `s = 0`, and rest initial data `V(0) = 0`, `N(0) = 0`) with a smooth `C^∞` strictly
  increasing `glyc : ℝ → [1/10, 1)` and admissible piecewise-constant controls
  `f₁, f₂ ∈ admissibleRunnerForces` at `t = 2` (matching on `[0, 1]` and differing by `1 / 10` on
  `(1, 2]`), satisfying

  $$\|f_1\|_{L^2[0,T]}\|V_1 - V_2\|_{L^2[0,T]} + \left|\int_0^2 V_2(f_1 - f_2)\,dr\right| < \left|\int_0^2 \frac{f_1 V_1}{1000}(1 - \mathrm{glyc}(V_1))\,dr - \int_0^2 \frac{f_2 V_2}{1000}(1 - \mathrm{glyc}(V_2))\,dr\right|.$$

- **Amended estimate and theorem**: `Papers.arxiv_2208_10927.runnerFatIntegral_sub_le_repaired`
  in [`Papers/arxiv_2208_10927/Estimate.lean`](Papers/arxiv_2208_10927/Estimate.lean) proves the sharp bound retaining
  `|a|`, `W(V₁) - W(V₂)` in the `L²` norm for `W(v) := v * (1 - glyc v)`, and `W(V₂)` inside the
  weak integral:

  $$\left|\int_0^t a f_1 W(V_1)\,dr - \int_0^t a f_2 W(V_2)\,dr\right| \le |a| \left( \|f_1\|_{L^2[0,t]} \|W(V_1) - W(V_2)\|_{L^2[0,t]} + \left|\int_0^t W(V_2)(f_1 - f_2)\,dr\right| \right).$$

  The main Section 4.2 existence theorem itself holds unconditionally and is proved as
  `Papers.arxiv_2208_10927.exists_optimal_runner_force` in
  [`Papers/arxiv_2208_10927/OptimalControl.lean`](Papers/arxiv_2208_10927/OptimalControl.lean) under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimally Controlling Nutrition and Propulsion Force in a Long Distance Running Race*
- **Author(s)**: Cameron Cook, Suzanne Lenhart, William Hager, Guoxun Chen
- **Copyright**: Copyright © 2022 Cameron Cook, Suzanne Lenhart, William Hager, Guoxun Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10927 (`arXiv:2208.10927v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Modeling Notes

This formalization covers all compiled mathematical models, well-posedness results, optimal
control existence theorems, Pontryagin necessary conditions, singular-arc analysis, and Forward
Euler bounded-variation discretization results in
`SIAPRunningCookResubmit7_7.tex`
up to `\end{document}`:

- **Fuel-allocation function (`glyc`)**: The compiled LaTeX source characterizes the glycolytic
  fuel-allocation function `glyc(V)` qualitatively via Figures 2–3 and states in Section 5 that numerical experiments use a MATLAB cubic spline;
  the raw spline knot table and external graphic files are not included in the staged LaTeX
  source. Accordingly, all general theorems in `Model`, `Bounds`, `OptimalControl`, `Pontryagin`,
  and `Discretization` are proved for arbitrary `glyc : ℝ → ℝ` satisfying the stated continuity or
  differentiability hypotheses, while `FuelAndBenchmarks` supplies an explicit `C^∞` Hill-type
  analytical family `glycVLa` (`glycGood`, `glycAverage`, `glycBad`) capturing `glyc ∈ [0.1, 1)`,
  monotonicity in velocity, `good ≤ average ≤ bad` glycogen-sparing order, and the strict
  second-derivative convexity property needed for the Generalized Legendre–Clebsch (GLC)
  condition.
- **Section 4.2 integral estimate**: The displayed Cauchy–Schwarz estimate at line 764 of
  `SIAPRunningCookResubmit7_7.tex` omits the conversion factor `a = 1 / 1000`, the `1 - glyc`
  differences in the `L²` term, and the `1 - glyc(V₂)` factor in the weak term; a repaired sharp
  estimate (`runnerFatIntegral_sub_le_repaired`) and a compiling counterexample on the Kipchoge
  standing parameters (`sec42_displayed_ineq_counterexample`) are provided in `Estimate.lean` and
  documented in `## Formalization Notes`. The main Section 4.2 existence theorem
  (`exists_optimal_runner_force`) is proved unconditionally under standard Lean axioms.
- **Section 4.3 terminal transversality (`λ₃(T)`)**: Lines 803 and 909 of the compiled source
  differ slightly on whether `λ₃(T) = 0` is listed among the transversality conditions (`E_G(T) = 0`
  constrains the terminal glycogen state). `IsRunnerAdjointSystem` encodes the line 909 system
  (`λ₁(T) = λ₂(T) = λ₄(T) = 0`), while `eta_zero_lam3_terminal_zero_explicit`,
  `not_eta_zero_and_lam3_terminal_zero_of_large_horizon`, and
  `not_pos_glycogen_Ico_and_lam3_terminal_zero_of_large_horizon` formalize the large-horizon
  contradiction when `η ≡ 0` (or `E_G > 0` on `[0, T)`) and `λ₃(T) = 0`.
- **Numerical optimization tables (Section 6)**: The empirical MATLAB `fmincon` outputs reported in
  Tables `\label{table:popp}`–`\label{table:paramdifflevelsR}` are numerical solver runs rather than
  analytic theorems; `FuelAndBenchmarks`, `Estimate`, and `Discretization` formalize the Table 2 constants, prove well-posedness and non-vacuity of the continuous and
  discrete problems on those parameters, and verify concrete CFL-stable and steady-pace discrete
  trajectories (`kipchoge_discrete_cfl_admissible`, `kipchoge_discrete_steady_pace_distance`).

## Module Structure and Source Correspondence

| Module | Paper Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2208_10927.Model` | Sec. 2.1, Sec. 3 (`\label{myV}`–`\label{myN}`) | `IsKellerSolution`, `isKellerSolution_rollout`, `keller_const_force_witness`, `nutritionUptake`, `runnerVelocity`, `runnerNutrition`, `runnerGlycogenEnergy`, `runnerFatEnergy`, `runnerTotalEnergy`, `IsRunnerODESolution`, `isRunnerODESolution_rollout`, `eqOn_runnerRollout_of_isRunnerODESolution`, `*_congr_ae` |
| `Papers.arxiv_2208_10927.Bounds` | Sec. 3–4 energy balance & bounds | `runnerVelocity_const`, `runnerVelocity_nonneg`, `runnerNutrition_nonneg`, `runnerVelocity_pos_of_integral_pos`, `*_mono_ae`, `*_le_of_ae_le`, `runnerTotalEnergy_eq`, `integral_nutritionUptake_le_add_integral_source`, `runnerFatEnergy_pos_of_glycogen_nonneg`, `runnerGlycogenEnergy_nonneg_of_zero_force`, `runnerFatEnergy_nonneg_of_zero_force` |
| `Papers.arxiv_2208_10927.FuelAndBenchmarks` | Sec. 3, Sec. 4.3 (GLC), Sec. 6.1 | `glycVLa`, `glycGood`, `glycAverage`, `glycBad`, `contDiff_glycVLa`, `glycVLa_mem_Ico`, `monotoneOn_glycVLa_Ici`, `glycGood_le_glycAverage`, `glycAverage_le_glycBad`, `one_div_five_le_deriv_deriv_sq_mul_glycVLa`, `kipchoge*`, `kipchoge_isRunnerODESolution_and_fatEnergy_pos`, `kipchoge_const_force_admissible` |
| `Papers.arxiv_2208_10927.OptimalControl` | Sec. 4.1, Sec. 4.2 Theorem, Sec. 6.2 | `runnerDistance`, `IsAdmissibleRunnerForce`, `admissibleRunnerForces`, `zero_mem_admissibleRunnerForces`, `bddAbove_runnerDistance_admissible`, `exists_optimal_runner_force`, `exists_optimal_runner_strategy_and_force`, `admissibleRunnerForces_mono_source`, `optimal_runnerDistance_mono_source`, `runnerGlycogenEnergy_anti_glyc`, `admissibleRunnerForces_anti_glyc`, `optimal_runnerDistance_anti_glyc` |
| `Papers.arxiv_2208_10927.Estimate` | Sec. 4.2 (line 764), Sec. 6.1 | `runnerFatIntegral_sub_le_repaired`, `sec42_displayed_ineq_counterexample`, `kipchoge_exists_optimal_runner_force` |
| `Papers.arxiv_2208_10927.Pontryagin` | Sec. 4.3 (`\label{Lagr}`, `\label{lam1}`–`\label{lam4}`, GLC, line 964) | `runnerStateVec`, `runnerDynamicsVec`, `runnerLagrangian`, `runnerLagrangian_eq_pontryaginHamiltonian`, `runnerSwitchingFn`, `isMaxOn_runnerLagrangian_Icc_iff`, `IsRunnerAdjointSystem`, `lam2_eq_zero_on`, `boundarySingularForce`, `hasDerivAt_runnerSwitchingFn`, `ae_hasDerivAt_runnerSwitchingFn_of_adjoint`, `boundaryPenaltyMultiplier`, `hasDerivAt_runnerSwitchingFnDeriv`, `interiorSingularControlCoeff`, `glc_nonneg_of_deriv_deriv_sq_mul_nonneg`, `glc_pos_glycVLa`, `eta_zero_lam3_terminal_zero_explicit`, `exists_initial_max_force_subarc`, `not_admissible_fmax_of_large_horizon`, `kipchoge_not_admissible_fmax`, `not_eta_zero_and_lam3_terminal_zero_of_large_horizon`, `not_pos_glycogen_Ico_and_lam3_terminal_zero_of_large_horizon`, `kipchoge_short_horizon_adjoint_witness` |
| `Papers.arxiv_2208_10927.Discretization` | Sec. 5 (`\label{discJ}`, `\label{discV}`–`\label{discN}`, BV penalty), Sec. 6 | `runnerEulerUpdate`, `runnerEulerRollout`, `runnerDiscreteDistance`, `runnerEulerRollout_cfl_bounds`, `runnerEulerRollout_totalEnergy_succ`, `runnerEulerRollout_piecewiseAdmissible_zoh`, `discreteControlTV`, `IsBVSlackDecomp`, `bvPosSlack`, `bvNegSlack`, `sum_slacks_eq_discreteControlTV_iff`, `runnerPenalizedDiscreteCost`, `kipchoge_discrete_cfl_admissible`, `kipchoge_discrete_steady_pace_distance` |
| `Papers.arxiv_2208_10927` | Umbrella re-export | Re-exports all submodules under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```
