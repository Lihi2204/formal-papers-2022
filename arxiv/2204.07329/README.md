# Formalization of `arXiv:2204.07329v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below apply to `arXiv:2204.07329v2` (`root2.tex`, Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and Positive Invariance"*).

### 1. Shift-Vector Dimension Typo in Lemma 2.3 (`arXiv:2204.07329v2`, `root2.tex:180–186`)

- **Location**: `Lemma 2.3` (`root2.tex:180–186`).
- **Source Text**:
  > Suppose $\mu = 0$ and $L(\xi) = \|A\xi + b\|^2 + c$ with some $A \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^n$ and $c \in \mathbb{R}$...
- **Note**: Because $A\xi \in \mathbb{R}^m$ for $A \in \mathbb{R}^{m \times n}$ and $\xi \in \mathbb{R}^n$, the shift vector $b$ added to $A\xi$ must belong to $\mathbb{R}^m$ rather than $\mathbb{R}^n$.
- **Resolution in Formalization**: `worstCaseCVaR_zero_mean_quadratic_bounds` (`Papers/arxiv_2204_07329/QuadraticCVaR.lean`) uses the dimensionally well-typed `b : EuclideanSpace ℝ (Fin m)`.

### 2. Equation Cross-Reference Typo in Lemma 4.2 (`arXiv:2204.07329v2`, `root2.tex:499–502`)

- **Location**: `Lemma 4.2` (`root2.tex:499–502`).
- **Source Text**:
  > If $\|A\| < 1$ and $(A, E)$ is reachable, then the linear system (1) is practically worst-case CVaR input-to-state stable.
- **Note**: Equation (1) is the uncontrolled system $x_{t+1} = A x_t + E w_t$, which has no input $v_t$. Both `Definition 4.1` (`root2.tex:490`) and the proof of `Lemma 4.2` (`root2.tex:504–511`, expanding $x_t = F_t x_0 + G_t \bar{v}_t + H_t \bar{w}_t$) establish practical worst-case CVaR input-to-state stability for the controlled system (25) ($x_{t+1} = A x_t + D v_t + E w_t$).
- **Resolution in Formalization**: `lem_io_stability` (`Papers/arxiv_2204_07329/BoundedInput.lean`) states and proves `IsPracticalCVaRISS A D E Sigmaw ε` for the controlled system `linStateWithInput A D E` (`eq. (25)`).

### 3. Relative vs. Static Triggering Threshold in Corollary 5.4 (`arXiv:2204.07329v2`, `root2.tex:767–778`)

- **Location**: `Corollary 5.4` (`root2.tex:767–778`, `eq. (64)`).
- **Source Text**:
  > Suppose $r > 0$ is chosen to satisfy the condition (61). The use of the static event-triggered function
  > $$\phi(x_t, \hat{x}_t) = \|K(\hat{x}_t - x_t)\| = \|K e_t\| > \sigma_4 \|x_t\|$$
  > with $\sigma_4 \leq \frac{1}{\|B\|}\left((1 - \|A + BK\|)r - \sqrt{\frac{1}{\varepsilon}\mathrm{Tr}(\Sigma_w E^\top E)}\right)$ in (54) guarantees positive invariance with (49).
- **Note**:
  1. The text explicitly describes $\phi$ as a *"static event-triggered function"*, matching `Corollary 5.3` ($\|e_t\| > \sigma_3$), yet `eq. (64)` prints $\|x_t\|$ on the right-hand side ($\sigma_4 \|x_t\|$).
  2. Its proof (`root2.tex:780`: *"Follows from Theorem 4.6"*) invokes `Theorem 4.6`, which requires a uniform bound $\|d_t\| \leq d$ on the additive perturbation $d_t = B K e_t$. Under the relative trigger $\|K e_t\| \leq \sigma_4 \|x_t\|$, $\|K e_t\|$ grows proportionally to $\|x_t\|$ when the state experiences a large disturbance excursion, so no uniform bound $d$ exists.
  3. Indeed, the literal relative trigger is false under the stated hypotheses: for the scalar system $A = [5]$, $B = [10]$, $K = [-1/2]$ ($A + BK = 0$), $E = [10]$, $\Sigma_w = [1]$, $\varepsilon = 1/50$, $r = 100$, $\sigma_4 = 1$, $x_0 = 0$, every hypothesis of `Corollary 5.4` holds, yet at $t = 1$ we have $x_1 = 10 w_0$, $\hat{x}_1 = 0$, and $\|K(\hat{x}_1 - x_1)\| = 5|w_0| \leq 10|w_0| = \sigma_4 \|x_1\|$, so the relative trigger never fires at $t = 1$. Under the zero-mean unit-variance i.i.d. disturbance $\mathbb{P}(w_t = 1/2) = 4/5$, $\mathbb{P}(w_t = -2) = 1/5$, the event $(w_0, w_1) = (-2, -2)$ has probability $1/25 > 1/50 = \varepsilon$ and yields $x_2 = 50 w_0 + 10 w_1 = -120$, so $\|x_2\|^2 - r^2 = 4400$ and $\sup_{\mathbb{P} \in \mathcal{P}_2} \mathbb{P}\text{-CVaR}_\varepsilon[\|x_2\|^2 - r^2] \geq 88 > 0$.
- **Resolution in Formalization**:
  - `cor_et4` (`Papers/arxiv_2204_07329/EventTriggered.lean`) proves `Corollary 5.4` for the intended static event-triggered function $\phi(x_t, \hat{x}_t) = \|K(\hat{x}_t - x_t)\| > \sigma_4$.
  - `cor_et4_relative_trigger_counterexample` (`Papers/arxiv_2204_07329/Counterexample.lean`) formally verifies the scalar counterexample above against the literal relative trigger $\sigma_4 \|x_t\| < \|K(\hat{x}_t - x_t)\|$.

## Source & Attribution

- **Title**: *Risk-Aware Stability, Ultimate Boundedness, and Positive Invariance*
- **Author(s)**: Masako Kishida
- **Copyright**: Copyright © 2022 Masako Kishida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07329 (`arXiv:2204.07329v2`); DOI: https://doi.org/10.1109/TAC.2023.3301817; arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Formalized Source File**: `root2.tex` (`arXiv:2204.07329v2`)
- **Lean Namespace**: `Papers.arxiv_2204_07329`
- **Axioms**: Strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero custom axioms, zero megatheorem pillars.

## Module Structure

| Module | Role |
|---|---|
| `Papers/arxiv_2204_07329.lean` | Public barrel re-exporting all 10 formalization modules |
| `Papers/arxiv_2204_07329/Defs.lean` | CVaR, worst-case CVaR, moment ambiguity sets, linear stochastic dynamics, risk-aware stability/boundedness/invariance definitions, event-triggered dynamics |
| `Papers/arxiv_2204_07329/Preliminaries.lean` | Coherent risk measure properties (`Proposition 2.5`) and quadratic norm-splitting inequalities (`Lemma 2.6`) |
| `Papers/arxiv_2204_07329/QuadraticCVaR.lean` | Exact worst-case CVaR of quadratic losses over moment ambiguity sets (`Lemma 2.3`) |
| `Papers/arxiv_2204_07329/IidCVaR.lean` | Exact worst-case CVaR over i.i.d. trajectory moment ambiguity sets (`Lemma 2.4`) and marginal projections |
| `Papers/arxiv_2204_07329/Lyapunov.lean` | Trajectory unrolling (`eq. (3)–(4)`), reachability, trace-Kronecker identities (`eq. (9)`), discrete Lyapunov series (`eq. (9)–(10)`) |
| `Papers/arxiv_2204_07329/NoInput.lean` | Uncontrolled practical CVaR stability (`Lemma 3.2`), ultimate boundedness (`Theorem 3.5`), positive invariance (`Theorem 3.7`, `Remark 3.8`) |
| `Papers/arxiv_2204_07329/BoundedInput.lean` | Controlled trajectory unrolling (`eq. (25)`, `(27)–(28)`), input norm bounds (`eq. (31)`), practical CVaR ISS (`Lemma 4.2`), ultimate boundedness (`Theorem 4.4`), robust positive invariance (`Theorem 4.6`) |
| `Papers/arxiv_2204_07329/EventTriggered.lean` | Event-triggered closed-loop equivalence (`eq. (48)–(54)`), ultimate boundedness (`Corollary 5.1`, `Corollary 5.2`), positive invariance (`Corollary 5.3`, `Corollary 5.4`) |
| `Papers/arxiv_2204_07329/NumericalExample.lean` | Joint non-vacuity verification on `Section V-D` (`eq. (66)–(68)`) |
| `Papers/arxiv_2204_07329/Counterexample.lean` | Formal scalar counterexample (`cor_et4_relative_trigger_counterexample`) for the literal relative trigger printed in `Corollary 5.4` (`eq. (64)`) |

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2204.07329v2`, `root2.tex`) | Lean Declaration (`Papers.arxiv_2204_07329`) | Module |
|---|---|---|
| `Definition 2.1` (CVaR) | `cvar`, `cvar_eq_rvExpectedShortfall` | `Defs`, `Preliminaries` |
| `Definition 2.2` (Worst-case CVaR) | `worstCaseCVaR`, `MomentAmbiguitySet`, `IidAmbiguitySet` | `Defs` |
| `Lemma 2.3` (Worst-case CVaR of quadratic form) | `worstCaseCVaR_zero_mean_quadratic_eq`, `worstCaseCVaR_zero_mean_quadratic_bounds` | `QuadraticCVaR` |
| `Lemma 2.4` (Worst-case CVaR over i.i.d. ambiguity set) | `worstCaseCVaR_iid_quadratic_eq` | `IidCVaR` |
| `Proposition 2.5` (Coherent risk measure properties) | `worstCaseCVaR_subadditive`, `worstCaseCVaR_posHom`, `worstCaseCVaR_monotone`, `worstCaseCVaR_translation`, `worstCaseCVaR_isCoherentRiskMeasure` | `Preliminaries` |
| `Lemma 2.6` (Quadratic norm-splitting inequality) | `two_inner_le_quad`, `norm_add_sq_le_of_pos`, `norm_mulVec_add_sq_le` | `Preliminaries` |
| System `(1)`, trajectory `(3)`, controllability matrix `(4)` | `linStateNoInput`, `linStateNoInput_eq`, `blockControllabilityMatrix` | `Defs`, `Lyapunov` |
| `Definition 3.1` (Practical worst-case CVaR stability) | `IsPracticalCVaRStable` | `Defs` |
| `Lemma 3.2` (Sufficient condition for practical stability) | `lem_stability` | `NoInput` |
| Trace identity `(9)`, Lyapunov equation `(10)` | `trace_kronecker_blockControllability`, `discreteLyapunovSeries`, `discreteLyapunovSeries_solve`, `trace_kronecker_blockControllability_le_lyapunov`, `discreteLyapunovSeries_posDef` | `Lyapunov` |
| `Definition 3.4` (Worst-case CVaR ultimate boundedness) | `IsCVaRUltimateBound` | `Defs` |
| `Theorem 3.5` (Sufficient condition for ultimate boundedness) | `thm_uub` | `NoInput` |
| `Definition 3.6` (Worst-case CVaR positive invariance) | `IsCVaRPosInvariant` | `Defs` |
| `Theorem 3.7` & `Remark 3.8` (Positive invariance) | `thm_inv`, `thm_inv_of_alpha` | `NoInput` |
| System `(25)`, trajectory `(27)`, input bound `(31)` | `linStateWithInput`, `linStateWithInput_eq`, `norm_blockControllability_input_sq_le` | `Defs`, `BoundedInput` |
| `Definition 4.1` (Practical worst-case CVaR ISS) | `IsPracticalCVaRISS` | `Defs` |
| `Lemma 4.2` (Sufficient condition for practical ISS; see `## Formalization Notes`) | `lem_io_stability` | `BoundedInput` |
| `Definition 4.3` (Worst-case CVaR input ultimate boundedness) | `IsCVaRInputUltimateBound` | `Defs` |
| `Theorem 4.4` (Ultimate boundedness with bounded inputs) | `thm_r_uub` | `BoundedInput` |
| `Definition 4.5` (Worst-case CVaR robust positive invariance) | `IsCVaRRobustPosInvariant` | `Defs` |
| `Theorem 4.6` (Robust positive invariance with bounded inputs) | `thm_r_inv` | `BoundedInput` |
| Event-triggered dynamics `(48)–(54)` | `eventTriggeredState`, `eventTriggeredHeld`, `eventTriggeredError`, `triggerTime`, `eventTriggeredState_eq_linStateWithInput`, `eventTriggeredHeld_eq_of_triggerTime`, `eventTriggered_not_trigger` | `Defs`, `EventTriggered` |
| `Corollary 5.1` (State-error trigger ultimate boundedness) | `cor_et` | `EventTriggered` |
| `Corollary 5.2` (Input-error trigger ultimate boundedness) | `cor_et2` | `EventTriggered` |
| `Corollary 5.3` (State-error trigger positive invariance) | `cor_et3` | `EventTriggered` |
| `Corollary 5.4` (Input-error trigger positive invariance; see `## Formalization Notes`) | `cor_et4`, `cor_et4_relative_trigger_counterexample` | `EventTriggered`, `Counterexample` |
| `Section V-D` Numerical Example (`eq. (66)–(68)`) | `exampleA`, `exampleB`, `exampleE`, `exampleX0`, `exampleSigmaw`, `exampleK`, `exampleEps`, `numerical_example_valid`, `numerical_example_cor_et_at_equality`, `numerical_example_cor_et2_at_equality` | `NumericalExample` |

## Shared Canonical Carriers Used

- `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `Matrix (Fin m) (Fin n) ℝ` (`Mathlib.LinearAlgebra.Matrix.Defs`), `Matrix.PosDef` (`Mathlib.Analysis.Matrix.PosDef`), `Matrix.PosSemidef` (`Mathlib.Analysis.Matrix.Order`), `Matrix.kronecker` (`Mathlib.LinearAlgebra.Matrix.Kronecker`), `Matrix.trace` (`Mathlib.LinearAlgebra.Matrix.Trace`)
- `Matrix.toEuclideanLin` (`TauCeti.Analysis.Matrix.EuclideanLin`)
- `Matrix.spectralNorm` (`PaperLib.Analysis.Matrix.SingularSubspacePerturbation`)
- `ProbabilityTheory.rvExpectedShortfall`, `ProbabilityTheory.IsCoherentRiskMeasure`, `ChanceConstrained.cvarShiftObj` (`PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk`)
- `ODE.IsClassK`, `ODE.IsClassKL` (`PaperLib.Analysis.ODE.ControlBarrier`)
