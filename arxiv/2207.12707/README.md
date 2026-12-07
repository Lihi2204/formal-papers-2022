# Fast Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantin Sonntag and Sebastian Peitz, *"Fast Multiobjective Gradient
Methods with Nesterov Acceleration via Inertial Gradient-like Systems"* (`arXiv:2207.12707v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across arbitrary
and finite-dimensional real Hilbert spaces.

## Formalization Notes

All notes below refer strictly to the compiled text of `paper_arXiv.tex`
(`arXiv:2207.12707v1`), with every mathematical discrepancy backed by a compiling counterexample
and verified repair under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with explicit regularity and sublevel hypotheses surfaced in the Lean statements.

### 1. Section 3.2, Theorem 3.8 (`paper_arXiv.tex:399–418`): Sign of `v` in `(DI)`

- **Source statement**: Section 3.1 defines the first-order set-valued map
  `F(u, v) = {v} × ((-argMin_{z ∈ C(u)} ⟨z, v⟩) - α v)` (Eq. (2), line 281).
  In Section 3.2, Theorem 3.8 (lines 399–418) claims that any
  solution `(u, v)` of `(DI)` satisfies `x'' + α x' + proj_{C(x)}(-x'') = 0`, citing Lemma A.1 to rewrite `v'(t) ∈ (-argMin_{z ∈ C(u(t))} ⟨z, v(t)⟩) - α v(t)` as
  `-α v(t) = proj_{C(u(t)) + v'(t)}(0)`.
- **Note**: By Lemma A.1 (`eq_metricProj_add_singleton_zero_iff`),
  `-α v = proj_{C(u) + ξ}(0)` is equivalent to `ξ = -α v - z` with
  `z ∈ argMin_{z ∈ C(u)} ⟨z, -α v⟩` (`-v` when `α > 0`), rather than `argMin_{z ∈ C(u)} ⟨z, +v⟩`.
  When `α > 0`, choosing `z` to minimize `⟨z, +v⟩` instead of `⟨z, -v⟩` can produce solutions to
  `(DI)` that fail `(CP)`.
- **Compiling counterexample**: `Papers.arxiv_2207_12707.not_isCPSolution_of_isDISolution_counterexample`
  in `Papers/arxiv_2207_12707/GlobalExistenceCP.lean` constructs `H = ℝ`, `ι = Fin 2`,
  `J x = ![x, -x]` (convex with `0`-Lipschitz gradients), `α = 1 > 0`, `x₀ = 0`, `v₀ = 1`, and the
  constant-velocity trajectory `u(t) = t`, `v(t) = 1`. It proves `IsDISolution J 1 0 1 u v`
  (choosing `z = -1 ∈ argMin_{[-1, 1]} (z ↦ z · 1)`) while `¬ IsCPSolution J 1 0 1 u` (since `(CP)`
  requires `0 + 1 + proj_{[-1, 1]}(0) = 1 ≠ 0`).
- **Verified repair**:
  - When `α ≤ 0`, the literal inclusion `IsDISolution` implies `IsCPSolution` without modification
    (`isCPSolution_of_isDISolution_of_nonpos`).
  - For arbitrary `α : ℝ`, defining the sign-repaired inclusion `IsRepairedDISolution` using
    `cpSecondComp J α u v = (-argMinInner (gradHull J u) (-α • v)) - {α • v}` gives an exact
    pointwise equivalence `mem_cpSecondComp_iff_imog_eq_zero`, yielding both global existence of
    `IsRepairedDISolution` (`exists_global_isRepairedDISolution`) and reduction to `IsCPSolution`
    (`isCPSolution_of_isRepairedDISolution`).

### 2. Section 3.2, Theorems 3.8 & 3.9 (`paper_arXiv.tex:399–425`): Global `C²` vs. Carathéodory $W^{2,1}_{\mathrm{loc}}$ Regularity

- **Source statement**: Theorem 3.9 (`paper_arXiv.tex:420–422`) states that under global Lipschitz
  continuity of `∇f_i` in finite dimensions, for all `x₀, v₀ ∈ H` there exists *"a twice
  continuously differentiable function `x(t)` defined on `[0, +∞)` which is absolutely continuous
  with absolutely continuous first derivative `x'(t)`"* solving `(CP)`.
- **Note**: Because the inclusion `(CP)` has discontinuous acceleration switches when
  `-x''(t)` exits or enters the boundary of `C(x(t))`, global `C²` (`ContDiffOn ℝ 2` or
  `IsClassicalCPSolution`) solutions need not exist even for linear objective functions in `ℝ`,
  whereas Carathéodory $W^{2,1}_{\mathrm{loc}}$ solutions (`x ∈ C¹`, `x'` locally absolutely
  continuous, solving `(CP)` a.e. on `(0, +∞)`) always exist globally.
- **Compiling counterexample**: `Papers.arxiv_2207_12707.not_exists_c2_solution_imog_counterexample`
  in `Papers/arxiv_2207_12707/GlobalExistenceCP.lean` proves on `H = ℝ`, `ι = Fin 2`,
  `J x = ![x, -x]`, `α = 1`, `x₀ = 0`, `v₀ = 1` that every Carathéodory `(CP)` solution must have
  velocity `x'(t) = 2 exp(-t) - 1` on `[0, ln 2]` and `x'(t) = 0` on `[ln 2, ln 2 + 1]`, which is
  non-differentiable at `t = ln 2` (left derivative `-1`, right derivative `0`), giving a counterexample to both
  `∃ x, IsClassicalCPSolution J 1 0 1 x` and `∃ x, ContDiffOn ℝ 2 x (Set.Ici 0) ∧ IsCPSolution J 1 0 1 x`.
- **Verified repair**: `exists_global_isCPSolution` (and Remark 3.10 coercive variant
  `exists_global_isCPSolution_of_coercive`) proves global Carathéodory existence `IsCPSolution`
  on `[0, +∞)` matching the paper's proof mechanism via Aubin–Cellina existence and `IsRepairedDISolution`.

### 3. Section 6.4, Theorem 6.6 (`paper_arXiv.tex:1038–1115`): Initial Step Bound at `k = 1` and Sign-Free Lyapunov Constant

- **Source statement**: Theorem 6.6 (`paper_arXiv.tex:1038–1044`) states
  for all `k ≥ 1` and all `z ∈ H` that
  `σ_k(z) ≤ 2 (‖x¹ - z‖² + ‖x² - z‖²) / (s (k + 1)²)`.
  In the proof (lines 1099–1114), the step `k(k + 2) ≤ (k + 1)²` is combined with
  `σ_{k+1}(z) ≤ (k/(k+2)) σ_k(z) + ...` to write
  `(k + 2)² σ_{k+1}(z) - (k + 1)² σ_k(z) ≤ ...`, and `4 σ_1(z)` is combined with
  `2 ‖x¹ - z‖² / s`.
- **Note**:
  1. At `k = 1`, the claimed inequality `σ_1(z) ≤ 2 (‖x¹ - z‖² + ‖x² - z‖²) / (4 s)` is false
     even for a single linear-quadratic convex function on `ℝ`.
  2. In the telescoping step `(k + 2)² σ_{k+1}(z) - (k + 1)² σ_k(z)` (line 1101), replacing
     `k(k + 2) σ_k(z)` by `(k + 1)² σ_k(z)` requires `0 ≤ σ_k(z)` (which can fail for points `z`
     not weakly dominating `x^k`). Moreover, the bound
     `σ_1(z) ≤ (1 / (2 s)) ‖x² - z‖² - (1 / (2 s)) ‖x² - x¹‖²` claimed in line 1109 is false even
     when `σ_1(z) ≥ 0`: Lemma 6.3 (`paper_arXiv.tex:950–956`) bounds `σ_{k+1}(z)` (hence `σ_2(z)`
     at `k = 1`, where `y¹ = x¹`), not `σ_1(z)`. On the counterexample below (`z = -1`),
     `σ_1(-1) = 199 / 200 ≥ 0`, yet `(1 / (2 s)) ‖x² - (-1)‖² - (1 / (2 s)) ‖x² - x¹‖² = -1 / 2`
     and `4 σ_1(-1) = 199 / 50 > 0 = (2 / s) ‖x² - (-1)‖²`.
- **Compiling counterexample**: `Papers.arxiv_2207_12707.sigmaSeq_one_gt_paper_bound_counterexample`
  in `Papers/arxiv_2207_12707/AcceleratedMethod.lean` constructs `H = ℝ`, `ι = Fin 1`,
  `J x 0 = x + (1 / 200) x²` (convex, `(1 / 100)`-Lipschitz gradient), `s = 1` (`s L = 1 / 100 ≤ 1`),
  `x⁰ = x¹ = 0`, `x² = -1`, and `z = -1`, proving `σ_1(-1) = 199 / 200 > 1 / 2 = 2 (‖x¹ - (-1)‖² + ‖x² - (-1)‖²) / (1 · (1 + 1)²)`.
- **Verified repair**:
  - Conditional literal constant `2` for `k ≥ 2` assuming `σ_1(z) ≤ 0` (`sigmaSeq J x 1 z ≤ 0`)
    and nonnegativity on intermediate steps `2 ≤ j < k`
    (`∀ j, 2 ≤ j → j < k → 0 ≤ sigmaSeq J x j z`) is proved in
    `sigmaSeq_le_two_div_sq_of_nonpos_of_nonneg`, yielding the tighter bound
    `σ_k(z) ≤ 2 ‖x¹ - z‖² / (s (k + 1)²)`.
  - An unconditional positive-semidefinite quadratic Lyapunov repair (proved in
    `sigmaSeq_le_eleven_init_div_sq` and `sigmaSeq_le_eleven_div_sq`) establishes
    `σ_k(z) ≤ 11 (‖x¹ - z‖² + ‖x² - z‖²) / (s (k + 1)²)` for **all** `k : ℕ` and **all** `z ∈ H`
    without any sign assumption on `σ_k(z)`, preserving Theorem 6.7 (`exists_meritU0_rate_accGrad`)
    and its backtracking counterpart (`exists_meritU0_rate_backtrackAccMOG`) unconditionally.

### 4. Explicit Regularity and Sublevel Hypotheses in Sections 4, 5, and 7

- **Proposition 5.4 and Theorem 5.6 (`InertialAlgorithm.lean`)**: `antitone_discreteInertialEnergy_of_hasLipschitzGradOn`, `discreteInertialEnergy_tendsto_and_summable`, and `tendsto_toWeakSpace_paretoCritical_of_isInertialMOGSeq` require the bounded set `B` containing the iterates to be convex (`Convex ℝ B`) so the local quadratic descent inequality holds on line segments between consecutive iterates; this hypothesis is discharged automatically in the global Lipschitz + bounded component sublevel corollary `tendsto_toWeakSpace_paretoCritical_of_isBounded_componentSublevelSet`.
- **Lemma 4.6 (`ContinuousAsymptotics.lean`)**: `exists_tendsto_of_dissipative_second_order_ineq` and `exists_tendsto_of_classical_dissipative_second_order_ineq` assume nonnegativity `∀ t ≥ 0, 0 ≤ h t`, generalizing the paper's "positive" condition (matching `h_z(t) = (1/2)‖x(t) - z‖² ≥ 0`), while `PaperLib.Optimization.FirstOrder.InertialOpial` proves the `BddBelow` generalization.
- **Section 7.2 backtracking merit-function rate (`NumericalEfficiency.lean`)**: `exists_meritU0_rate_backtrackAccMOG` assumes global weak-Pareto domination (`∀ y, ...`) and bounded Pareto fibers on every sublevel level `U` (`∀ U, ...`), accounting for pre-stabilization backtracking iterates (`s_k > 1 / L`) that may temporarily exceed `J (x 0) i` before the step size stabilizes and all iterates remain uniformly bounded by `U`.

## Source & Attribution

- **Title**: *Fast Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like Systems*
- **Author(s)**: Konstantin Sonntag, Sebastian Peitz
- **Copyright**: Copyright © 2022 Konstantin Sonntag, Sebastian Peitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12707 (`arXiv:2207.12707v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, corollary, algorithm
specification, and test-problem construction in `paper_arXiv.tex`
(`arXiv:2207.12707v1`) is formalized inside `namespace Papers.arxiv_2207_12707` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with three compiled-source statement
repairs and explicit regularity/sublevel hypotheses documented alongside compiling counterexamples
in `## Formalization Notes`.

Paper-independent mathematical infrastructure extracted into reusable domain modules (under standard
Lean axioms):

- `PaperLib/Optimization/Multiobjective/MeritFunction.lean`: extended-real Tanabe–Fukuda–Yamashita
  merit function `Multiobjective.meritU0`, improvement gap `Multiobjective.meritStepGap`, weak
  Pareto characterization, lower semicontinuity, cluster-point optimality, and smooth convex
  `weakParetoSet Set.univ J = paretoCriticalSet J`.
- `PaperLib/Optimization/FirstOrder/InertialOpial.lean`: continuous-time Opial weak convergence
  lemma on `[0, +∞)`, Alvarez–Attouch inertial scalar sequence convergence, and Attouch–Goudou–Redont
  second-order dissipative differential inequality.
- `PaperLib/Analysis/ODE/HilbertInclusion.lean`: Aubin–Cellina local Peano-type existence
  theorem for nonautonomous and autonomous differential inclusions in real Hilbert spaces with
  locally compact minimal-norm selections, finite-dimensional sufficiency, and Riesz/sharpness
  results.

Numerical experiments in Section 8 (`plots/*` timing/iteration tables and figures, which are empirical
MATLAB measurements rather than mathematical theorems) are outside the mathematical theorem scope,
while the exact smooth convex log-sum-exp objective, Witting's nonconvex biobjective Pareto set, and
an intended-domain joint non-vacuity witness (`EuclideanSpace ℝ (Fin 2)`) are formally verified in
`Papers/arxiv_2207_12707/NumericalExamples.lean`.

## Module Map

- `Papers/arxiv_2207_12707/Defs.lean`: Appendix A convex projection characterizations
  (`metricProj_add_singleton`, `eq_metricProj_add_singleton_zero_iff`,
  `neg_smul_add_eq_metricProj_add_singleton_zero_iff`), Section 2 `unitSimplex`, `gradHull`,
  sublevel sets, convex `P ⊆ P_w = P_c`, merit specialization `mopMerit`, local descent lemma,
  continuous-time `(DI)`/`(CP)` definitions, and discrete inertial, accelerated, subproblem-free,
  and backtracking definitions.
- `Papers/arxiv_2207_12707/Existence.lean`: Section 3.1 compactness and convexity of `F(u, v)`,
  parametric linear-minimization stability, upper semicontinuity, finite-dimensionality equivalence
  for local compactness of `q ↦ metricProj (F q) 0`, Aubin–Cellina bridge, and local/global
  existence for `(DI)` (`exists_local_isDISolutionOn`, `exists_global_isDISolution`).
- `Papers/arxiv_2207_12707/GlobalExistenceCP.lean`: Section 3.2 sign-repaired inclusion
  `IsRepairedDISolution` reduction to `IsCPSolution`, global Carathéodory existence for `(CP)` in
  finite dimensions (`exists_global_isCPSolution`), Remark 3.10 coercive extension under
  bounded-set Lipschitz gradients (`exists_global_isCPSolution_of_coercive`), and scalar
  counterexamples (`not_isCPSolution_of_isDISolution_counterexample`,
  `not_exists_c2_solution_imog_counterexample`).
- `Papers/arxiv_2207_12707/ContinuousAsymptotics.lean`: Section 4 infinite-dimensional asymptotic
  analysis of `(IMOG')`/`(CP)`, Lyapunov energy dissipation (`imogEnergy_ae_deriv_le_of_isCPSolution`),
  `L²`/`L^∞` velocity and acceleration estimates (`energy_and_velocity_estimates_of_isCPSolution`),
  weak-strong demiclosedness of `gradHull`, continuous-time Opial target-set analysis, and weak
  convergence to Pareto critical and weakly Pareto optimal points
  (`tendsto_toWeakSpace_paretoCritical_of_isCPSolution`).
- `Papers/arxiv_2207_12707/InertialAlgorithm.lean`: Section 5 implicit/explicit inertial method
  equivalence (`implicit_inertial_step_iff`, `existsUnique_implicit_inertial_step`), discrete energy
  dissipation (`discreteInertialEnergy_succ_sub_le`), sublevel boundedness, square-summability of
  steps, discrete Opial weak convergence (`tendsto_toWeakSpace_paretoCritical_of_isInertialMOGSeq`),
  and coercive sublevel corollary.
- `Papers/arxiv_2207_12707/AcceleratedMethod.lean`: Section 6 Nesterov-accelerated method
  (Algorithm 1), discrete energy dissipation (`accGradEnergy_sub_le`), strong primal-dual Lagrangian
  equivalence (`accPrimal_dual_eq`), conditional constant-`2` bound, `k = 1` counterexample
  (`sigmaSeq_one_gt_paper_bound_counterexample`), unconditional PSD Lyapunov `O(k⁻²)` bound
  (`sigmaSeq_le_eleven_div_sq`), `O(k⁻²)` merit-function convergence
  (`exists_meritU0_rate_accGrad`), and algebraic equivalence with the linearized Tanabe–Fukuda–Yamashita
  subproblem (`isMinOn_tanabeLinearizedObj_iff_accQPSubproblemObj`).
- `Papers/arxiv_2207_12707/NumericalEfficiency.lean`: Section 7 subproblem-free discretization and
  simplex LP vertex attainment (`apply_mem_argMinInner_convexHull_range`,
  `altFiniteDiffScheme_iff_exists_unitSimplex_isMinOn`, Algorithm 2 `exists_isAccMOGWithoutQPSeq`),
  finite backtracking termination, eventual step constancy (`eventually_const_backtrackStep`), and
  preserved `O(k⁻²)` function-value and merit-function convergence rates under backtracking
  (`exists_sigmaSeq_rate_backtrackAccMOG`, `exists_meritU0_rate_backtrackAccMOG`).
- `Papers/arxiv_2207_12707/NumericalExamples.lean`: Section 8 smooth convex log-sum-exp objective
  properties and `(n, m, p) = (20, 3, 50)` benchmark (`logSumExpObj_benchmark_20_3_50`), Witting's
  nonconvex biobjective Pareto set (`paretoSet_wittingObj`, `not_convexOn_wittingObj`), and an
  intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`
  (`joint_nonvacuity_biobjQuadObj`).
- `## Formalization Notes`: compiled-source statement discrepancies, scalar
  counterexamples, and verified repairs.
