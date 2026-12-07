# Formalization of `arXiv:2204.09631v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of the mathematical definitions, algorithms, subproblem optimality equivalences, convergence theorems, synthetic recourse examples, and statement-discrepancy counterexamples from Jingyi Wang and Cosmin G. Petra, *"An optimization algorithm for nonsmooth nonconvex problems with upper-$C^2$ objective"* (`arXiv:2204.09631v1`).

## Source & Attribution

- **Title**: *An Optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective*
- **Author(s)**: Jingyi Wang, Cosmin G. Petra
- **Copyright**: Copyright © 2022 Jingyi Wang, Cosmin G. Petra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09631 (`arXiv:2204.09631`, formalized from `arXiv:2204.09631v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, witnesses, and counterexamples live inside `namespace Papers.arxiv_2204_09631` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatized pillars. Every compiled mathematical definition, assumption, algorithm specification, lemma, proposition, theorem, and analytic example (Examples 1 and 2) from the active compiled source (`paper_new.tex`, terminating at `\end{document}` at line 85) is formalized on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Optimization.*`, `PaperLib.Matrix.vecL1Norm`, and `TauCeti.Geometry.Convex.Cone.FiniteDuality`).

Five Section 3 convergence claims (Lemma 3.7, Theorem 3.8, Lemma 3.14, Theorem 3.15, and Theorem 3.16) and the introductory remark claiming all $C^1$ functions are upper-$C^2$ (`Sections_journal/Introduction.tex`, line 79) do not hold verbatim under the stated hypotheses of `arXiv:2204.09631v1`. They are accompanied by compiling counterexamples (`Subdifferential.lean`, `Counterexamples.lean`, `StabilizationCounterexamples.lean`, `BundleSubproblem.lean`) and proved under repaired hypotheses ($C^{1+}$ regularity with locally Lipschitz derivative and $C^2$ corollaries, `BoxEqProblem.HasMixedTrialLICQ`, bounded multiplier/penalty regimes with accumulation-point `HasLICQ`, monotone convergence of penalty parameters instead of eventual constancy, and summation by parts on `activePenalty`, together with the permissive vs. strict restoration trigger analysis); see [Formalization Notes](#formalization-notes).

Empirical and non-formalizable items remain outside the formal theorem scope:
- Example 3: empirical smoothed SCACOPF numerical benchmark on ARPA-E Grid Optimization competition grid data (`Sections_journal/Examples.tex`, lines 135–165).
- Remark 1 (Section 3.2): practical heuristic discussion on reducing $\alpha_k$ or using diagonal scaling (`Sections_journal/Algorithm2.tex`, lines 365–374).
- Figures 1–4 (`img/*.png`): Figures 2–4 are empirical numerical convergence plots outside formal proof scope, while the analytical feasible-set and singularity properties illustrated in Figure 1 for Examples 1 and 2 are proved directly in `Examples.lean`.
- Post-`\end{document}` lines and un-`\input`ed draft files (`Sections_journal/Algorithm.tex`, `Sections_journal/Appendix.tex`) are excluded.

## Module Map

- [`Subdifferential.lean`](Papers/arxiv_2204_09631/Subdifferential.lean): lower/upper regular and general subdifferentials (Section 2), Clarke subdifferential equivalences under regularity, parametric lower-/upper-$C^k$ characterizations, $C^{1+}$ (and $C^2$) weak-concavity sufficiency, quadratic inequalities, prox-regularity contrasts, the $C^1$ non-upper-$C^2$ witness `c1NotUpperC2Fn`, and the cusp witness $x \mapsto -\|x\|$.
- [`ProblemCore.lean`](Papers/arxiv_2204_09631/ProblemCore.lean): Euclidean box geometry, normal cones, $\ell_1$ vector norm, `GeneralUpperC2Problem` (Section 1 composite problem), `BoxEqProblem` (Section 2 simplified box-equality problem), Clarke KKT optimality, calmness, and LICQ-to-KKT necessity.
- [`BundleSubproblem.lean`](Papers/arxiv_2204_09631/BundleSubproblem.lean): `IsUpperC2OnBox` (Assumption 3.1), `HasBoundedConstraintHessian` (Assumption 3.2), the $C^{1+}$ Taylor remainder relaxation (`abs_c_add_smul_sub_le_of_lipschitzOn_fderiv`), the literal feasible-point Assumption 3.2 counterexample (`exists_feasible_hessian_bound_zero_not_taylor`), quadratic bundle subproblem, existence/uniqueness, KKT equivalence, finite-step KKT termination, $\ell_1$ merit, line-search equivalence (Lemma 3.5), and `IsBundleRun` (Algorithm 1).
- [`Problem.lean`](Papers/arxiv_2204_09631/Problem.lean): convenience re-export of `ProblemCore` and `BundleSubproblem`.
- [`BundleConvergence.lean`](Papers/arxiv_2204_09631/BundleConvergence.lean): proximal stabilization (Lemma 3.3), halving line-search termination (Lemma 3.4), exact merit descent (Lemma 3.6), mixed trial-point LICQ (`HasMixedTrialLICQ`), summation-by-parts step vanishing, and repaired Lemma 3.7 and Theorem 3.8.
- [`ConvexConstraintBundle.lean`](Papers/arxiv_2204_09631/ConvexConstraintBundle.lean): line-search-free bundle subproblem and Clarke KKT convergence under convex bounded constraints (Proposition 3.9) with a concrete 2D non-vacuity witness.
- [`ConsistencyRestoration.lean`](Papers/arxiv_2204_09631/ConsistencyRestoration.lean): slack-variable and nonsmooth consistency-restoration subproblems, KKT equivalence, residual sign and active/violated set multiplier bounds (Lemma 3.10), penalty line search, and `IsCombinedBundleRun` (Algorithm 2).
- [`ConsistencyConvergence.lean`](Papers/arxiv_2204_09631/ConsistencyConvergence.lean): restoration proximal stabilization (Lemma 3.11), penalty line-search termination (Lemma 3.12), merit descent (Lemma 3.13), summation by parts on `activePenalty`, and repaired Lemma 3.14, Theorem 3.15, and Theorem 3.16.
- [`Examples.lean`](Papers/arxiv_2204_09631/Examples.lean): squared-distance recourse weak concavity (`sqDistToSet`) and full analytic verification of Examples 1 and 2, including unbounded second-order curvature, non-differentiability, failure of prox-regularity, and `IsUpperC2OnBox` witnesses under $C^{1+}$ (and $C^2$) regularity of $f$.
- [`Counterexamples.lean`](Papers/arxiv_2204_09631/Counterexamples.lean): compiling counterexamples (`ceProblem`, `ceTraj`) under all standing assumptions and accumulation-point `HasLICQ` showing multiplier/penalty divergence and convergence to an infeasible non-KKT point, together with direct refutations of `IsUpperC2OnBox` for `example1BoxProblem c1NotUpperC2Fn` and `example2BoxProblem c1NotUpperC2Fn`.
- [`StabilizationCounterexamples.lean`](Papers/arxiv_2204_09631/StabilizationCounterexamples.lean): compiling counterexamples refuting finite-step $\theta_k$/$\pi_k$ stabilization under `HasMixedTrialLICQ` (`stabProblem`, `stabBundleTraj`, `stabCombinedTraj`), intended-domain convergence non-vacuity witnesses, and combined finite/infinite-restoration counterexamples on `ceProblem`.

## Formalization Notes

This note records four mathematical discrepancies and clarifications encountered when formalizing the active compiled text of Jingyi Wang and Cosmin G. Petra, *"An optimization algorithm for nonsmooth nonconvex problems with upper-$C^2$ objective"* (`arXiv:2204.09631v1`, `Sections_journal/Introduction.tex`, `Sections_journal/Algorithm2.tex`, and `Sections_journal/Examples.tex`), together with compiling counterexamples on canonical carriers and the verified repairs implemented in this formalization (proved under standard Lean axioms).

---

### 1. Accumulation-Point LICQ vs. Trial-Point Bound Complementarity

- **Compiled source locations** (`arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex`):
  - Lemma 3.7 (lines 678–713)
  - Theorem 3.8 (lines 716–779)
  - Lemma 3.14 (lines 1543–1579)
  - Theorem 3.15 (lines 1588–1593)
  - Theorem 3.16 (lines 1598–1641)

- **Discrepancy**:
  The proofs of Lemma 3.7 and Lemma 3.14 assume LICQ at accumulation points $\bar{x}$ of the serious-step sequence $\{x_k\}$ and infer that the subproblem bound multipliers $\zeta_l^{k+1}, \zeta_u^{k+1}$ can only be nonzero on bounds active at $\bar{x}$. However, in the subproblem optimality conditions for Algorithm 1 and Algorithm 2, complementarity holds at the *trial point* $x_k + d_k$ ($\zeta_{l,i}^{k+1}(x_k + d_k)_i = 0$ and $\zeta_{u,i}^{k+1}(x_k + d_k - x_u)_i = 0$) rather than at $x_k$. Before $\|d_k\| \to 0$ is established, bounds active at $x_k + d_k$ need not remain active at $\bar{x}$. Consequently, a coordinate bound active at $x_k + d_k$ (for instance $x_0 \ge 0$) can cancel linearly against $\nabla c_j(x_k)$ even though LICQ holds at every accumulation point $\bar{x}$ of $\{x_k\}$ and at every feasible point of the problem.

- **Compiling counterexamples**:
  - **Simplified bundle method (`Counterexamples.lean`)**: `ceProblem : BoxEqProblem 2 1` on $[0, 2]^2$ satisfies all standing assumptions: objective $r(x) = 0$ (`IsUpperC2OnBox ceProblem.xUpper 1 0 ceProblem.r`), $C^2$ equality constraint $c_0(x) = \mathrm{ceCubicKink}(x_0) - x_1^2$ with bounded Hessian (`exists_hasBoundedConstraintHessian_ceProblem`), and nonempty compact feasible set satisfying `HasLICQ` and calmness at every feasible point (`hasLICQ_and_isCalmAt_of_mem_feasibleSet_ceProblem`). Along the valid infinite-step run `ceTraj` (`isBundleRun_ceTraj`), $x_k = (u_k, 0)$ with $u_k \downarrow u_{\infty} > 3/4$ and $d_k = (-u_k, 0)$, so the trial point $x_k + d_k = (0, 0)$ activates $x_0 \ge 0$ while $\nabla c_0(x_k) = e_0$, allowing canceling multipliers $\lambda_0^{k+1} = -u_k - M_k$ and $\zeta_{l,0}^{k+1} = M_k \to +\infty$. Backtracking step sizes $\beta_k = (1/4)^{k+2}$ keep $x_k \to \text{ceLimit} = (u_{\infty}, 0)$, where LICQ holds (`hasLICQ_ceLimit`), yet `‖ceTraj.lam k‖ → ∞`, `‖ceTraj.zetaL k‖ → ∞`, `ceTraj.θ k → ∞` (`counterexample_lemma_bounded_lp`), and `ceLimit` is infeasible and not a Clarke KKT point (`counterexample_theorem_simp_KKT`).
  - **Combined finite- and infinite-restoration runs (`StabilizationCounterexamples.lean`)**: `ceTraj.toCombined` satisfies all standing assumptions including `IsCombinedBundleRun`, the strict inconsistency trigger `UsesStrictInconsistencyTrigger` (`Algorithm2.tex:194, 1235–1237`), zero restoration steps, and accumulation-point `HasLICQ`, refuting Theorem 3.15 under accumulation-point LICQ alone (`counterexample_theorem_consistency_finite`). For the infinite-restoration regime of Lemma 3.14 and Theorem 3.16 (`Algorithm2.tex:1618–1620`, which assumes infinitely many Algorithm 2 calls can occur with bounded $\pi_k$ and $v^{k_s}, w^{k_s} \to 0$), `ceCombinedTraj` satisfies the permissive `IsCombinedBundleRun` specification (invoking restoration at odd $k$ even though the Algorithm 1 subproblem remains consistent, so it does not satisfy `UsesStrictInconsistencyTrigger`), alternates normal and restoration steps infinitely often on `ceProblem`, satisfies accumulation-point `HasLICQ`, and drives `ceCombinedTraj.π k → ∞` while accumulating at the infeasible non-KKT point `ceLimit` (`counterexample_lemma_bounded_penalty_and_theorem_consistency_bounded`). By contrast, under `UsesStrictInconsistencyTrigger`, `ConsistencyConvergence.lean` independently proves that infinitely many restoration calls unconditionally force $\pi_k \to +\infty$ (`IsCombinedBundleRun.tendsto_π_atTop_of_strictTrigger_infinite`) and that under `HasMixedTrialLICQ` restoration must terminate in finitely many steps (`IsCombinedBundleRun.finite_restoration_of_strictTrigger`).

- **Verified repairs**:
  1. Require mixed trial-point LICQ (`BoxEqProblem.HasMixedTrialLICQ xBar yBar`) at every accumulation pair $(\bar{x}, \bar{y})$ of $(x_k, x_k + d_k)$ (using equality gradients at $\bar{x}$ and active box bounds at $\bar{y}$, which holds automatically on $\bar{y} = \bar{x}$ whenever LICQ holds globally on the box or once $\|d_k\| \to 0$): `IsBundleRun.bounded_multipliers_of_hasMixedTrialLICQ`, `IsBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ`, `IsCombinedBundleRun.bounded_multipliers_and_penalty_of_hasMixedTrialLICQ`, `IsCombinedBundleRun.finite_restoration_of_strictTrigger`, `IsCombinedBundleRun.isClarkeKKTPoint_of_hasMixedTrialLICQ`, `IsCombinedBundleRun.isClarkeKKTPoint_of_finite_restoration`, `IsCombinedBundleRun.isClarkeKKTPoint_of_infinite_restoration`, and `IsCombinedBundleRun.isClarkeKKTPoint_of_strictTrigger`.
  2. Equivalently, retain ordinary accumulation-point `HasLICQ` at accumulation points of $\{x_k\}$ alongside explicit boundedness of multipliers/penalties (`IsBundleRun.isClarkeKKTPoint_of_bdd_lam_hasLICQ`, `IsCombinedBundleRun.isClarkeKKTPoint_of_bdd_π_hasLICQ`).

---

### 2. Bounded Monotone Convergence vs. Finite-Step Stabilization of $\theta_k$ and $\pi_k$

- **Compiled source locations** (`arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex`):
  - Lemma 3.7 (line 682 and proof lines 711–712): claims boundedness of $\{\lambda^k\}$ implies $\exists k, \forall t \ge k, \theta_t = \theta_k$.
  - Theorem 3.8 (proof line 736): assumes $\theta_t = \bar{\theta}$ becomes eventually constant for $t \ge k_1$.
  - Lemma 3.14 (lines 1545–1546 and proof line 1578): claims $\{\pi_k\}$ stabilizes ($\exists k, \forall t \ge k, \pi_t = \pi_k$).
  - Theorem 3.16 (proof lines 1608–1612): assumes $\theta_t = \pi_t = \bar{\pi}$ becomes eventually constant for $t \ge k_1$.

- **Discrepancy**:
  Even under uniform boundedness $\|\lambda^{k+1}\|_\infty \le \Lambda$, the update formulas $\theta_k = \max\{\theta_{k-1}, \eta_{\gamma}^- \|\lambda^{k+1}\|_\infty + \gamma\}$ (Step 7 of Algorithm 1) and $\pi_k = \max\{\pi_{k-1}, \theta_{k-1}, \|\lambda^{k+1}\|_\infty + \gamma_f\}$ (Step 5 of Algorithm 2) ensure that the monotone non-decreasing sequences $\{\theta_k\}$ and $\{\pi_k\}$ are bounded above and hence converge to finite limits in $\mathbb{R}$, **not** that they become eventually constant. Whenever $\|\lambda^{k+1}\|_\infty$ approaches its supremum strictly from below, $\theta_k$ and $\pi_k$ increase strictly at infinitely many iterations.

- **Compiling counterexamples under `HasMixedTrialLICQ` (`StabilizationCounterexamples.lean`)**:
  - `stabProblem : BoxEqProblem 2 1` on $[0, 3]^2$ has smooth objective $r(x) = \frac{1}{2}(x_0 - 1)^2 - (3 - x_0)(x_1 - 1)$ (`IsUpperC2OnBox stabProblem.xUpper 1 10 stabProblem.r`), linear constraint $c_0(x) = x_1 - 1$ (`HasBoundedConstraintHessian 0`), and `HasLICQ` at every feasible point.
  - **Bundle run (`stabBundleTraj`, `counterexample_theta_stabilization_and_witness_bundleConvergence`)**: `stabBundleTraj` is a valid `IsBundleRun` under all standing assumptions with infinitely many distinct iterates $x_k = (1 + (3/4)^k, 1) \to (1, 1)$ satisfying `HasMixedTrialLICQ` at every accumulation pair of $(x_k, x_k + d_k)$ and bounded multipliers $\|\lambda^{k+1}\| = 2 - (3/4)^k \le 2$, yet $\theta_0 = 0$ and $\theta_{k+1} = 3 - (3/4)^k \to 3$ is strictly monotone (`strictMono_stabBundleTraj_θ`) and never eventually constant (`not_exists_eventually_const_stabBundleTraj_θ`).
  - **Infinite-restoration combined run (`stabCombinedTraj`, `counterexample_pi_stabilization_and_witness_infiniteRestoration`)**: `stabCombinedTraj` is a valid run under the permissive `IsCombinedBundleRun` specification (matching the bounded-$\pi_k$ infinite-restoration regime of `Algorithm2.tex:1618–1620`; it invokes restoration at every $k$ on the consistent linear constraint $x_1 - 1 = 0$ rather than satisfying `UsesStrictInconsistencyTrigger`, under which `IsCombinedBundleRun.tendsto_π_atTop_of_strictTrigger_infinite` and `IsCombinedBundleRun.finite_restoration_of_strictTrigger` already rule out bounded infinite restoration). It satisfies `HasMixedTrialLICQ` and bounded multipliers $\|\lambda^{k+1}\| \le 2$, yet $\pi_0 = 2$ and $\pi_{k+1} = 3 - (3/4)^k \to 3$ increases strictly for all $k \ge 1$ and never eventually stabilizes (`not_exists_eventually_const_stabCombinedTraj_π`).

- **Verified repairs**:
  1. Prove uniform upper bounds and monotone convergence of $\theta_k$, $\pi_k$, and `activePenalty` in `exists_upperBound_and_tendsto_θ` (`BundleConvergence.lean`) and `bounded_multipliers_and_penalty_of_hasMixedTrialLICQ` (`ConsistencyConvergence.lean`).
  2. Prove $\sum_i \|d_{k_0+i}\|^2 < \infty$ (hence $\|d_k\| \to 0$) directly via summation by parts—telescoping $\phi_{1,\theta_{k+1}}(x_k) - \phi_{1,\theta_{k+2}}(x_{k+1}) + (\theta_{k+2} - \theta_{k+1}) C_c$ in `IsBundleRun.tendsto_norm_d_zero_of_bdd_lam` (`BundleConvergence.lean`) and the analogous active-penalty telescope in `IsCombinedBundleRun.tendsto_norm_d_zero_of_bdd_π` (`ConsistencyConvergence.lean`)—without assuming finite-step constancy of $\theta_k$ or $\pi_k$.

---

### 3. $C^1$ vs. $C^{1+}$/$C^2$ Regularity for Upper-$C^2$ Functions (and Examples 1–2)

- **Compiled source locations** (`arXiv:2204.09631v1`, `Sections_journal/Introduction.tex`, line 79; `Sections_journal/Examples.tex`, lines 17–22 and 66–72):
  - `Introduction.tex` claims: *"Any finite, concave function is upper-$C^2$ [Rockafellar–Wets, Theorem 10.33], as are continuously differentiable functions [Rockafellar–Wets, Proposition 13.34]."*
  - `Examples.tex` states that the first-stage term $f(x_1) : \mathbb{R} \to \mathbb{R}$ in Examples 1 and 2 is a continuously differentiable ($C^1$) function.

- **Discrepancy**:
  Continuously differentiable ($C^1$) functions are not automatically upper-$C^2$ (locally weakly concave). Rockafellar–Wets Proposition 13.34 applies to $C^{1+}$ functions (differentiable with locally Lipschitz gradient/Fréchet derivative, including all $C^2$ functions). Consequently, `IsUpperC2OnBox` for the shifted first-stage objectives in Examples 1 and 2 fails under `ContDiff ℝ 1 f` alone.

- **Compiling counterexamples (`Subdifferential.lean`, `Counterexamples.lean`)**:
  - `c1NotUpperC2Fn : ℝ → ℝ`, given by $t \mapsto \max(0, t)\sqrt{t}$, is globally continuously differentiable (`contDiff_one_c1NotUpperC2Fn : ContDiff ℝ 1 c1NotUpperC2Fn`), yet fails weak concavity on $(-1, 1)$ for every modulus $\rho \in \mathbb{R}$ (`not_isWeaklyConcaveOn_c1NotUpperC2Fn : ∀ ρ : ℝ, ¬IsWeaklyConcaveOn ρ (Set.Ioo (-1) 1) c1NotUpperC2Fn`).
  - Directly instantiating Examples 1 and 2 with `c1NotUpperC2Fn` fails `IsUpperC2OnBox` for every `C : ℝ` and `L : NNReal` (`not_isUpperC2OnBox_example1BoxProblem_c1NotUpperC2Fn`, `not_isUpperC2OnBox_example2BoxProblem_c1NotUpperC2Fn` in `Counterexamples.lean`).

- **Verified repair (`Subdifferential.lean`, `Examples.lean`)**:
  - `exists_pos_isWeaklyConcaveOn_of_locallyLipschitzOn_fderiv` and `exists_pos_isWeaklyConcaveOn_of_locallyLipschitz_fderiv` (`Subdifferential.lean`) formalize the sharp Rockafellar–Wets Proposition 13.34 sufficiency under $C^{1+}$ regularity (differentiability with locally Lipschitz Fréchet derivative), with the $C^2$ statements (`exists_pos_isWeaklyConcaveOn_of_contDiffOn_two` and `exists_pos_isWeaklyConcaveOn_of_contDiff_two`) proved as corollaries.
  - `exists_isUpperC2OnBox_example1BoxProblem_of_locallyLipschitz_deriv` and `exists_isUpperC2OnBox_example2BoxProblem_of_locallyLipschitz_deriv` (`Examples.lean`) establish `IsUpperC2OnBox` for the shifted box formulations of Examples 1 and 2 for every globally $C^{1+}$ function $f$ (differentiable everywhere with locally Lipschitz derivative), with the $C^2$ corollaries `exists_isUpperC2OnBox_example1BoxProblem` and `exists_isUpperC2OnBox_example2BoxProblem` preserved directly.

---

### 4. Assumption 3.2: Box-Wide Directional Hessian Bound vs. Feasible-Point Typo

- **Compiled source location** (`arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex`, Assumption 3.2, lines 14–16 and prose remark line 17):
  - Writes $\frac{1}{2}\lvert x^T \nabla^2 c_j(x) x\rvert \le H_u^c \|x\|^2$ for feasible $x$.

- **Clarification and counterexample**:
  - The literal feasible-point quadratic-form bound is insufficient for the line-search Taylor remainder bounds in `Algorithm2.tex` (lines 408 and 1318): `exists_feasible_hessian_bound_zero_not_taylor` (`BundleSubproblem.lean`) exhibits a smooth 1D problem `BoxEqProblem 1 1` with $c_0(x) = x_0 + x_0^2$ on $[0, 1]$ (unique feasible point $x = 0$) satisfying the literal feasible-point bound with $H_c = 0$, yet violating `HasBoundedConstraintHessian 0` and the second-order Taylor remainder bound at $x = 1$, $d = -2/3$, $\beta = 1$.
  - The surrounding prose in `Algorithm2.tex` (lines 13 and 17: *"uniform boundedness on the Hessian of the constraints"* and Lipschitz continuous derivative) and the line-search proofs use the intended directional box-wide bound $\frac{1}{2}\lvert d^T \nabla^2 c_j(z) d\rvert \le H_u^c \|d\|^2$ across all $z \in [0, x_u]$ and $d \in \mathbb{R}^n$, formalized by `BoxEqProblem.HasBoundedConstraintHessian`, while the $C^{1+}$ Lipschitz-gradient relaxation of line 17 is formalized by `BoxEqProblem.abs_c_add_smul_sub_le_of_lipschitzOn_fderiv` (`BundleSubproblem.lean`).
