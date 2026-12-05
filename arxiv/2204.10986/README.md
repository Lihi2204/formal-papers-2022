# Regrets of Proximal Method of Multipliers for Online Non-convex Optimization with Long Term Constraints (`arXiv:2204.10986v2`)

## Formalization Notes

Source file: `PMM_Nonconvex_Online_v2.tex` (`arXiv:2204.10986v2`). Throughout this README and the Lean modules, theorem, proposition, lemma, assumption, and equation numbers refer to the compiled numbering of `PMM_Nonconvex_Online_v2.tex` (where `theorem`, `proposition`, and `lemma` share a single continuous counter).

### 1. Omitted Augmented-Lagrangian Convexity Hypothesis in Proposition 10 (Section 3)

- **Compiled statement (Section 3, Proposition 10)**: Proposition 10 states that under Assumptions A1, B1, and B2, if $f_t(x) = q_0^t(x)$ for all $x \in \mathcal{C}$, $\sigma = T^{-1/2}$, and $\alpha = T^{1/2}$, then
  $$\frac{1}{T}\sum_{t=1}^T f_t(x^t) - \inf_{z \in \Phi} \frac{1}{T}\sum_{t=1}^T f_t(z) \leq \left(\kappa_f^2 + \frac{1}{2}\nu_g^2 + \frac{1}{2}\mathrm{dist}^2(x^1, S^*)\right) T^{-1/2}.$$
- **Note**: The proof applies the three-point proximal optimality inequality to the subproblem update in Eq. (6), which requires convexity of the quadratic-approximation augmented Lagrangian $\mathcal{L}^t_\sigma(\cdot, \lambda^t)$ (Assumption B4). Because the constraint approximations $q_i^t$ are not assumed convex in Proposition 10 (the matrices $\Theta_i^t$ for $i = 1, \dots, p$ are only symmetric, not positive semidefinite), $\mathcal{L}^t_\sigma(\cdot, \lambda^t)$ can be non-convex even when $f_t = q_0^t$ is linear and $\Theta_0^t = 0$. Without Assumption B4, the global minimizer $x^{t+1}$ of the subproblem can become trapped in a suboptimal local basin, violating the stated $O(T^{-1/2})$ bound.
- **Counterexample (`Papers.arxiv_2204_10986.counterexample_prop_qua_obj_without_convexity` in `QuadraticObjective.lean`)**: On $\mathcal{C} = [0, 1] \subset \mathbb{R}$ with $T = 36$ ($\sigma = 1/6$, $\alpha = 6$), linear loss $f_t(x) = \frac{3}{10}x$, concave quadratic constraint $g_1(x) = \frac{24}{5}x(1-x) - \frac{1}{20}$, exact quadratic approximations $\Theta_0^t = 0$ and $\Theta_1^t = -\frac{48}{5}$, Slater point $\widehat{x} = 0$ ($\varepsilon_0 = \frac{1}{20}$), and feasible initial point $x^0 = 1$, all standing assumptions and all stated hypotheses of Proposition 10 hold, the optimal value over $\Phi = [0, \frac{1}{2} - \frac{\sqrt{23}}{4\sqrt{6}}] \cup [\frac{1}{2} + \frac{\sqrt{23}}{4\sqrt{6}}, 1]$ is $0$ (attained at $z^* = 0$, so $\mathrm{dist}(x^0, S^*) = 1$), yet every iterate remains trapped in $[\frac{4}{5}, 1]$, giving average loss $\ge \frac{6}{25} = 0.24$ strictly exceeding the bound $\left(\frac{9}{100} + \frac{529}{800} + \frac{1}{2}\right)\frac{1}{6} = \frac{1001}{4800} \approx 0.2085$.
- **Amended formalization (`Papers.arxiv_2204_10986.regret_quadratic_obj` in `QuadraticObjective.lean`)**: Including Assumption B4 (convexity of $y \mapsto \mathcal{L}^t_\sigma(y, \lambda^t)$ on $\mathcal{C}$) restores the $O(T^{-1/2})$ bound with the exact constants from Proposition 10; joint satisfiability of all hypotheses is verified in `Papers.arxiv_2204_10986.regret_quadratic_obj_witness`.

### 2. Initial-Gradient Hypothesis and Nonempty-Interior Variant in Proposition 8 and Theorem 9

- **Context**: In the proof of Proposition 8 (Eq. (16)), the telescoping objective-gradient difference $\nabla f_1(x^1) - \nabla f_{T+1}(x^{T+1})$ is bounded by $\|\nabla f_1(x^1)\| + \|\nabla f_{T+1}(x^{T+1})\| \leq 2\kappa_f$ using the $\kappa_f$-Lipschitz condition on $\mathcal{C}$ from Assumption A1.
- **Empty-interior domains**: For a general compact convex set $\mathcal{C} \subseteq \mathbb{R}^n$ with empty interior (for example, lying in a proper affine subspace), $\kappa_f$-Lipschitz continuity of $f_t$ on $\mathcal{C}$ only bounds the tangential component of $\nabla f_t$ along the affine span (`vectorSpan ℝ C`), not its orthogonal component. At the terminal iterate $x^T$ (paper $x^{T+1}$), the orthogonal component belongs to $(\mathrm{vectorSpan}\,\mathcal{C})^\perp \subseteq N_{\mathcal{C}}(x^T)$ and is absorbed into the normal-cone witness $w^T$. At the initial iterate $x^0$ (paper $x^1$), however, no normal-cone term $w^0$ enters the sum, so `lagrangian_residual_bound` (and downstream `regret_opmm_finite` and `regret_opmm` in `RegretAnalysis.lean`) includes the explicit ambient initial-gradient hypothesis `hgrad_f0 : ‖gradient (f 0) (x 0)‖ ≤ κ_f` (respectively `∀ T, 1 ≤ T → ‖gradient (f 0) (x T 0)‖ ≤ κ_f` in `regret_opmm`).
- **Nonempty-interior corollary**: Whenever `(interior C).Nonempty`, `vectorSpan ℝ C = ⊤` and Lipschitz continuity of $f_0$ on $\mathcal{C}$ automatically implies `‖gradient (f 0) (x 0)‖ ≤ κ_f`. This is formalized in `Papers.arxiv_2204_10986.lagrangian_residual_bound_of_interior_nonempty` (`RegretAnalysis.lean`), which drops `hgrad_f0`.

### 3. Explicit Constraint-Count Positivity and Indexing Conventions

- **Positive constraint count (`0 < p`)**: In Section 2 (remark after Assumption A3), Proposition 7, and Theorem 9, the source implicitly assumes $p \ge 1$ when deducing $\varepsilon_0 \le \nu_g$ from $\sqrt{p}\,\varepsilon_0 \le \nu_g$ (which is required to ensure $\zeta \le \delta_{\max}$ in Lemma 6). The formalization makes this explicit via `hp : 0 < p` in `eps0_le_nu_g`, `norm_lam_le_psi`, `regret_opmm_finite`, and `regret_opmm`.
- **Zero-based round indexing**: `IsOPMMTrajectory` and the regret statements use 0-based Lean indices $t = 0, \dots, T - 1$ corresponding to paper rounds $t = 1, \dots, T$, with initial state $(x^0, \lambda^0)$ matching paper $(x^1, \lambda^1)$.

## Source & Attribution

- **Title**: *Regrets of Proximal Method of Multipliers for Online Non-convex Optimization with Long Term Constraints*
- **Author(s)**: Liwei Zhang, Haoyang Liu, Xiantao Xiao
- **Copyright**: Copyright © 2022 Liwei Zhang, Haoyang Liu, Xiantao Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10986 (`arXiv:2204.10986v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, algorithms, lemmas, propositions, and theorems in Sections 1–4 and Appendix A of `PMM_Nonconvex_Online_v2.tex` (`arXiv:2204.10986v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero extra axioms.

All declarations reside in `namespace Papers.arxiv_2204_10986` and are built on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Matrix (Fin n) (Fin n) ℝ`, `Matrix.weightedNorm`, `Matrix.weightedDist`, `Optimization.normalCone`, `Optimization.metricProj`).

In Proposition 10, the source omits the augmented-Lagrangian convexity hypothesis (Assumption B4) required by the three-point proximal step in its proof; see `## Formalization Notes` above for a concrete counterexample without Assumption B4 and the amended theorem with Assumption B4 included.

## Module Map

- [`Papers/arxiv_2204_10986.lean`](Papers/arxiv_2204_10986/): Top-level umbrella importing all modules below.
- [`Defs.lean`](Papers/arxiv_2204_10986/Defs.lean): Quadratic approximations (`quadApprox`, `quadApproxVec`), augmented Lagrangian (`augLagrangian`), subproblem objective (`opmmSubproblemObj`), OPMM trajectory predicate (`IsOPMMTrajectory`), algorithm constants (`beta0`, `vartheta`, `psi`, `kappa0`–`kappa3`), and variational/calculus helpers.
- [`DriftLemma.lean`](Papers/arxiv_2204_10986/DriftLemma.lean): Deterministic real-sequence drift bound (`drift_seq_le`, Lemma 6 and Appendix A) and non-vacuity witness (`drift_seq_le_witness`).
- [`Properties.lean`](Papers/arxiv_2204_10986/Properties.lean): Section 2 auxiliary estimates: Slater margin comparison (`sqrt_mul_eps0_le_nu_g`, `eps0_le_nu_g`), cumulative constraint violation (`sum_constraint_le`, Lemma 1; `sum_constraint_le_combined`, Proposition 3), primal step-length sum (`sum_step_norm_sq_le`, Lemma 2), dual multiplier increment bounds (`norm_lam_sub_le`, `abs_norm_lam_sub_le`, `norm_lam_step_bounds`, Lemma 4), multi-step drift (`norm_lam_drift_le`, Lemma 5), and uniform dual multiplier bound (`norm_lam_le_psi`, Proposition 7).
- [`RegretAnalysis.lean`](Papers/arxiv_2204_10986/RegretAnalysis.lean): Section 3 Lagrangian residual bound (`lagrangianResidual`, `lagrangian_residual_bound`, and nonempty-interior variant `lagrangian_residual_bound_of_interior_nonempty`, Proposition 8 / Eq. (16)), finite-horizon and asymptotic $O(T^{-1/8}) + o(T^{-1/8})$ / $O(T^{-1/4}) + o(T^{-1/4})$ regret bounds (`varrho0`, `regret_opmm_finite`, `regret_opmm`, Theorem 9), and joint non-vacuity witness (`regret_opmm_witness`).
- [`QuadraticObjective.lean`](Papers/arxiv_2204_10986/QuadraticObjective.lean): Section 3 $O(T^{-1/2})$ objective reduction regret for convex quadratic objectives (`optimalSet`, `regret_quadratic_obj_pointwise`, `regret_quadratic_obj`, Proposition 10 repaired with Assumption B4), counterexample showing necessity of Assumption B4 (`counterexample_prop_qua_obj_without_convexity`), and two-dimensional joint non-vacuity witness (`regret_quadratic_obj_witness`).
- [`WeightedProjection.lean`](Papers/arxiv_2204_10986/WeightedProjection.lean): Section 4 weighted distance and weighted projection (`weightedDistToSet`, `weightedProj`), gradient and $C^1$ regularity of half squared weighted distance (`hasGradientAt_half_weightedDistToSet_sq`, `contDiff_one_half_weightedDistToSet_sq`, Lemma 11), slack-variable Lagrangian duality (`dualObj_add_eq_inf_slackLagrangian`, `isMinOn_convexSubproblem_of_isMaxOn_dualObj`, Eqs. (20)–(23)), dual gradient and multiplier recovery (`hasGradientAt_dualObj`, `dual_multiplier_update_eq`, Proposition 12 / Eq. (24)), and isotropic specialization $\Theta_0 = \eta I$ (`dualObj_smul_one`, `weightedProj_dualPoint_smul_one`, Eq. (25)).
