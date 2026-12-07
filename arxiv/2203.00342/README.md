# Gradient Descent Is Optimal Under Lower Restricted Secant Inequality And Upper Error Bound

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2203.00342` (NeurIPS 2022 camera-ready LaTeX source).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing the staged NeurIPS 2022
camera-ready LaTeX source of Charles Guille-Escuret, Adam Ibrahim, Baptiste Goujaud, and Ioannis
Mitliagkas, *"Gradient Descent Is Optimal Under Lower Restricted Secant Inequality And Upper Error
Bound"* (`arXiv:2203.00342`, https://arxiv.org/abs/2203.00342).

### 1. Pointwise Independence Requires a Fixed Candidate Minimizer Set $X^*$

- **Source location**: `sections/interpolation.tex`, lines 85–88, in
  `arXiv:2203.00342` (NeurIPS 2022 camera-ready source).
- **Note**: The remark states that a family $(x_i, g_i)_i$ admits an interpolant
  in $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ if and only if each singleton $\{(x_i, g_i)\}$
  admits an interpolant in $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$, and similarly for the
  sufficient value-and-gradient interpolation conditions on $(x_i, f_i, g_i)_i$ from
  . The immediately following paragraph (`sections/interpolation.tex`, line 90)
  clarifies the property actually used in Section 5: given a *fixed* convex candidate minimizer set
  $X^*$, joint interpolability with minimizer set $X^*$ reduces to checking each sample point
  individually against $X^*$.

  Without fixing a common convex set $X^*$ across sample indices $i$, singleton interpolability
  does not imply joint interpolability. Any joint interpolant $f \in \mathrm{RSI}^-(\mu) \cap
  \mathrm{EB}^+(L)$ has a single convex global minimizer set $X_f^*$, and orthogonal projections
  $x_i^*$ onto $X_f^*$ are non-expansive ($\|x_1^* - x_0^*\|_2 \le \|x_1 - x_0\|_2$). Choosing
  distinct sample points $x_0 = 0$ and $x_1 = e_0$ in $\mathbb{R}^d$ ($d \ge 1$) with $\mu = 1$,
  $L = 2$, $g_0 = 4 e_0$, and $g_1 = -4 e_0$ (and values $f_0 = f_1 = 12$) makes each singleton
  interpolable in $\mathrm{RSI}^-(1) \cap \mathrm{EB}^+(2)$ via separate singleton minimizer sets
  $X_0^* = \{-4 e_0\}$ and $X_1^* = \{5 e_0\}$, whereas $\mathrm{RSI}^-(1)$ on a shared convex set
  $X^*$ forces $\langle e_0, x_0^* \rangle \le -1$ and $\langle e_0, x_1^* \rangle \ge 2$,
  contradicting $\langle e_0, x_1^* - x_0^* \rangle \le \|x_1^* - x_0^*\|_2 \le \|x_1 - x_0\|_2 =
  1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2203_00342.exists_two_points_singleton_interp_not_joint_interp`
    (`Papers/arxiv_2203_00342/Independence.lean`): constructs two separate points in
    `EuclideanSpace ℝ (Fin d)` ($d \ge 1$) whose singletons $(x_i, g_i)$ are each interpolable in
    `lowerRSI 1 ∩ upperEB 2`, while no single function in `lowerRSI 1 ∩ upperEB 2` interpolates
    both gradients simultaneously.
  - `Papers.arxiv_2203_00342.exists_two_points_singleton_val_interp_not_joint_interp`
    (`Papers/arxiv_2203_00342/Independence.lean`): establishes the analogous two-point
    counterexample for joint value-and-gradient data $(x_i, f_i, g_i)$ and the convex-set
    sufficient condition of .
- **Amended statements**:
  - `Papers.arxiv_2203_00342.fixed_minSet_grad_interp_iff_forall_singleton`
    (`Papers/arxiv_2203_00342/Independence.lean`): for any fixed nonempty closed convex set
    $X^* \subseteq \mathbb{R}^d$, $0 < \mu \le L$, and separate points $(x_i)_{i \le n}$, a single
    function $f \in \mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ with $X_f^* = X^*$ interpolates all
    $(x_i, g_i)$ if and only if each singleton $(x_i, g_i)$ admits an interpolant in
    $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ with global minimizer set $X^*$.
  - `Papers.arxiv_2203_00342.fixed_minSet_val_grad_interp_iff_forall_singleton`
    (`Papers/arxiv_2203_00342/Independence.lean`): establishes the corresponding fixed-$X^*$
    pointwise independence equivalence for value-and-gradient interpolation with potential values
    $f_i = \frac{\mu + L}{4}\|x_i - x_i^*\|_2^2$.

## Source & Attribution

- **Title**: Gradient Descent Is Optimal Under Lower Restricted Secant Inequality And Upper Error
  Bound
- **Authors**: Charles Guille-Escuret, Adam Ibrahim, Baptiste Goujaud, and Ioannis Mitliagkas
- **Copyright**: Copyright © 2022 Charles Guille-Escuret, Adam Ibrahim, Baptiste Goujaud, and
  Ioannis Mitliagkas (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2203.00342 (`arXiv:2203.00342v3`, staged NeurIPS 2022 camera-ready
  source; published in *Advances in Neural Information Processing Systems* 35 (2022),
  pp. 24893–24904)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind (see Section 5 of `CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2203_00342.lean` and
  `Papers/arxiv_2203_00342/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source paper by translating and formalizing
  its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, lemmas, theorems, corollaries, and formal geometric
claims in Sections 1, 2, 4, and 5 and Appendices B and C of `arXiv:2203.00342` are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero external megatheorem axioms, and zero open-conjecture hypotheses:

- **Formalized in full**:
  - Section 1 (`sections/introduction.tex`): ambient differentiable function class $\mathcal{F}$
    with nonempty convex global minimizer sets $X_f^*$, metric projections $x_f^*$, constant-step
    gradient descent, and history-dependent deterministic first-order algorithms $\mathcal{A}$.
  - Section 2 (`sections/RSI_EB.tex`): definitions of $\mathrm{RSI}^-(\mu)$ and $\mathrm{EB}^+(L)$,
    quadratic growth $f(x) - f^* \ge \frac{\mu}{2}\|x - x^*\|_2^2$, explicit smooth non-convex
    members of $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$, implications from $\mu$-strong
    convexity and $L$-smoothness together with all four strict parameter-shifted non-implications, linear convergence of constant-step and two-phase gradient descent
    (, `\eqref{prop:eq1}`, `\eqref{prop:eq2}`), and the classical
    $(1 - \frac{2\mu}{\mu + L})^{2i}$ gradient descent rate under strong convexity and smoothness.
  - Section 4 & Appendix B (`sections/interpolation.tex`, `sections/proof_interpolation.tex`):
    metric-projection variational inequalities, radial cosine bump $\lambda_{\epsilon,\beta}$ and localized
    perturbation $f_{\epsilon,\beta}$, necessary and sufficient gradient interpolation conditions, sufficient joint value-and-gradient interpolation conditions, and fixed-$X^*$ pointwise independence together with counterexamples to
    unanchored independence (, documented in `## Formalization Notes`).
  - Section 5 & Appendix C (`sections/lower_bound.tex`, `sections/proof_lower_bound.tex`):
    coherent recursive construction of the adversarial nested-sphere tower (
    and ), matching worst-case convergence lower bounds for all
    deterministic first-order algorithms (, `\eqref{eq:th1}`,
    `\eqref{eq:th2}`), exact minimax optimality of constant-step and two-phase gradient descent
    (`\eqref{eq:rem1}`, `\eqref{eq:rem2}`), unboundedness of initial-gradient-normalized error over
    general smooth convex objectives, constant-factor step-compensation identities, and the
    complete one-step minimax disk/ball geometry across the threshold $L / \mu = \sqrt{2}$.
- **Non-theorem empirical / narrative sections**:
  - Section 3 (`sections/related_work.tex`) and Section 6 (`sections/conclusion.tex`) are
    qualitative literature and concluding discussions containing no formal statements.
  - Section 5.2 (PEPit numerical parameter sweep of Heavy Ball on $\mathrm{RSI}^-(0.1) \cap
    \mathrm{EB}^+(1.0)$) and Appendix A (`sections/experiment_RSI_EB.tex`, empirical ResNet18
    training runs on CIFAR10) are numerical experiments without formal theorems; Polyak's Heavy
    Ball recurrence and its zero-momentum reduction to gradient descent are formalized in
    `Papers/arxiv_2203_00342/Algorithms.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Appendix B.1 (`proof_interpolation.tex`) | `Papers/arxiv_2203_00342/Projections.lean` | `Papers.arxiv_2203_00342.IsOrthogonalProjOn`, `Papers.arxiv_2203_00342.IsOrthogonalProjOn.inner_sub_nonneg`, `Papers.arxiv_2203_00342.IsOrthogonalProjOn.norm_sub_sub_le_two_mul_norm`, `Papers.arxiv_2203_00342.hasGradientAt_const_mul_norm_sub_hilbertProjection_sq` |
| Section 1 (`introduction.tex`) & Section 2 (`RSI_EB.tex`) | `Papers/arxiv_2203_00342/Defs.lean` | `Papers.arxiv_2203_00342.globalMinSet`, `Papers.arxiv_2203_00342.convexMinClass`, `Papers.arxiv_2203_00342.projGlobalMin`, `Papers.arxiv_2203_00342.lowerRSI`, `Papers.arxiv_2203_00342.upperEB`, `Papers.arxiv_2203_00342.half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_lowerRSI`, `Papers.arxiv_2203_00342.le_of_mem_lowerRSI_inter_upperEB_of_ne_univ` |
| Sections 1, 2, 4 & 5.2 | `Papers/arxiv_2203_00342/Algorithms.lean` | `Papers.arxiv_2203_00342.FirstOrderAlg`, `Papers.arxiv_2203_00342.firstOrderOrbit`, `Papers.arxiv_2203_00342.firstOrderOracleOrbit`, `Papers.arxiv_2203_00342.firstOrderOrbit_eq_oracleOrbit_of_interp`, `Papers.arxiv_2203_00342.gradDescentAlg`, `Papers.arxiv_2203_00342.varStepGradDescentAlg`, `Papers.arxiv_2203_00342.twoPhaseStep`, `Papers.arxiv_2203_00342.heavyBallAlg`, `Papers.arxiv_2203_00342.heavyBallAlg_zero_momentum` |
| Section 2 (`RSI_EB.tex`, ) | `Papers/arxiv_2203_00342/Separations.lean` | `Papers.arxiv_2203_00342.realNonconvexRSIWitness`, `Papers.arxiv_2203_00342.euclideanNonconvexRSIWitness`, `Papers.arxiv_2203_00342.exists_mem_lowerRSI_and_not_convexOn`, `Papers.arxiv_2203_00342.mem_upperEB_of_hasLipschitzGrad`, `Papers.arxiv_2203_00342.mem_lowerRSI_of_strongConvexOn`, `Papers.arxiv_2203_00342.lowerRSI_neither_stronger_nor_weaker_strongConvexOn`, `Papers.arxiv_2203_00342.upperEB_neither_stronger_nor_weaker_hasLipschitzGrad` |
| Section 2 (`RSI_EB.tex`, ) | `Papers/arxiv_2203_00342/Convergence.lean` | `Papers.arxiv_2203_00342.half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_globalMinSet`, `Papers.arxiv_2203_00342.norm_gradDescentIter_sub_projGlobalMin_sq_le`, `Papers.arxiv_2203_00342.norm_twoPhaseGradDescent_sub_projGlobalMin_sq_le`, `Papers.arxiv_2203_00342.norm_gradDescentIter_sub_projGlobalMin_sq_le_of_strongConvexOn`, `Papers.arxiv_2203_00342.adversarialSphereRadius` |
| Section 4 & Appendix B (`interpolation.tex`, `proof_interpolation.tex`) | `Papers/arxiv_2203_00342/Perturbation.lean` | `Papers.arxiv_2203_00342.interpBump`, `Papers.arxiv_2203_00342.interpFun`, `Papers.arxiv_2203_00342.interpFun_piecewise`, `Papers.arxiv_2203_00342.differentiable_interpFun`, `Papers.arxiv_2203_00342.gradient_interpFun_apply_center` |
| Section 4 (`interpolation.tex`, , ) | `Papers/arxiv_2203_00342/Interpolation.lean` | `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_with_globalMinSet`, `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_eq_iff`, `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq`, `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_singleton_min` |
| Section 4 (`interpolation.tex`, ) | `Papers/arxiv_2203_00342/Independence.lean` | `Papers.arxiv_2203_00342.exists_two_points_singleton_interp_not_joint_interp`, `Papers.arxiv_2203_00342.exists_two_points_singleton_val_interp_not_joint_interp`, `Papers.arxiv_2203_00342.fixed_minSet_grad_interp_iff_forall_singleton`, `Papers.arxiv_2203_00342.fixed_minSet_val_grad_interp_iff_forall_singleton` |
| Section 5 (`lower_bound.tex`, ) & Appendix C (`proof_lower_bound.tex`) | `Papers/arxiv_2203_00342/AdversarialTower.lean` | `Papers.arxiv_2203_00342.exists_adversarial_sphere_seq`, `Papers.arxiv_2203_00342.exists_simultaneous_adversarial_objective` |
| Section 5 (`lower_bound.tex`, , `\eqref{eq:rem1}`, `\eqref{eq:rem2}`) | `Papers/arxiv_2203_00342/LowerBound.lean` | `Papers.arxiv_2203_00342.exists_lower_bound_dist_sq`, `Papers.arxiv_2203_00342.exists_lower_bound_grad_norm_sq`, `Papers.arxiv_2203_00342.lower_bound_lowerRSI_inter_upperEB`, `Papers.arxiv_2203_00342.isLeast_achievableDistRates`, `Papers.arxiv_2203_00342.sInf_achievableDistRates`, `Papers.arxiv_2203_00342.isLeast_achievableGradNormRates`, `Papers.arxiv_2203_00342.sInf_achievableGradNormRates` |
| Section 5.1 Discussion (`lower_bound.tex`, ) | `Papers/arxiv_2203_00342/StepCompensation.lean` | `Papers.arxiv_2203_00342.exists_convex_smooth_grad_ratio_gt`, `Papers.arxiv_2203_00342.div_twoPhase_rate_bound_eq`, `Papers.arxiv_2203_00342.one_lt_two_mul_one_sub_div_sq_iff`, `Papers.arxiv_2203_00342.rpow_one_sub_div_sq_add_one_eq_half_iff` |
| Section 5.1 Discussion & Figure 1 (`lower_bound.tex`, ) | `Papers/arxiv_2203_00342/Geometry.lean` | `Papers.arxiv_2203_00342.rsiDisk`, `Papers.arxiv_2203_00342.ebBall`, `Papers.arxiv_2203_00342.feasibleMinSet`, `Papers.arxiv_2203_00342.oneStepWorstRatio_gdStep`, `Papers.arxiv_2203_00342.lt_oneStepWorstRatio_of_ne_gdStep`, `Papers.arxiv_2203_00342.oneStepWorstDist_halfInvStep_of_sqrt_two_le`, `Papers.arxiv_2203_00342.div_halfInvStep_oneStepWorstDist_eq`, `Papers.arxiv_2203_00342.oneStepWorstDist_gdStep_of_le_sqrt_two`, `Papers.arxiv_2203_00342.gdStep_unique_min_ratio_and_dist_of_le_sqrt_two` |
| Umbrella re-export | `Papers/arxiv_2203_00342.lean` | Re-exports all 12 submodules above |
