# Modelling Host Population Support for Combat Adversaries (`arXiv:2208.14823v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the differential-equation models and semi-analytic theory of host
population support and combatant contribution in adversarial Lanchester dynamics from
`arXiv:2208.14823v1`.

## Source & Attribution

- **Title**: Modelling host population support for combat adversaries
- **Authors**: Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and Alexander Kalloniatis
- **Copyright**: Copyright © 2022 Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and
  Alexander Kalloniatis (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2208.14823 (`arXiv:2208.14823v1`, submitted 2022-08-31;
  staged in `pre_review_version.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/ ; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original source paper is provided "as-is" and without
  warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2208_14823/` (and
  `Papers/arxiv_2208_14823.lean`), together with `README.md`, are an AI-generated
  formalization adapted from the preprint `arXiv:2208.14823v1`, translating its mathematical
  definitions, differential equations, derivations, and analytical approximations into machine-checked
  Lean 4 theorems. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Formalization Notes

1. **Lower Endpoint of the Linearised Negative-Discriminant Condition (`pre_review_version.tex:588-592`, , `arXiv:2208.14823v1`)** *(Case 1: counterexample + sharp repair + full downstream proofs)*:
   For the linearised second-order ODE $\ddot{\alpha} + (k_B^T + 1)\dot{\alpha} + (k_B^T + k_R^C \Gamma_0)\alpha = k_B^T(g_0 - k_R^C t) - k_R^C$ (Eq. (27), ), the characteristic discriminant is $\Delta = (k_B^T + 1)^2 - 4(k_B^T + k_R^C \Gamma_0) = (k_B^T - 1)^2 - 4 k_R^C \Gamma_0$. Eq. (28) writes the negative-discriminant condition $\Delta < 0$ as the one-sided inequality $k_B^T < 1 + 2\sqrt{k_R^C \Gamma_0}$, whereas for $k_R^C \Gamma_0 \ge 0$ the exact condition is the symmetric open interval $1 - 2\sqrt{k_R^C \Gamma_0} < k_B^T < 1 + 2\sqrt{k_R^C \Gamma_0}$. When $k_R^C \Gamma_0 \ge 1/4$ (including the plotted parameter regimes of Figures 8 and 9 where $\Gamma_0 = 20$ and $k_R^C \ge 0.2$), $1 - 2\sqrt{k_R^C \Gamma_0} \le 0$ so every $k_B^T > 0$ satisfies the lower bound automatically; when $0 < k_R^C \Gamma_0 < 1/4$, the lower bound is strictly positive and every $k_B^T \in (0, 1 - 2\sqrt{k_R^C \Gamma_0}]$ satisfies $k_B^T < 1 + 2\sqrt{k_R^C \Gamma_0}$ with $\Delta \ge 0$ (non-oscillatory real exponential transients).
   - **Disproof and positive-parameter witnesses**: `Papers.arxiv_2208_14823.not_oneSided_oscillation_bound`, `Papers.arxiv_2208_14823.exists_pos_overdamped_of_lt_quarter`, `Papers.arxiv_2208_14823.counterexample_oneSided_oscillation_bound` (at $k_B^T = 1/5$, $k_R^C = 1/100$, $\Gamma_0 = 9$, giving $\Delta = 7/25 > 0$), and the forced initial-value witness `Papers.arxiv_2208_14823.counterexample_forced_ivp_overdamped`.
   - **Sharp repaired characterizations**: `Papers.arxiv_2208_14823.linearDiscriminant_neg_iff` (exact two-sided equivalence) and `Papers.arxiv_2208_14823.linearDiscriminant_neg_iff_of_quarter_le` (exact one-sided equivalence under $1/4 \le k_R^C \Gamma_0$ and $0 < k_B^T$).

2. **Qualitative Remarks on Smooth Regularization & Oscillation Count Scaling (`pre_review_version.tex:245, 613`, `arXiv:2208.14823v1`)**:
   - In Section 2 (`pre_review_version.tex:245`), the smooth Heaviside function $\Theta(x) = \frac{1}{2}\{\tanh[\alpha(x - 4/\alpha)] + 1\}$ ($\alpha = 10^6$) satisfies $\Theta(0) = \frac{1}{2}(\tanh(-4) + 1) > 0$ (`Papers.arxiv_2208_14823.smoothHeaviside_zero_pos`), so $\dot{B}(0) < 0$ when $B = 0$ and $R, g > 0$ (`Papers.arxiv_2208_14823.supporterBDot_at_zero_neg`), whereas the Green sub-populations $g, \gamma, \Gamma$ remain strictly positive automatically (`IsSupporterSolOn.g_pos`, `gammaSmall_pos`, `Gamma_pos`). As $\alpha \to \infty$, $\Theta_\alpha(x) \to 1$ exponentially fast for $x > 0$ (`one_sub_smoothHeaviside_le`, `tendsto_smoothHeaviside_atTop_scale`), justifying the $\Theta = 1$ reduction in Section 3.
   - In Section 3.4 (`pre_review_version.tex:613`, , Eq. (30)), the closed-form linearised oscillation count $N$ scales as $1/\sqrt{k_R^C}$ at $k_B^T = 1$ (`linearOscCount_at_one_eq_inv_sqrt`), decreases strictly with $k_R^C$ on $(k_B^T - 1)^2 \le 2 k_R^C \Gamma_0$ (`strictAntiOn_linearOscCount_kCR`), and increases strictly with $k_R^C$ on the narrow boundary strip $2 k_R^C \Gamma_0 < (k_B^T - 1)^2 < 4 k_R^C \Gamma_0$ (`strictMonoOn_linearOscCount_kCR_of_gt`). With respect to $k_B^T$, $N$ is symmetric around its unique maximum at $k_B^T = 1$ (`linearOscCount_symm_kTB`, `linearOscCount_le_at_one`), increasing as $k_B^T$ decreases from $1 + 2\sqrt{k_R^C \Gamma_0}$ down to $1$ (`strictAntiOn_linearOscCount_kTB_ge_one`) and decreasing as $k_B^T$ drops further below $1$ (`strictMonoOn_linearOscCount_kTB_le_one`), although in Figure 9's large-$\Gamma_0$ window ($4 k_R^C \Gamma_0 \ge 72 \gg (k_B^T - 1)^2$ for $k_B^T \in (0, 1)$) the linear contours appear nearly vertical in $k_B^T$.

## Mathematical Scope

All Lean declarations in `Papers.arxiv_2208_14823` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero
open-conjecture hypotheses.

### Formalized Analytical Content

1. **Section 2 — Five-Dimensional Nonlinear Models (`Papers/arxiv_2208_14823/Defs.lean`)**:
   - Smooth Heaviside regularization $\Theta_\alpha(x) = \frac{1}{2}\{\tanh[\alpha(x - 4/\alpha)] + 1\}$
     (with default scale $\alpha = 10^6$), strict bounds in $(0, 1)$, midpoint value $1/2$ at
     $4/\alpha$, $C^\infty$ smoothness, derivative, strict monotonicity, $\pm\infty$ limits, and
     exponential convergence $\Theta_\alpha(x) \to 1$ as $\alpha \to \infty$ for $x > 0$
     (`one_sub_smoothHeaviside_le`, `tendsto_smoothHeaviside_atTop_scale`).
   - Dimensionless support modulation $f(x, y) = x / (y + 1)$, positivity, monotonicity in the
     supporting population, antitonicity in the detracting population, and smoothness on $y \neq -1$.
   - **Model I (Green supporters, Eqs. (4)–(6))**: 5D vector field `supporterField` on
     `EuclideanSpace ℝ (Fin 5)`, open domain $g > -1 \land \gamma > -1$, $C^\infty$ regularity,
     local smooth flows, exact conservation of total Green population $g + \gamma + \Gamma$,
     automatic positivity propagation for $g, \gamma, \Gamma$ (`IsSupporterSolOn.g_pos`,
     `gammaSmall_pos`, `Gamma_pos`), monotonic attrition of $B$ and $R$, carrying-capacity
     growth/rescission sign criteria, and symmetric diagonal invariance ($B = R, g = \gamma$) under
     equal parameters and initial data (`IsSupporterSolOn.symm_eq_of_pos_zero`).
   - **Model II (Green contributors, Eqs. (7)–(8))**: 5D vector field `contributorField` on all of
     `EuclideanSpace ℝ (Fin 5)`, global $C^\infty$ regularity, local smooth flows, exact total
     Green depletion $\dot{G} = -k_B^T \gamma \Theta(\gamma) - k_R^T g \Theta(g)$, total combined
     population attrition $\frac{d}{dt}(B + R + G) = -R\Theta(B) - B\Theta(R)$, and symmetric
     diagonal invariance.
   - Concrete local smooth flow witnesses at the Figure 2 (`(2, 1, 1, 1, 3)` and
     `(1.5, 1.5, 1, 2, 3)`) and Figure 3 (`(20, 20, 10, 10, 10)`) initial conditions, plus global
     equilibrium solutions.

2. **Section 3.2 — Symmetric Supporter Analytic Theory (`Papers/arxiv_2208_14823/SupporterAnalysis.lean`)**:
   - Reduced 2D autonomous ODE system $\dot{B} = -k_R^L \frac{g}{1+g} B$,
     $\dot{g} = g(G_0 - 2g)B(1 - B/k_R^C)$ (Eq. (9)), algebraic reduction from the symmetric 5D
     diagonal (`isSymmSupporterSolOn_of_symm_diag`), positive box invariance on
     $(0, B_0] \times (0, G_0/2)$, and global forward existence and uniqueness on $[0, \infty)$ via
     compact trapping.
   - Phase-plane differential ratio $\frac{dB}{dg}$ (`symmSupporter_deriv_B_div_deriv_g`),
     conserved first integral (Eq. (10)), and explicit phase-space curve
     $g(B) = (G_0 h(B) - 1)/(1 + 2h(B))$ (Eq. (11)), with global minimum of $h(B)$ and $g(B)$ at
     $B = k_R^C$.
   - Threshold scale $\rho(k_R^L) = \frac{k_R^L}{G_0 + 2}\ln\frac{G_0(1+g_0)}{G_0 - 2g_0}$ and
     carrying-capacity threshold $B_0 + \rho - \sqrt{\rho(\rho + 2B_0)}$ (Eqs. (12)–(13)).
   - Complete asymptotic dichotomy: exponential force extinction $B(t) \to 0$ when $B_0 \le k_R^C$
     or when $k_R^C < B_0$ lies strictly above `supporterCapThreshold`, versus Green support
     depletion $g(t) \to 0$ and positive force survival $B(t) \to B_* \ge k_R^C > 0$ when
     $k_R^C \le \text{supporterCapThreshold}$, yielding both the conditional and unconditional
     necessary and sufficient characterizations
     (`symmSupporter_tendsto_zero_iff_of_kCR_lt_B_zero`, `symmSupporter_tendsto_zero_iff`),
     instantiated at the Figure 5 initial conditions ($B_0 = 3/2, g_0 = 1, G_0 = 5$).
   - Binomial asymptotic approximation (Eq. (14)) with explicit non-asymptotic remainder bound
     $\le B_0^3 / (2\rho^2)$, `=O[atTop]` bound $O(B_0^3 / (k_R^L)^2)$ as $k_R^L \to \infty$, and
     leading-order extinction sufficiency (`symmSupporter_extinction_of_leading_le_kCR`).

3. **Section 3.4 — Symmetric Contributor Analytic Reduction (`Papers/arxiv_2208_14823/ContributorReduction.lean`)**:
   - Reduced 3D symmetric contributor ODE system (Eq. (15)), algebraic reduction from the symmetric
     5D diagonal (`isSymmContributorSolOn_of_symm_diag`, `isSymmContributorSolOn_Ioi_of_sharp`),
     quantitative sharp-Heaviside residual bound (`abs_contributorBDot_sub_symm_le`), and exact
     coordinate shift $B(t) = k_R^C + \epsilon(t)$ (Eq. (16)) isolating the quadratic $O(\epsilon^2)$
     terms.
   - Small-oscillation ODE system (Eq. (17)), sign equivalence between $\dot{\Gamma}$ and
     $\epsilon$, positivity propagation for both $\Gamma$ and $g$ (`Gamma_pos`, `g_pos`), linear
     combination balance $\epsilon + g + \Gamma/2$ (Eq. (18)), and natural oscillation timescale
     $t_f = \frac{1}{k_R^C}(g_0 + \Gamma_0/2)$ (Eq. (19)).
   - Closed-form exponential representation for $\Gamma(t)$ in terms of $\epsilon$ (Eq. (20)),
     integrating-factor identity for $g(t)e^{k_B^T t}$ (Eq. (21)), and second-order / first-integrated
     equations for $\epsilon$ (Eq. (22)).
   - Bidirectional equivalence between small-oscillation solutions $(\epsilon, g, \Gamma)$ with
     $\epsilon(0) = 0$ and $C^2$ solutions $\alpha(t) = \int_0^t \epsilon(\tau)\,d\tau$ (Eq. (23))
     of the exact second-order integro-differential equation (Eq. (24), ),
     together with exact approximation residuals to the forced autonomous ODE
     (`IsForcedAutonomousSolOn`, Eq. (25), ) and, via the first-order
     exponential expansion (Eq. (26)), to the linearised second-order ODE (`IsLinearisedAlphaSolOn`,
     `IsLinearisedAlphaSol`, Eq. (27), ), plus local Picard–Lindelöf and global
     closed-form existence witnesses (`exists_local_symmContributor_fig_witness`).

4. **Section 3.4 — Linearised Oscillation Theory (`Papers/arxiv_2208_14823/LinearOscillation.lean`)**:
   - Complete three-regime classification (underdamped, critically damped, overdamped) of global
     $C^2$ solutions to `IsLinearisedAlphaSol` (Eq. (27), ), affine particular
     solution `linearParticularSol`, unique closed-form solution `linearAlphaIVPSol` to the
     initial-value problem $\alpha(0) = \dot{\alpha}(0) = 0$, and homogeneous oscillation of the
     linearised velocity deviation $\dot{\alpha}(t)$ around `linearParticularSlope`
     (`deriv_linearAlphaIVPSol_sub_slope_homSol`,
     `exists_deriv_linearAlphaIVPSol_eq_slope_of_underdamped`).
   - Exact negative-discriminant oscillation criterion
     $1 - 2\sqrt{k_R^C \Gamma_0} < k_B^T < 1 + 2\sqrt{k_R^C \Gamma_0}$ (for Eq. (28),
     ), specialization to the paper's one-sided inequality when
     $k_R^C \Gamma_0 \ge 1/4$ (see `## Formalization Notes` above), Sturm–Picone half-period
     zero-crossing theorem in the underdamped regime, and at-most-one-zero theorem for nontrivial
     homogeneous solutions when $\Delta \ge 0$.
   - Oscillation period $T = 4\pi / \sqrt{|(k_B^T - 1)^2 - 4k_R^C \Gamma_0|}$ (Eq. (29),
     ) and approximate oscillation count $N = t_f / T$
     (`oscTimescale / linearOscPeriod`, Eq. (30), ), comparative statics in
     $k_B^T$ and $k_R^C$ (`strictAntiOn_linearOscCount_kCR`,
     `strictMonoOn_linearOscCount_kCR_of_gt`), vanishing limit as $k_R^C \to \infty$, and exact
     evaluation at the Figure 8 / Figure 9 benchmark parameters
     ($B_0 = 1, g_0 = 3, \Gamma_0 = 20, k_B^T = k_R^C = 1$).

### Numerical Sweeps & Qualitative Discussion Outside Analytical Scope

Sections 3.1 and 3.3 report finite-time ($t = 50$)
numerical parameter-sweep heatmaps (Figures 4, 6, and 7), and Section 4 gives
qualitative counter-insurgency interpretations. Those empirical numerical plots are not standalone
analytical theorems; the differential equations they integrate and concrete local/global trajectory
witnesses at their plotted parameter regimes are formalized in `Defs.lean`,
`SupporterAnalysis.lean`, `ContributorReduction.lean`, and `LinearOscillation.lean`.

## Section-to-Module Mapping

| Paper section | Source labels (`pre_review_version.tex`) | Lean module |
| :--- | :--- | :--- |
| Section 2.1: Model I (Green supporters) | `suppintro`, `Lanchester1`, `Greenpop1`, `fig:fig_case1` | `Papers/arxiv_2208_14823/Defs.lean` |
| Section 2.2: Model II (Green contributors) | `contribintro`, `Lanchester2`, `Greenpop2`, `fig:fig_case2` | `Papers/arxiv_2208_14823/Defs.lean` |
| Section 3.2: Supporting case: analytic considerations | `modIanalyt`, `sys1`, `Bofg`, `gofB`, `k1andk3`, `fig:comparwitk1andk3`, `carcapreq` | `Papers/arxiv_2208_14823/SupporterAnalysis.lean` |
| Section 3.4: Contributing case: analytic reduction | `SEC4-2`, `simplify1`, `small1`, `simplify2`, `suggestive`, `final_timescale`, `workings1`, `workings2`, `workings3`, `alphtraj`, `alphtraj15`, `alphatraj2` | `Papers/arxiv_2208_14823/ContributorReduction.lean` |
| Section 3.4: Linearised oscillator & oscillation count | `alphatraj2`, `alpha_oscil`, `alpha_osc_freq`, `final_timescale`, `number_osc`, `fig:spiral`, `fig:notagree` | `Papers/arxiv_2208_14823/LinearOscillation.lean` |
| Root umbrella export | All analytical sections | `Papers/arxiv_2208_14823.lean` |
