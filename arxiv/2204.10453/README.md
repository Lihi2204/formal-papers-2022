# Fixed-Time Parameter Adaptation for Safe Control Synthesis (`arXiv:2204.10453v2`)

Lean 4 formalization of Mitchell Black, Ehsan Arabi, and Dimitra Panagou, *Fixed-Time Parameter
Adaptation for Safe Control Synthesis*, `arXiv:2204.10453v2` (updated 2023-08-01; originally
submitted 2022-04-21), inside `namespace Papers.arxiv_2204_10453` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document mathematical adjustments, clarifications, and counterexamples relative to
the compiled source of Mitchell Black, Ehsan Arabi, and Dimitra Panagou, *Fixed-Time Parameter
Adaptation for Safe Control Synthesis*, `arXiv:2204.10453v2` (`root_colorless.tex`), together with
the corresponding witnesses and amended theorems formalized in `namespace Papers.arxiv_2204_10453`
under standard Lean axioms. All section, equation, lemma, theorem, and corollary numbers below
follow the compiled `v2` manuscript unless explicitly noted as `v1`-only.

1. **Nagumo's controlled invariance lemma: boundary regularity and static vs. time-varying
   formulation (Section 2, Lemma 1 and Eqs. (4)–(5))**:
   In `v2`, Lemma 1 states Nagumo's condition for the time-varying shrunken safe set
   $S = \{x \in \mathbb{R}^n : h(x) \ge m(\boldsymbol{\vartheta})\}$ with the $-\dot{m}(\boldsymbol{\vartheta})$
   term, and the paragraph immediately preceding Lemma 1 explicitly assumes
   $\frac{\partial h}{\partial \boldsymbol{x}} \ne 0$ for all $\boldsymbol{x} \in \partial S$.
   In the formalization:
   - `nagumo_controlled_forward_invariance_only_if` and `nagumo_controlled_forward_invariance_iff`
     (`Preliminaries.lean`) formalize the necessity and equivalence for the static specialization
     $m = 0$ (`safeSet h`), making $C^1$ regularity, $\mathrm{d}h(x) \ne 0$ on $\{h = 0\}$, and
     global Lipschitz uniqueness explicit; `nagumo_sufficiency_counterexample` demonstrates that
     sufficiency fails without the boundary regularity condition (e.g., $h(x) = x_0^3$ on
     $\mathbb{R}$ under $\dot{x} = -1$).
   - Forward invariance of the time-varying `shrunkenSafeSet` incorporating the $-\dot{m}(\boldsymbol{\vartheta})$
     margin derivative (Eqs. (4)–(5)) is formalized at the trajectory level in
     `raCBF_trajectory_safeSet` (`AdaptiveSafety.lean`).

2. **Admissible-set membership in Eq. (2) and Theorem 2 (Section 2, Eq. (2); Section 3, Theorem 2)**:
   When $\Delta(x)$ has a nontrivial nullspace, convergence of the rowspace error
   $\tilde{\theta}_R(t) \to 0$ implies $\tilde{\theta}(t) \in \mathcal{N}(\Delta(x(t)))$, i.e.,
   $\hat{\theta}(t) \in \theta^* + \mathcal{N}(\Delta(x(t)))$, so
   $\Delta(x(t))\hat{\theta}(t) = \Delta(x(t))\theta^*$. However, membership in
   $\Omega(x(t), \theta^*) = \{\theta \in \Theta : \Delta(x(t))\theta = \Delta(x(t))\theta^*\}$
   additionally requires $\hat{\theta}(t) \in \Theta$. Even when $\Theta \subset \mathbb{R}^2$ is a
   compact convex polytope (such as the $\ell_1$-diamond $\{|\theta_1| + |\theta_2| \le 1\}$) and
   both $\theta^* \in \Theta$ and $\hat{\theta}(0) \in \Theta$, the invariant nullspace component
   can carry the adaptation trajectory $\hat{\theta}(t)$ outside $\Theta$.
   - *Counterexamples*: `exists_mem_paramCoset_not_mem_omegaSet` (`Preliminaries.lean`),
     `fxt_adaptation_omegaSet_counterexample` (`AdaptationBounds.lean`), and the global $C^1$
     inside-polytope trajectory `fxt_adaptation_omegaSet_inside_init_counterexample`
     (`SafetyCounterexamples.lean`).
   - *Amended theorems*: `fxt_parameter_adaptation` and `fxt_parameter_adaptation_global`
     (`AdaptationBounds.lean`), proving fixed-time convergence to the disturbance-equivalent affine
     coset $\theta^* + \mathcal{N}(\Delta(x(t)))$ unconditionally and to $\Omega(x(t), \theta^*)$
     whenever $\mathcal{N}(\Delta(x(0))) = \{0\}$ (with $\theta^* \in \Theta$) or
     $\hat{\theta}(t) \in \Theta$.

3. **Gain eigenvalue in $k_V$ for Theorem 2 (Section 3, Eq. (13))**:
   On the rowspace $R = \mathrm{row}(\Delta(x(0)))$, the quadratic form
   $V(\tilde{\theta}_R) = \frac{1}{2}\tilde{\theta}_R^\top (P_R \Gamma P_R|_R)^{-1}\tilde{\theta}_R$
   satisfies $\frac{1}{2\lambda_{\max}(\Gamma)}\|\tilde{\theta}_R\|^2 \le V(\tilde{\theta}_R) \le
   \frac{1}{2\lambda_{\min}(\Gamma)}\|\tilde{\theta}_R\|^2$. Consequently, lower-bounding
   $\|M(t)\tilde{\theta}_R\| \ge \underline{\sigma}(M(t))\|\tilde{\theta}_R\|$ in terms of
   $\sqrt{V(\tilde{\theta}_R)}$ requires $k_V = \underline{\sigma}(M)\sqrt{2\lambda_{\min}(\Gamma)}$
   rather than $\underline{\sigma}(M)\sqrt{2\lambda_{\max}(\Gamma)}$ as printed in Eq. (13). On
   anisotropic gains such as $\Gamma = \mathrm{diag}(1, 100)$, the $\lambda_{\max}(\Gamma)$
   expression underestimates the true settling time.
   - *Counterexample*: `fxt_adaptation_lambdaMax_counterexample` (`AdaptationBounds.lean`).
   - *Amended declarations*: `fxtKV` (`Adaptation.lean`), `fxt_parameter_adaptation`, and
     `fxt_parameter_adaptation_global` (`AdaptationBounds.lean`).

4. **Interchanged bi-power constants $c_1, c_2$ and circular $\boldsymbol{\eta}(0)$ in Corollary 1
   (Section 3, Eqs. (17)–(19); Section 4, Eq. (30))**:
   - *Swapped ratios*: Integrating $\dot{V} \le -c_1 V^{1+1/\mu} - c_2 V^{1-1/\mu}$ via the
     substitution $w = \sqrt{c_1 / c_2}\,V^{1/\mu}$ yields
     $V(t) \le \bigl(\sqrt{c_2 / c_1}\tan(\max\{\arctan(\sqrt{c_1 / c_2}\,V_0^{1/\mu}) -
     \frac{\sqrt{c_1 c_2}}{\mu}t, 0\})\bigr)^\mu$. In Eqs. (17)–(19) and Eq. (30), the factors
     $\sqrt{c_1 / c_2}$ and $\sqrt{c_2 / c_1}$ are swapped, causing the stated bound to reach $0$
     strictly before the true adaptation error vanishes whenever $c_1 > c_2$.
   - *Circular initial energy*: Eq. (19) defines $\Xi$ in terms of
     $\frac{1}{2}\boldsymbol{\eta}(0)^\top \Gamma^{-1}\boldsymbol{\eta}(0)$, whereas $\eta(0)$ is
     itself defined in terms of $\Xi$ in Eq. (17). The formalization breaks this circularity by
     evaluating the initial energy bound at the known admissible-set diameter
     $\vartheta = \mathrm{paramSetDiam}\;\Theta$ in `cor1InitEnergy` (`AdaptationBounds.lean`),
     which upper-bounds $V(0)$ whenever $\theta^*, \hat{\theta}(0) \in \Theta$.
   - *Counterexamples*: `symm_bipower_swapped_constants_counterexample` (`FixedTimeStability.lean`),
     `cor1_swapped_constants_counterexample` (`AdaptationBounds.lean`), and the global $C^1$
     adaptation trajectory `cor1_swapped_constants_trajectory_counterexample`
     (`SafetyCounterexamples.lean`).
   - *Amended declarations*: `le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt`
     (`FixedTimeStability.lean`), `cor1InitEnergy`, `cor1Xi`, `cor1Eta`, `cor1EtaDot`,
     `hasDerivAt_cor1Eta`, and `supNorm_rowProj_paramError_le_cor1Eta` (`AdaptationBounds.lean`).

5. **Perturbed bi-power coefficients, $k_1$ denominator, and domain threshold in Theorem 3
   (Section 4, Lemma 2 and Eqs. (21)–(27))**:
   In the perturbed Lyapunov derivative analysis on $\{V > 1\}$:
   - (a) when $\|q\| > 2\Upsilon \ge 2\|\delta\|$, the upper triangle inequality is
     $\|q + \delta\| < \frac{3}{2}\|q\|$, giving $\|q + \delta\|^{-2/\mu} > (2/3)^{2/\mu}\|q\|^{-2/\mu}$
     in $\alpha_2$ (`robustAlpha2`) rather than $2^{2/\mu}\|q\|^{-2/\mu}$ as in Eq. (24);
   - (b) upper-bounding $\|q\| = \|M\tilde{\theta}_R\|$ in terms of $V(\tilde{\theta}_R)$ inside
     the positive perturbation term $\alpha_3 V$ (Eq. (25)) requires
     $\overline{k}_V = \sigma_{\max}(M)\sqrt{2\lambda_{\max}(\Gamma)}$ (`robustKVUpper`), whereas
     $\alpha_1, \alpha_2$ (Eqs. (23)–(24)) require
     $k_V = \underline{\sigma}(M)\sqrt{2\lambda_{\min}(\Gamma)}$ (`fxtKV`);
   - (c) in the formula for $k_1$ immediately following Eq. (22), the manuscript prints
     $k_1 = \sqrt{(4\alpha_1\alpha_2 - \alpha_3^2)/(4 c_1^2)}$ with $4 c_1^2$ in the denominator
     rather than $4\alpha_1^2$; `robustFxtsK1` (`FixedTimeStability.lean`, called with
     $\alpha_1, \alpha_2, \alpha_3$ in `RobustAdaptation.lean`) uses the consistent denominator
     $4\alpha_1^2$;
   - (d) in the large-perturbation regime $\Upsilon \ge Y$ (Eq. (21)), forward invariance of
     $\{V \le V_1^*\}$ requires $1 < V_1^{*1/\mu}$, i.e.,
     $1 < k\frac{\alpha_3 - \sqrt{\alpha_3^2 - 4\alpha_1\alpha_2}}{2\alpha_1}$; and
   - (e) for Lemma 2 (whose proof is omitted in `v2` for space), `perturbationProduct_ge`
     (`FixedTimeStability.lean`) proves the lower bound in arbitrary dimension without dividing by
     $\|\boldsymbol{y}\|$ (handling $\boldsymbol{y} = 0$ directly).
   - *Counterexamples*: `robust_alpha2_paper_counterexample`,
     `robust_fxt_lambdaMax_settling_counterexample` (`RobustAdaptation.lean`), and
     `perturbed_bipower_ge_not_invariant_of_le_one` (`FixedTimeStability.lean`).
   - *Amended theorems*: `robust_fxt_parameter_adaptation_lt`,
     `robust_fxt_parameter_adaptation_ge`, and the unconditional global convergence result
     `robust_fxt_parameter_adaptation_unconditional_global` (`RobustAdaptation.lean`), which proves
     global fixed-time convergence to $\{V \le 1\}$ for every $\Upsilon > 0$ without requiring an
     upper singular-value bound by using $\langle q, q + \delta\rangle > \frac{1}{2}\|q\|^2$
     directly on $\{V > 1\}$.

6. **Compensation sign, projection endpoint sign, and rank-deficient projection in Theorem 4
   (Section 4, Eqs. (28)–(32))**:
   - (a) Differentiating $h_r(x, \eta\mathbf{1}_p) = h(x) - \frac{1}{2}\mathrm{Tr}(\Gamma^{-1})\eta^2$
     gives $\dot{h}_r = L_f h(x) + L_g h(x) u + L_\Delta h(x)\theta^* -
     \mathrm{Tr}(\Gamma^{-1})\eta\dot{\eta}$; for a worst-case lower bound
     $\nu(\hat{\theta}) \le L_\Delta h(x)\theta^*$, guaranteeing $\dot{h}_r \ge -\alpha(h_r)$
     requires
     $L_f h(x) + L_g h(x)u \ge -\alpha(h_r) + \mathrm{Tr}(\Gamma^{-1})\eta\dot{\eta} - \nu(\hat{\theta})$
     (subtracting $\nu(\hat{\theta})$ in `raCBFMargin` rather than adding $+\nu(\hat{\theta})$ as
     in Eq. (28)).
   - (b) In Eq. (29), the displayed formula prints $\hat{\theta}_i - \eta$ in both arguments of
     $\min\{C_i\max\{\theta_{\min}, \hat{\theta}_i - \eta\}, C_i\min\{\hat{\theta}_i - \eta, \theta_{\max}\}\}$,
     whereas the proof below Eq. (32) defines the upper endpoint as
     $\bar{\zeta}_i = \min\{\theta_{\max}, \hat{\theta}_i + \eta\}$. `raCBFBoxProjectedNu`
     (`AdaptiveSafety.lean`) uses the intended $\hat{\theta}_i + \eta$ in the second argument.
   - (c) When $\Delta(x)$ is rank-deficient, Corollary 1 bounds the rowspace error
     $\|\tilde{\theta}_R\|_\infty \le \eta$ rather than the full error $\|\tilde{\theta}\|_\infty \le \eta$,
     so coordinatewise box projection around $\hat{\theta}_i \pm \eta$ in Eq. (29) can exceed
     $L_\Delta h(x)\theta^*$, whereas both the admissible-slice infimum `raCBFInfNu` and the
     rowspace bound `raCBFUnprojectedNu` remain valid for arbitrary rank (and
     `raCBFBoxProjectedNu` holds when $\mathcal{N}(\Delta(x(0))) = \{0\}$).
   - (d) Differentiability of $\eta(t)$ across the settling corner for $\mu > 2$ is established in
     `hasDerivAt_cor1Eta_of_two_lt` (`AdaptiveSafety.lean`), using the corrected Corollary 1
     envelope and derivative `cor1EtaDot` (repairing the swapped ratios and missing factor in
     Eq. (30)).
   - *Counterexamples*: `adaptive_safety_plus_nu_counterexample` and
     `raCBFBoxProjectedNu_rankDef_counterexample` (`SafetyCounterexamples.lean`).
   - *Amended theorems*: `adaptive_safety_forward_invariance`, `adaptive_safety_raCBFInfNu`,
     `adaptive_safety_raCBFUnprojectedNu`, and `adaptive_safety_raCBFBoxProjectedNu`
     (`AdaptiveSafety.lean`).

7. **Quadrotor rigid-body Coriolis entry (Section 5.2)**:
   In Section 5.2, `v2` cites Beard (2008, Ch. 3, Eqs. (16)–(19)) for the 6-DOF rigid-body quadrotor
   model (which was displayed explicitly in `v1` with a typo $q u - p w$ in the $\dot{w}$ entry).
   `quadDrift` (`Quadrotor.lean`) uses the skew-symmetric rigid-body Coriolis cross-product entry
   $q u - p v$ of $-(\boldsymbol{\omega} \times \boldsymbol{v}_q)$ from Beard (2008); at hover
   ($u = v = w = 0$), both expressions vanish.

8. **Supplementary `v1` items absent from `v2` (retained in the formalization)**:
   Several auxiliary results present in `arXiv:2204.10453v1` were removed or condensed in
   `arXiv:2204.10453v2` (`root_colorless.tex`) and are retained in the formalization for
   completeness:
   - *Perturbed bi-power integral lemma (`v1` Lemma 2, omitted from `v2`, where the proof of
     Theorem 3 cites Garg & Panagou 2021 directly)*: the `v1` statement $c_3 < 2\sqrt{c_1 c_2}$
     admitted $c_3 \le -2\sqrt{c_1 c_2}$ where $4 c_1 c_2 - c_3^2 \le 0$
     (`robustFxts_discriminant_neg_witness`). `FixedTimeStability.lean` proves both the exact
     arctangent bound for $|c_3| < 2\sqrt{c_1 c_2}$ (`robustFxtsIntegral_le_of_abs_lt`) and the
     uniform $\pi / (2\sqrt{c_1 c_2})$ bound for all $c_3 \le 0$
     (`robustFxtsIntegral_le_of_nonpos`), as well as the large-perturbation integral bound
     (`robustFxtsIntegral_le_of_ge`) used in `RobustAdaptation.lean`.
   - *Exponentially stabilizing adaptation (`v1` Theorem 2, commented out / absent from `v2`)*:
     under Assumption 1 alone, $\dot{\hat{\theta}} = \Gamma v$ need not stabilize $\tilde{\theta} = 0$
     ($M(t) = -1$ diverges in `es_adaptation_negative_matrix_counterexample`, and
     $M(t) = (1 + t)^{-2} > 0$ stalls away from $0$ in
     `es_adaptation_vanishing_matrix_counterexample`). `Adaptation.lean` proves the repaired
     theorems for uniformly coercive square $M(t)$ (`es_adaptation_of_uniform_coercive`) and the
     transposed law $\dot{\hat{\theta}} = \Gamma M(t)^\top v(t)$ with
     $\underline{\sigma}(M(t)) \ge \sigma > 0$ (`es_adaptation_transpose_of_minSingularValue`).
   - *State-predictor derivation and auxiliary definitions*: the full Section 3 state-predictor
     derivation (`Adaptation.lean`, `PerturbedRegression.lean`; the predictor equations themselves
     still appear in Section 5.2.1 of `v2`), finite-time stability definition
     (`FixedTimeStability.lean`), and identifiability/PE definitions (`Preliminaries.lean`) are
     likewise retained from `v1`.

## Source & Attribution

- **Title**: *Fixed-Time Parameter Adaptation for Safe Control Synthesis*
- **Author(s)**: Mitchell Black, Ehsan Arabi, Dimitra Panagou
- **Copyright**: Copyright © 2022–2023 Mitchell Black, Ehsan Arabi, Dimitra Panagou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10453 (`arXiv:2204.10453v2`, updated 2023-08-01); arXiv `math.OC`, `cs.SY`, `eess.SY`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, analytical case-study constructions, and
closed-loop instantiations in `arXiv:2204.10453v2` (together with supplementary `v1` material noted
above) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero external megatheorems and zero unproved conjecture hypotheses. Where compiled claims in
`arXiv:2204.10453v2` require mathematical corrections under the paper's standing assumptions, both
concrete counterexamples and the sharp amended theorems are proved; see `## Formalization Notes`
for details.

In Section 5 (*Numerical Case Studies*), the empirical simulation figure files (`*.eps`) are
non-theorem numerical trajectory plots; all underlying dynamical systems, full-rank and
rank-deficient regressors, singular-value bounds, control Lyapunov and barrier functions, quadratic
programs, wind-gust disturbance identities, and closed-loop joint instantiations of Theorems 2, 3,
and 4 and Corollary 1 on those benchmark systems are formalized in `CaseStudies.lean` and
`Quadrotor.lean`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2204_10453` and are exported by
`Papers/arxiv_2204_10453.lean`:

| Module | Source Coverage (`v2`, plus retained `v1` items) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_10453/Preliminaries.lean` | Section 2 (Notation, Eqs. (1)–(5), `Lemma 1`, `Definition 1`, `Problem 1`) and `v1` identifiability/PE definitions | `Euc`, `supNorm`, `lambdaMin`, `lambdaMax`, `nullSpace`, `rowSpace`, `rowProj`, `nullProj`, `minNonzeroSingularValue`, `maxSingularValue`, `subspaceEnergy`, `uncertainField`, `omegaSet`, `paramCoset`, `safeSet`, `nagumo_controlled_forward_invariance_only_if`, `nagumo_controlled_forward_invariance_iff`, `IsControlBarrierFunction`, `shrunkenBarrier`, `shrunkenSafeSet`, `IsRaCBFOn`, `IsShrunkenBoundaryViable`, `IsIdentifiableAt`, `IsUnidentifiableAt`, `IsPersistentlyExcited` |
| `Papers/arxiv_2204_10453/FixedTimeStability.lean` | Section 2 (`Definition 2`, `Theorem 1`, Eqs. (6)–(8)), Section 3 (`Corollary 1` comparison), Section 4 (`Lemma 2`, `Theorem 3` scalar entry), and `v1` perturbed bi-power integral lemma | `IsSettlingTimeFunction`, `IsGloballyFiniteTimeStable`, `IsFixedTimeStable`, `polyakovTimeBound`, `parsegovTimeBound`, `fxts_of_lyapunov_conditions`, `fxts_of_symm_lyapunov_conditions`, `robustFxtsIntegral`, `robustFxtsK1`, `robustFxtsK2`, `robustFxtsIntegral_le_of_abs_lt`, `robustFxtsIntegral_le_of_nonpos`, `robustFxtsIntegral_le_of_ge`, `le_one_of_perturbed_bipower_lt`, `le_one_of_perturbed_bipower_ge`, `perturbationProduct_ge` |
| `Papers/arxiv_2204_10453/Adaptation.lean` | Section 3 (`Assumptions 1–2`, `Remarks 1–2`, Eqs. (9)–(14)), Section 5.2.1 state-predictor dynamics, and `v1` exponentially stabilizing adaptation (`thm.es_adaptation`) | `IsFullRankRegression`, `es_adaptation_of_uniform_coercive`, `es_adaptation_transpose_of_minSingularValue`, `IsRankRelaxedRegression`, `rateMeasurementVec`, `isRankRelaxedRegression_rateMeasurements`, `predictorObsError`, `predictorAuxError`, `predictor_exact_regression`, `predictorFilter_eq_integral`, `minNonzeroSingularValue_predictorFilter_ge_of_const`, `fxtKV`, `fxtC1`, `fxtC2`, `fxtTimeBound`, `fxtUpdateLaw`, `continuous_fxtUpdateLaw` |
| `Papers/arxiv_2204_10453/AdaptationBounds.lean` | Section 3 (`Theorem 2`, `Remark 3`, `Corollary 1`, `Remark 4`, Eqs. (12)–(19)) and Eq. (30) | `fxt_parameter_adaptation`, `fxt_parameter_adaptation_global`, `nullProj_paramError_eq_init_of_mapsTo`, `cor1InitEnergy`, `cor1Xi`, `cor1Angle`, `cor1Eta`, `cor1EtaDot`, `hasDerivAt_cor1Eta`, `supNorm_rowProj_paramError_le_cor1Eta_on_Icc`, `supNorm_rowProj_paramError_le_cor1Eta`, `tightenedParamSet`, `mem_tightenedParamSet_of_cor1`, `tightenedParamSet_eq_singleton_of_nullSpace_eq_bot` |
| `Papers/arxiv_2204_10453/PerturbedRegression.lean` | Section 4 (`Assumption 3`, Eq. (20), perturbed rate measurements) and `v1` warm-up-shifted perturbed state predictor | `perturbedUncertainField`, `rateMeasurementVec_perturbed_eq`, `hasDerivWithinAt_predictorAuxError_perturbed`, `predictorAuxError_perturbed_eq_integral`, `norm_predictorAuxError_perturbed_le`, `IsPerturbedRegression`, `isPerturbedRegression_rateMeasurements`, `isPerturbedRegression_statePredictor`, `isPerturbedRegression_statePredictor_const`, `isPerturbedRegression_statePredictor_nonvacuous` |
| `Papers/arxiv_2204_10453/RobustAdaptation.lean` | Section 4 (`Theorem 3`, Eqs. (21)–(27)) and unconditional global improvement | `robustKVUpper`, `robustAlpha1`, `robustAlpha2`, `robustAlpha3`, `robustThresholdY`, `robust_subspace_lyapunov_ineq`, `robust_fxt_parameter_adaptation_lt`, `robust_fxt_parameter_adaptation_ge`, `robust_fxt_parameter_adaptation_unconditional_global`, `robust_alpha2_paper_counterexample`, `robust_fxt_lambdaMax_settling_counterexample` |
| `Papers/arxiv_2204_10453/AdaptiveSafety.lean` | Section 2 (Eqs. (4)–(5) time-varying barrier invariance) and Section 4 (`Theorem 4`, Eqs. (28)–(32)) | `hasDerivAt_cor1Eta_of_two_lt`, `hasDerivWithinAt_shrunkenBarrier`, `raCBF_trajectory_safeSet`, `admissibleParamSlice`, `raCBFInfNu`, `raCBFBoxProjectedNu`, `raCBFUnprojectedNu`, `raCBFMargin`, `adaptive_safety_forward_invariance`, `adaptive_safety_raCBFInfNu`, `adaptive_safety_raCBFUnprojectedNu`, `adaptive_safety_raCBFBoxProjectedNu` |
| `Papers/arxiv_2204_10453/SafetyCounterexamples.lean` | Trajectory-level witnesses for Section 3 (`Theorem 2`, `Corollary 1`) and Section 4 (`Theorem 4`) formalization notes | `tanSqDecay`, `hasDerivAt_fxt_const_mode`, `adaptive_safety_plus_nu_counterexample`, `raCBFBoxProjectedNu_rankDef_counterexample`, `fxt_adaptation_omegaSet_inside_init_counterexample`, `cor1_swapped_constants_trajectory_counterexample` |
| `Papers/arxiv_2204_10453/CaseStudies.lean` | Section 5.1 ("Shoot the Gap" 2D single-integrator benchmark, Eqs. (33)–(34e), and closed-loop instantiations of `Theorem 2`, `Corollary 1`, `Theorem 4`) | `shootGapDrift`, `shootGapControlMat`, `shootGapFullRankRegressor`, `shootGapRankDefRegressor`, `isIdentifiableAt_shootGapFullRank`, `isUnidentifiableAt_shootGapRankDef`, `not_isPersistentlyExcited_shootGapRankDef`, `shootGapCLF`, `shootGapEllipseCBF`, `IsShootGapQPFeasible`, `exists_feasible_shootGapQP_symmetricEllipses`, `shootGap_fullRank_joint_safety_and_adaptation`, `shootGap_rankDef_joint_safety_and_adaptation` |
| `Papers/arxiv_2204_10453/Quadrotor.lean` | Section 5.2 (6-DOF 12-state quadrotor in constant and gusty wind fields, Eqs. (35a)–(35d), and `Theorem 3` instantiation) | `QuadrotorInertia`, `exampleQuadrotorInertia`, `zyxInertialToBodyRot`, `quadDrift`, `quadControlMat`, `quadRegressor`, `paperQuadRegressor_singularValue_bounds_hover`, `quadAltitudeCBF`, `quadAttitudeCBF`, `IsQuadCompensatingQPFeasible`, `exists_feasible_quadCompensatingQP_hover`, `quadWindGustDisturbance`, `uncertainField_quadrotor_windGust_eq`, `quadrotor_hover_windGust_robust_fxt_adaptation` |
