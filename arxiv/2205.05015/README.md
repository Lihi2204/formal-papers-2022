# Robust Optimization for Local Differential Privacy (`arXiv:2205.05015v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jasper Goseling and Milan Lopuhaä-Zwakenberg, *Robust Optimization for Local Differential Privacy* (`arXiv:2205.05015v1`, 10 May 2022; categories `cs.IT`, `cs.CR`, `math.IT`, `math.OC`), inside `namespace Papers.arxiv_2205_05015`.

## Mathematical Scope

All mathematical definitions, intermediate lemmas, theorems, and proofs from Sections 2–4 and Appendices A–C of `arXiv:2205.05015v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Problem Model)** — [`Model.lean`](Papers/arxiv_2205_05015/Model.lean):
  - Sensitive marginals `marginalS`, conditional distributions `condU`, and the $\chi^2$-divergence uncertainty set `chiSqUncertaintySet P_hat B`, bridged to `InformationTheory.pmfFDiv` and `InformationTheory.chiSqDiv`, with quadratic normalization, convexity, closedness, compactness, positivity propagation to sensitive marginals, and nonempty intrinsic interior.
  - Discrete Markov release protocols (`InformationTheory.IsDiscreteMarkovKernel`), induced conditional output kernels `inducedOutputKernel`, $(\varepsilon, \mathcal{F})$-robust local differential privacy `IsRLDP` bridged to `InformationTheory.IsPureDP`, `privacyLoss`, `expectedDistortion`, and the four formulations `NUNP`, `NURP`, `RUNP`, and `RURP` together with their feasibility implications and optimal-value inequalities (`nunpOptVal ≤ nurpOptVal ≤ rurpOptVal` and `nunpOptVal ≤ runpOptVal ≤ rurpOptVal`).
- **Appendix C (Support Calculus)** — [`SupportCalculus.lean`](Papers/arxiv_2205_05015/SupportCalculus.lean):
  - Translation shift identities for Fenchel conjugates (Lemma 4, `lem:appconst`), Cartesian product (Lemma 6, `lem:appcart`) and standard simplex support functions, intersection support duality (Lemma 7, `lem:appint`), and support functions of convex sublevel sets $\left\{x \mid \sum_j h_j(x_j) \le 0\right\}$ under Slater's condition (Lemma 5, `lem:appsum`).
- **Appendix C, Lemma 8 (Inverse-Weighted $\ell_2$ Conjugate)** — [`InvWeightedSqrt.lean`](Papers/arxiv_2205_05015/InvWeightedSqrt.lean):
  - Convexity of the inverse-weighted $\ell_2$ functional $x \mapsto \sqrt{\sum_i \kappa_i^2 / x_i}$ and its closed-form Fenchel conjugate (`fenchelConjugate_invWeightedSqrtExt`, `fenchelConjugate_invWeightedSqrtPosExt_eq`, Lemma 8, `lem:apphstar`).
- **Section 3 & Appendix B (Robust Constraint Duality & Utility Conjugate)** — [`RobustDuality.lean`](Papers/arxiv_2205_05015/RobustDuality.lean):
  - Fenchel duality for robust constraints (`robustConstraint_iff_exists_concaveConjugate_le`, Theorem 1, over $A \cap \operatorname{dom} h$ without requiring $A \subseteq \operatorname{dom} h$), concave conjugates of affine functions (Appendix B, Lemma 3), the expected-distortion excess conjugate $E_{D^*}$ (Lemma 1, `lem:EDstar`), and the support-function reformulation of robust utility constraints.
- **Section 3.1 (Robust Utility)** — [`RobustUtility.lean`](Papers/arxiv_2205_05015/RobustUtility.lean):
  - Closed-form dual expression for the support function $\delta^*(v \mid \mathcal{F})$ of the $\chi^2$ uncertainty set (Theorem 2: weak duality for all $B \in \mathbb{R}$, infimum equality for all $B \ge 0$, attainment for all $B > 0$) and the resulting convex dual reformulation of the robust utility constraint (`forall_expectedDistortion_le_chiSq_iff`).
- **Section 3.2 & Appendix A (Conditional Distribution Projection)** — [`ConditionalProjection.lean`](Papers/arxiv_2205_05015/ConditionalProjection.lean):
  - Bivariate conditional projection $\mathcal{F}_{U|s_1, s_2}$ (`chiSqCondProj`), concave conjugate of the bilinearized privacy-loss functional $\tilde{L}_{y, s_1, s_2}$ (Lemma 2, `lem:tildeLstar`), and the exact closed-form characterization of $\mathcal{F}_{U|s_1, s_2}$ (Theorem 3, `th:proj_form`, proved in Appendix A via Cauchy–Schwarz and explicit mixture reconstruction) together with its convexity.
- **Section 3.2 & Appendix C (Conditional Projection Support Function)** — [`RobustPrivacy.lean`](Papers/arxiv_2205_05015/RobustPrivacy.lean):
  - Closed-form dual formula for the support function $\delta^*(v_1, v_2 \mid \mathcal{F}_{U|s_1, s_2})$ (Theorem 4, `th:proj_support`: `supportFun_chiSqCondProj_le_projSupportDualObj`, `exists_supportFun_chiSqCondProj_eq`, `supportFun_chiSqCondProj_eq_sInf`, inheriting $s_1 \neq s_2$ and positive nominal marginals $0 < \hat{P}_{s_1}, \hat{P}_{s_2}$ from Theorem 3, with weak duality for $B \ge 0$ and attainment of the dual minimum for $0 < B$), explicit Slater points (`exists_slaterPoint_chiSqCondProj`), and nonempty intrinsic interior (`intrinsicInterior_image_chiSqCondProj_nonempty`).
- **Section 3.2 (Convex Problem Reformulations)** — [`ConvexReformulations.lean`](Papers/arxiv_2205_05015/ConvexReformulations.lean):
  - Support-function characterization of $(\varepsilon, \mathcal{F})$-RLDP (`isRLDP_chiSq_iff_supportFun_le`), explicit convex dual reformulations of `IsRLDP`, `RUNP`, `NURP`, and `RURP` over `chiSqUncertaintySet P_hat B` (`isRLDP_chiSq_iff_convex`, `isFeasibleRUNP_chiSq_iff_convex`, `isFeasibleNURP_chiSq_iff_convex`, `isFeasibleRURP_chiSq_iff_convex`), and convexity of the feasible sets of `NUNP`, `NURP`, `RUNP`, and `RURP`.
- **Section 4 Metrics, Witnesses & Source Clarifications** — [`WitnessesAndErrata.lean`](Papers/arxiv_2205_05015/WitnessesAndErrata.lean):
  - Definitions of actual distortion $D^*$ (`actualDistortion`) and effective privacy level $\varepsilon^*$ (`effectivePrivacyLevel`, including the $0/0 = 1$ and $\varepsilon^* = \top$ conventions), equivalence with `InformationTheory.IsPureDP`, worst-case guarantees $(D^* \le D \land \varepsilon^* \le \varepsilon)$ whenever $P^* \in \mathcal{F}$, a joint feasibility witness on the Section 4 domain ($|\mathcal{S}| = 3$, $|\mathcal{U}| = 5$, $d(u, y) = (u - y)^2$, $\varepsilon = 1/2$, $B = 1/4$), a zero-radius sharpness witness showing non-attainment of the Theorem 2 minimum at $B = 0$ (`theorem2_zero_radius_no_min_witness`), and explicit counterexamples for the five unguarded source formulations documented in `## Formalization Notes`.

Empirical solver runs (`CVX`/`Mosek` scatter and curve plots in Figure 2(a)–(d), `fig:all`: `fig:scatter1`, `fig:scatter2`, `fig:vary_in_N_epsilon_star`, and `fig:vary_in_N_D`, `main.tex:454-902`) are numerical experiments rather than mathematical theorems; the Section 4 evaluation metrics and finite-domain feasibility properties are formalized in [`WitnessesAndErrata.lean`](Papers/arxiv_2205_05015/WitnessesAndErrata.lean).

## Formalization Notes

Five compiled claims in `arXiv:2205.05015v1` require additional hypotheses or sign corrections under the standing assumptions of the paper; each is accompanied in [`WitnessesAndErrata.lean`](Papers/arxiv_2205_05015/WitnessesAndErrata.lean) by a counterexample under standard Lean axioms together with its repaired theorem and all downstream proofs:

1. **Convexity of $\mathcal{A}$ in Theorem 1 (`th:rc_dual`, `main.tex:238-244`, `arXiv:2205.05015v1`)**:
   - The compiled statement of Theorem 1 omits the convexity assumption on $\mathcal{A}$. Because $\delta^*(\cdot \mid \mathcal{A}) = \delta^*(\cdot \mid \overline{\operatorname{conv}}(\mathcal{A}))$, the dual condition $\exists v,\ \delta^*(v \mid \mathcal{A}) \le f_*(v, x)$ implies $\sup_{a \in \overline{\operatorname{conv}}(\mathcal{A})} f(a, x) \le 0$, which is strictly stronger than $\sup_{a \in \mathcal{A}} f(a, x) \le 0$ when $\mathcal{A}$ is non-convex.
   - Counterexample: `Papers.arxiv_2205_05015.theorem1_nonconvex_counterexample` (with $\mathcal{A} = (-2, -1) \cup (1, 2) \subset \mathbb{R}$ and concave $h(a) = 1 - a^2$).
   - Repair: `Papers.arxiv_2205_05015.robustConstraint_iff_exists_concaveConjugate_le` in [`RobustDuality.lean`](Papers/arxiv_2205_05015/RobustDuality.lean) assumes `Convex ℝ A`, `ConcaveOn ℝ domA h`, and `(intrinsicInterior ℝ A ∩ intrinsicInterior ℝ domA).Nonempty`, and all downstream utility and privacy duality results are proved.

2. **Distinctness $s_1 \neq s_2$ in Theorem 3 (`th:proj_form`, `main.tex:344-352`, and Appendix A, `main.tex:975-1036`, `arXiv:2205.05015v1`)**:
   - The compiled statement of Theorem 3 omits $s_1 \neq s_2$ (and Appendix A partitions $\mathcal{S}$ into $\{s_1\}$, $\{s_2\}$, and $\mathcal{S} \setminus \{s_1, s_2\}$). When $s_1 = s_2$, every element $(P_{U|s_1}, P_{U|s_1}) \in \mathcal{F}_{U|s_1, s_1}$ lies on the diagonal, whereas the closed-form condition permits distinct $R_{U|s_1} \neq R_{U|s_2}$ whenever $B > 0$.
   - Counterexample: `Papers.arxiv_2205_05015.theorem3_diag_counterexample` (uniform $\hat{P}_{SU} \equiv 1/4$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$, $B = 1/2$, $s_1 = s_2 = 0$, $R_1 = (3/4, 1/4)$, $R_2 = (1/4, 3/4)$).
   - Repair: `Papers.arxiv_2205_05015.chiSqCondProj_eq_closedForm` in [`ConditionalProjection.lean`](Papers/arxiv_2205_05015/ConditionalProjection.lean) assumes `s₁ ≠ s₂` together with `0 < marginalS P_hat s₁` and `0 < marginalS P_hat s₂`; Theorem 4 (`th:proj_support`, in [`RobustPrivacy.lean`](Papers/arxiv_2205_05015/RobustPrivacy.lean)) inherits `s₁ ≠ s₂` and positive nominal marginals from Theorem 3 and requires $0 < B$ for attainment of the dual minimum. All downstream RLDP results hold because the $s_1 = s_2$ privacy inequality holds automatically for $\varepsilon \ge 0$.

3. **Factor $-\mathrm{e}^{\varepsilon}$ in Equation (30) (`eq:robpriv2`, `main.tex:373`, `arXiv:2205.05015v1`)**:
   - Equation (30) (`eq:robpriv2`) writes $\delta^*((P_{y|s_1, u})_{u \in \mathcal{U}}, (P_{y|s_2, u})_{u \in \mathcal{U}} \mid \mathcal{F}_{\mathcal{U}|s_1, s_2}) \le 0$, omitting the factor $-\mathrm{e}^{\varepsilon}$ on the second argument from Lemma 2 (`lem:tildeLstar`, `main.tex:336`: $v_{2, u} = -\mathrm{e}^{\varepsilon} P_{y|s_2, u}$). Because conditional distributions and Markov kernels are nonnegative, omitting $-\mathrm{e}^{\varepsilon}$ makes the support function strictly positive whenever any output probability is positive.
   - Counterexample: `Papers.arxiv_2205_05015.eq_robpriv2_missing_neg_exp_counterexample` (uniform $\hat{P}_{SU} \equiv 1/4$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$, $B = 1/2$, $\varepsilon = 0$, constant kernel $P_{Y|SU} \equiv 1/2$).
   - Repair: `Papers.arxiv_2205_05015.isRLDP_chiSq_iff_supportFun_le` and `Papers.arxiv_2205_05015.isRLDP_chiSq_iff_convex` in [`ConvexReformulations.lean`](Papers/arxiv_2205_05015/ConvexReformulations.lean) supply `fun u ↦ -Real.exp ε * P_Y (s₂, u) y` as the second dual coordinate.

4. **Convexity of $\mathcal{A}, \mathcal{B}$ in Lemma 7 (`lem:appint`, `main.tex:1085-1090`, `arXiv:2205.05015v1`)**:
   - The compiled statement of Lemma `lem:appint` assumes closedness of $\mathcal{A}, \mathcal{B}$ and $\operatorname{ri}(\mathcal{A}) \cap \operatorname{ri}(\mathcal{B}) \neq \emptyset$ without convexity. Because $\delta^*(\cdot \mid \mathcal{A}) = \delta^*(\cdot \mid \overline{\operatorname{conv}}(\mathcal{A}))$, the infimal convolution equals the support function of $\overline{\operatorname{conv}}(\mathcal{A}) \cap \overline{\operatorname{conv}}(\mathcal{B})$, which can strictly exceed $\delta^*(v \mid \mathcal{A} \cap \mathcal{B})$ when $\mathcal{A}$ is non-convex.
   - Counterexample: `Papers.arxiv_2205_05015.lem_appint_nonconvex_counterexample` ($\mathcal{A} = [-2, -1] \cup [1, 2]$ and $\mathcal{B} = [-2, 0]$ in $\mathrm{Fin}\,1 \to \mathbb{R}$, with $-3/2 \in \operatorname{ri}(\mathcal{A}) \cap \operatorname{ri}(\mathcal{B})$ and $v = 1$).
   - Repair: `Papers.arxiv_2205_05015.exists_supportFun_inter_eq_add` in [`SupportCalculus.lean`](Papers/arxiv_2205_05015/SupportCalculus.lean) assumes `Convex ℝ A`, `Convex ℝ B`, and `(intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty`, and all downstream support-function proofs are completed.

5. **Slater qualification in Lemma 5 (`lem:appsum`, `main.tex:1071-1079`, `arXiv:2205.05015v1`)**:
   - The compiled statement of Lemma `lem:appsum` writes $\delta^*(v_1, \dots, v_k \mid \mathcal{A}) = \min_{c \ge 0}\{c \sum_j h_j^*(v_j / c)\}$ for closed convex functions $h_j$ without Slater's condition. When $\sum_j h_j(x_j) \le 0$ has no strictly feasible point, dual attainment at finite $c \ge 0$ can fail even for nonempty $\mathcal{A}$.
   - Counterexample: `Papers.arxiv_2205_05015.lem_appsum_no_slater_counterexample` ($k = 1$, $h_0(x) = x_0^2$ on $\mathrm{Fin}\,1 \to \mathbb{R}$, $\mathcal{A} = \{0\} \neq \emptyset$, $v = 1$: $\delta^*(1 \mid \mathcal{A}) = 0$, whereas the dual objective is strictly positive for all $c \ge 0$).
   - Repair: `Papers.arxiv_2205_05015.exists_supportFun_sublevelSet_eq` in [`SupportCalculus.lean`](Papers/arxiv_2205_05015/SupportCalculus.lean) assumes Slater's condition `∃ x₀, (∀ j, x₀ j ∈ D j) ∧ ∑ j, h j (x₀ j) < 0` (satisfied in both Theorem 2 and Theorem 4), and all downstream support-function proofs are completed.

## Module Map

- [`Papers/arxiv_2205_05015.lean`](Papers/arxiv_2205_05015/) — umbrella export importing all submodules
- [`Papers/arxiv_2205_05015/Model.lean`](Papers/arxiv_2205_05015/Model.lean) — Section 2 distributions, $\chi^2$ uncertainty set, RLDP, and `NUNP`/`NURP`/`RUNP`/`RURP`
- [`Papers/arxiv_2205_05015/SupportCalculus.lean`](Papers/arxiv_2205_05015/SupportCalculus.lean) — Appendix C support-function calculus (constant shift, product, simplex, intersection, and sublevel sets)
- [`Papers/arxiv_2205_05015/InvWeightedSqrt.lean`](Papers/arxiv_2205_05015/InvWeightedSqrt.lean) — Appendix C Lemma 8 (`lem:apphstar`) inverse-weighted $\ell_2$ functional, convexity, and Fenchel conjugate
- [`Papers/arxiv_2205_05015/RobustDuality.lean`](Papers/arxiv_2205_05015/RobustDuality.lean) — Section 3 Theorem 1, Appendix B Lemma 3 affine conjugate, Lemma 1, and utility support reformulation
- [`Papers/arxiv_2205_05015/RobustUtility.lean`](Papers/arxiv_2205_05015/RobustUtility.lean) — Section 3.1 Theorem 2 and robust utility convex reformulation
- [`Papers/arxiv_2205_05015/ConditionalProjection.lean`](Papers/arxiv_2205_05015/ConditionalProjection.lean) — Section 3.2 Lemma 2, Theorem 3, and Appendix A proof
- [`Papers/arxiv_2205_05015/RobustPrivacy.lean`](Papers/arxiv_2205_05015/RobustPrivacy.lean) — Section 3.2 Theorem 4 and Appendix C proof for $\delta^*(v_1, v_2 \mid \mathcal{F}_{U|s_1, s_2})$
- [`Papers/arxiv_2205_05015/ConvexReformulations.lean`](Papers/arxiv_2205_05015/ConvexReformulations.lean) — Section 3.2 convex reformulations of RLDP, `RUNP`, `NURP`, and `RURP`, plus feasible-set convexity
- [`Papers/arxiv_2205_05015/WitnessesAndErrata.lean`](Papers/arxiv_2205_05015/WitnessesAndErrata.lean) — Section 4 metrics $D^*$ and $\varepsilon^*$, joint witness, sharpness witness, and source-clarification counterexamples

## Source & Attribution

- **Title**: Robust Optimization for Local Differential Privacy
- **Authors / Creators**: Jasper Goseling, Milan Lopuhaä-Zwakenberg
- **Copyright**: Copyright © 2022 Jasper Goseling, Milan Lopuhaä-Zwakenberg.
- **Source**: <https://arxiv.org/abs/2205.05015> (`arXiv:2205.05015v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided as-is without warranties or representations of any kind (see CC BY 4.0 Section 5).
- **Adaptation Notice**: This directory contains an adapted work (AI-generated Lean 4 formalization and accompanying documentation) created by translating and formalizing the mathematical definitions, statements, and proofs of the source preprint into Lean 4.
- **Non-Endorsement Notice**: The original authors and licensors do not endorse this formalization or any derivative work.
