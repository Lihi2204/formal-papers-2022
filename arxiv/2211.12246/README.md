# Formalization of `arXiv:2211.12246v7`: Topological Derivative-Based Algorithm for $L^0(\Omega)$ Optimal Control

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A topological derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control cost*
- **Author(s)**: Daniel Wachsmuth
- **Copyright**: Copyright © 2022 Daniel Wachsmuth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12246 (`arXiv:2211.12246v7`, compiled source `top.tex`); DOI: https://doi.org/10.46298/jnsao-2024-12366; Journal of Nonsmooth Analysis and Optimization, Volume 5, Original research articles (June 26, 2024) jnsao:12366
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and formalizable remarks in the compiled LaTeX source `top.tex` (`arXiv:2211.12246v7`, Sections 2–7.2). All declarations live strictly inside `namespace Papers.arxiv_2211_12246` and are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture assumptions.

The motivating PDE examples in Section 2 (Examples 2.1–2.3) cite external elliptic, parabolic, and hyperbolic $L^p$-regularity results, and Section 7.1 finite-element discretization experiments and numerical tables (Sections 7.1.1–7.1.2, Tables 1–3, Figures 1–6) are empirical simulations. The analytical binary-control theorem of Section 7.2 (Theorem 7.1) is formalized in full (`BinaryAndExamples.lean`), together with concrete joint intended-domain and algorithm execution witnesses on $\Omega_0 = (0, 1)^2$ using the box-constrained quadratic cost from Section 7.1.1 (`joint_intended_domain_witness`, `joint_intended_domain_algorithm_witness`, `joint_intended_domain_nsc_and_binary_witness`) and a 1D counterexample (`lem_error_est_counterexample`) substantiating the missing assumptions in literal Corollary 4.5 (see [Formalization Notes](#formalization-notes)).

### Canonical Carriers Reused

- Domain, measure, and spaces: `EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume.restrict Ω`, `NullMeasurableSet`, `Lp ℝ p (volume.restrict Ω)`, `MeasureAlgebra`.
- Upstream foundation APIs: `PaperLib.MeasureTheory.Measure.Atomless`, `TauCeti.MeasureTheory.Covering.DensityTheorem`, `PaperLib.MeasureTheory.Integral.BathtubPrinciple`, `TauCeti.Analysis.Convex.{Subdifferential,EffectiveDomain,Conjugate}`, `PaperLib.Analysis.Variational.{DirectMethod,Ekeland,WeakStarCompactness}`, `TauCeti.MeasureTheory.Function.{L2Space,Holder}`, `PaperLib.MeasureTheory.Measure.MeasureAlgebra`.

## Formalization Notes

- **Ambient Euclidean dimension `[NeZero d]` ($d \ge 1$)**: In `EuclideanSpace ℝ (Fin d)` with `d : ℕ`, the degenerate dimension $d = 0$ is a singleton of Lebesgue measure $1$, where open balls $B_r(x) = \{0\}$ have constant measure $1$ for all $r > 0$ and `volume.restrict Ω` is atomic. Results using $|B_r(x)| \to 0$ as $r \searrow 0$ or atomlessness of Lebesgue measure (Sections 4, 5, 6.1–6.5, and 7.2) make the standard PDE convention $d \ge 1$ explicit via `[NeZero d]`, while results valid for all `d : ℕ` (`Subproblem.lean`, `Stability.lean`, `ValueFunction.lean`, `lem_conv_basic`, and the weak-$^*$ results and `rem_conv_assumptions` in `WeakStarAndGeneralization.lean`) omit `[NeZero d]`.
- **Standing context and notation**: In Eqs. (2.4)–(2.5) (`stateOf`, `adjointOf`) and Eq. (2.7) (`subproblemMin_ae_mem_realSubdiff`), $u_A$ is written explicitly where $u$ appears without subscript in print; in Lemma 3.4 (`lem_barH_lipschitz`), `hamiltonian` and `minHamiltonian` minimize over $\mathbb{R}$ (automatically restricting to $\mathrm{dom}\,g$); and in the Section 7.2 binary-control theorem (Theorem 7.1, `top.tex:1692–1701`), the standing domain/integrability hypotheses `(A1)` ($d \ge 1$), `(A6)`, and $S^* S \in \mathcal{L}(L^2(\Omega), L^q(\Omega))$ ($q > 2$, used on `top.tex:1708`) are stated explicitly on `thm_top_der_binary` (and specialized from `(A5)` in `thm_top_der_binary_of_hasSmoothingOperator`).
- **Hypotheses and notation in Corollary 4.5 (`top.tex:937–968`, `arXiv:2211.12246v7`)**:
  - In `top.tex:938–943`, Corollary 4.5 lists only `(A1)`, `(A2)`, `(A3)`, `(A6)` in its header—omitting `(A4)` / `(A4')` and `(A5)` / `(A5')`—and writes $-\int_\Omega (DJ(B))^- \, dx$ in place of $-\int_\Omega (DJ(A))^- \, dx$ on line 943. Its proof (`top.tex:956–967`) invokes Lemma 3.5 (which requires $(P_B)$ to admit a minimizer $(u_B, y_B, p_B)$ and $\bar{H}(p_A)$ to be finite and integrable) and identifies $\delta_A = -\int_\Omega (DJ(A))^- \, dx$ via Theorem 4.2 or Theorem 5.5.
  - Without `(A4)` or `(A4')`, even when `(A1)`–`(A3)`, `(A5)`, `(A5')`, and `(A6)` all hold and both $(P_A)$ and Eq. (1.6) admit optimal solutions, the literal statement fails under both readings of the right-hand side, as formalized in `Papers.arxiv_2211_12246.lem_error_est_counterexample` (`BinaryAndExamples.lean`): taking $d = 1$, $\Omega_1 = (0, 1)$, $Y = L^2(\Omega_1)$, $e_1 = \mathbf{1}_{\Omega_1}$, $S_1 u = \langle e_1, u \rangle e_1$, $y_{d,1} = 2 e_1$, $g_1(u) = |u|$, and $\beta_1 \equiv 0$, $B = \Omega_1$ is globally optimal for Eq. (1.6) with $DJ(\Omega_1)(x) = 0$ everywhere on $\Omega_1$ (hence $-\int_{\Omega_1} (DJ(B))^- \, dx = 0 < 1/2 = J(\emptyset) - J(\Omega_1)$), while at $A = \emptyset$, no finite topological derivative $DJ(\emptyset)(x) \in \mathbb{R}$ exists anywhere on $\Omega_1$ and $\bar{H}(p_\emptyset) = -\infty$ a.e. on $\Omega_1$.
  - In the formalization, `lem_error_est_general` (`TopologicalDerivative.lean`) isolates the sharp abstract integrability hypotheses ($\bar{H}(p_A)$ finite a.e. and integrable, plus subproblem solvability), `lem_error_est` (`TopologicalDerivative.lean`) proves the full corollary including $\delta_A = -\int_\Omega (DJ(A))^- \, dx$ under `(A1)`–`(A6)` with `[NeZero d]`, and `lem_error_est_nsc` (`NonStronglyConvex.lean`) proves the non-strongly-convex counterpart under `(A1)`–`(A3)`, `(A4')`, `(A5')`, `(A6)` with `[NeZero d]`. All downstream results in Sections 5–7 are verified in full.

## Module Architecture

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2211_12246/Defs.lean` | §2 (`(A1)`–`(A6)`, `(A4')`–`(A5')`, Eqs. (1.4)–(1.6), Eqs. (2.1)–(2.5)) | Standing assumptions, `charFun`, `chiMulCLM`, `lpInclusionCLM`, `controlObj`, `valueFunc`, `stateOf`, `adjointOf`, Lebesgue differentiation on $\Omega$ |
| `Papers/arxiv_2211_12246/Subproblem.lean` | §2.1–2.3, §5 Prop. 5.1 (Props. 2.4–2.5, Lemma 2.6, Cor. 2.7) | Subproblem existence/uniqueness, Pontryagin minimum principle, uniform $L^2$/$L^\infty$/$L^q$ a priori bounds |
| `Papers/arxiv_2211_12246/DirectionSelection.lean` | §6.1–6.2 (Eqs. (6.2)–(6.3), Remark 6.1, Lemmas 6.2–6.3) | Descent sets, bathtub existence of maximal-mass directions, weighted descent bound, constant-$\rho$ threshold obstruction |
| `Papers/arxiv_2211_12246/Stability.lean` | §3.1 (Lemmas 3.1–3.2, Theorem 3.3) | Value-difference identity, quadratic stability inequality, Hölder stability of $(u_A, y_A, p_A)$ |
| `Papers/arxiv_2211_12246/ValueFunction.lean` | §3.2 (Lemmas 3.4–3.5, Theorem 3.6, Remark 3.7) | Minimized Hamiltonian $\bar{H}$ Lipschitz/growth bounds, one-sided and symmetric value-function expansions |
| `Papers/arxiv_2211_12246/TopologicalDerivative.lean` | §4 (Def. 4.1, Theorems 4.2–4.3, Remark 4.4, Cor. 4.5) | Topological derivative existence/formula, necessary optimality, Ekeland $\varepsilon$-solutions, optimality-defect error estimate |
| `Papers/arxiv_2211_12246/NonStronglyConvex.lean` | §5 (Lemma 5.2, Theorems 5.3–5.5) | Non-strongly-convex bounds, stability, value-function expansions, topological derivative, optimality, Ekeland, and error estimate |
| `Papers/arxiv_2211_12246/AlgorithmConvergence.lean` | §6.3–6.4 (Lemmas 6.4–6.6, Algorithm 1, Theorem 6.7) | Reduced expansion, Armijo step-size existence, Algorithm 1 trace & existence, summability, global convergence & finite termination |
| `Papers/arxiv_2211_12246/WeakStarAndGeneralization.lean` | §6.4–6.5 (weak-$^*$ remark, Remark 6.8, Eq. (6.9)) | Weak-$^*$ compactness of $\chi_{A_k}$, strong $L^r$ upgrade, global optimality & unsolvable contrapositive, generalized $\eta$-differentiable trace existence & convergence |
| `Papers/arxiv_2211_12246/BinaryAndExamples.lean` | §7.2 (Theorem 7.1), §7.1.1 witnesses, Corollary 4.5 counterexample | Binary-control topological derivative, concrete $(0, 1)^2$ joint intended-domain & algorithm witnesses, 1D counterexample without `(A4)`/`(A4')` |

## Source-to-Lean Fidelity Summary

| Source item (`top.tex`) | Lean declaration(s) (`Papers.arxiv_2211_12246`) | Status |
| :--- | :--- | :--- |
| `(A1)`–`(A6)`, `(A4')`–`(A5')` (`top.tex:308–325`, `979–983`) | `IsFiniteLebesgueSet`, `IsAdmissibleCost`, `IsStronglyConvexCost`, `HasBoundedDom`, `HasSmoothingOperator`, `HasAdjointSmoothing` | Faithful |
| Eqs. (1.4), (1.5), (2.1), (2.2), (2.4), (2.5) (`top.tex:151–426`) | `controlObj`, `valueFunc`, `controlObj_chi_le`, `IsStrongConvexCost.coercive`, `stateOf`, `adjointOf` | Faithful |
| Proposition 2.4 (`top.tex:395–409`) | `existsUnique_subproblemMin`, `chiMulCLM_eq_self_of_isSubproblemMin` | Faithful |
| Proposition 2.5, Eqs. (2.7)–(2.8) (`top.tex:444–456`) | `subproblemMin_ae_mem_realSubdiff`, `subproblemMin_ae_isMinOn_hamiltonian`, `subproblemMin_ae_unique_hamiltonian` | Faithful |
| Lemma 2.6, Corollary 2.7 (`top.tex:472–509`) | `lem_bound_uy`, `cor_linfty_bound` | Faithful |
| Lemma 3.1, Lemma 3.2 (`top.tex:531–603`) | `lem_diff_J_final`, `lem_diff_uy` | Faithful |
| Theorem 3.3 (`top.tex:614–643`) | `thm_stability` | Faithful |
| Lemma 3.4 (`top.tex:666–690`) | `lem_barH_lipschitz` | Faithful |
| Lemma 3.5 (`top.tex:695–750`) | `lem_expJ`, `lem_expJ_nsc`, `lem_expJ_of_integrable` | Faithful |
| Theorem 3.6 & Remark 3.7 (`top.tex:756–812`) | `thm_exp_valuef`, `thm_exp_valuef_stability`, `thm_exp_valuef_adjoint_remark` | Faithful |
| Definition 4.1 & Theorem 4.2 (`top.tex:818–874`) | `HasTopDerivAt`, `topDeriv`, `thm_top_der`, `topDeriv_ae_eq` | Faithful |
| Theorem 4.3 (`top.tex:882–899`) | `IsShapeOptimal`, `isShapeOptimal_iff_forall_subset`, `thm_opt_con` | Faithful |
| Remark 4.4, Eqs. (4.2)–(4.3) (`top.tex:902–933`) | `valueFuncOnAlg`, `continuous_valueFuncOnAlg`, `exists_ekeland_approx_solution`, `exists_ekeland_approx_topDeriv` | Faithful |
| Corollary 4.5 (`top.tex:937–968`) | `defectDelta`, `lem_error_est_general`, `lem_error_est`, `lem_error_est_nsc`, `lem_error_est_counterexample` | Formalized with `(A4)`/`(A5)` or `(A4')`/`(A5')` and `DJ(A)` (1D counterexample without `(A4)`/`(A4')` proved) |
| Proposition 5.1 (`top.tex:992–1000`) | `exists_subproblemMin_of_hasBoundedDom` | Faithful |
| Lemma 5.2, Theorem 5.3 (`top.tex:1006–1060`) | `lem_bounds_nsc`, `thm_stability_nsc` | Faithful |
| Theorem 5.4, Theorem 5.5 (`top.tex:1066–1101`) | `eq_est_barH_nsc`, `thm_exp_valuef_nsc`, `thm_top_der_nsc`, `thm_opt_con_nsc`, `exists_ekeland_approx_topDeriv_nsc` | Faithful |
| Remark 6.1, Lemma 6.2 (`top.tex:1148–1230`) | `thresholdSet_const_obstruction`, `exists_isMaxDescentDirection_eq_measure`, `exists_isMaxDescentDirection_domain`, `maxDescentSet` | Faithful |
| Lemma 6.3, Lemma 6.4 (`top.tex:1260–1295`) | `lem_diffchi_rho`, `lem_diff_J_reduced`, `lem_diff_J_reduced_nsc` | Faithful |
| Lemma 6.5, Algorithm 1 (`top.tex:1304–1365`) | `SatisfiesArmijoDescent`, `lem_exist_tk`, `lem_exist_tk_nsc`, `IsTopGradAlgTrace`, `exists_topGradAlgTrace`, `exists_topGradAlgTrace_nsc` | Faithful |
| Lemma 6.6, Theorem 6.7 (`top.tex:1376–1432`) | `lem_conv_basic`, `thm_convergence`, `thm_convergence_nsc` | Faithful |
| Section 6.4 weak-$^*$ remark & Remark 6.8 (`top.tex:1434–1461`) | `exists_subseq_weakStar_charFun`, `strong_Lp_and_optimal_of_weakStar_charFun`, `optimal_of_weakStar_charFun`, `optimal_of_weakStar_charFun_nsc`, `IsGeneralAlgTrace`, `exists_generalAlgTrace`, `rem_conv_assumptions` | Faithful |
| Theorem 7.1 (`top.tex:1692–1711`) | `lem_diff_J_binary`, `binary_adjoint_stability`, `thm_top_der_binary`, `thm_top_der_binary_of_hasSmoothingOperator` | Faithful |

## Verification Commands

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_12246
lake exe axioms --module Papers.arxiv_2211_12246.BinaryAndExamples
```
