# Formalization of `arXiv:2211.11377v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces techniques* by Ning-An Lai and Nico Michele Schiavone, proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and proof-level formalization notes encountered while formalizing:

> Ning-An Lai and Nico Michele Schiavone, *Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces techniques*, `arXiv:2211.11377v1` (`20221121_LaiSchiavone.tex`, compiled lines 1021–2808).

All counterexamples below are proved under standard Lean axioms on genuine carriers satisfying the standing assumptions of the paper in [`Papers/arxiv_2211_11377/Errata.lean`](Papers/arxiv_2211_11377/Errata.lean).

---

### 1. Typographical Support Condition in Equation (1.2)

- **Source location**: `20221121_LaiSchiavone.tex`, Section 1, lines 1098 and 1105–1109 (`arXiv:2211.11377v1`).
- **Source statement**: Equation (1.1c) specifies the initial density as $\rho(0, x) = \overline{\rho} + \varepsilon \rho_0(x)$ with $\overline{\rho} > 0$ and $\rho_0, u_0 \in C_0^\infty(\mathbb{R}^n)$, while Equation (1.2) writes
  $$\mathrm{supp}(\rho_0 - \overline{\rho}), \, \mathrm{supp}\,u_0 \subseteq \{x \in \mathbb{R}^n : |x| \le R\}.$$
- **Note**: Because $\rho_0$ already denotes the initial density *perturbation* (rather than $\rho(0, \cdot)$), subtracting $\overline{\rho} > 0$ a second time makes Equation (1.2) incompatible with $\rho_0 \in C_0^\infty(\mathbb{R}^n)$ for $n \ge 1$ (`ρ_0(x) = 0` outside a compact set implies $\rho_0(x) - \overline{\rho} = -\overline{\rho} \neq 0$ for large $|x|$). Conversely, if `C_0^\infty` is relaxed so that $\rho_0 \equiv 1$ (`\overline{\rho} = 1`), then $\mathrm{supp}(\rho_0 - 1) = \emptyset \subseteq \{|x| \le 1\}$, yet the constant state $\rho \equiv 1 + \varepsilon$, $u \equiv 0$ solves Equation (1.1) with $\rho(t, x) - 1 = \varepsilon \neq 0$ everywhere outside $\{|x| \le 1 + t\}$, violating the finite-speed support inclusion Equation (3.2) (line 1437) and $\mathrm{supp}\,\theta_0 \subseteq \{|x| \le 1\}$ (line 1422).
- **Lean counterexamples**: `Papers.arxiv_2211_11377.errata_data_compact_support_incompatibility` and `Papers.arxiv_2211_11377.errata_data_support_counterexample` (see also `Papers.arxiv_2211_11377.supp_rho0_sub_one_counterexample` in [`EulerSystem.lean`](Papers/arxiv_2211_11377/EulerSystem.lean)).
- **Amended hypothesis**: $\mathrm{supp}\,\rho_0, \, \mathrm{supp}\,u_0 \subseteq \{x \in \mathbb{R}^n : |x| \le R\}$ (i.e., `∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0`), used throughout `dampedEuler_finite_speed_of_propagation`, `dampedEuler_local_existence`, `thm1`, and `thm2`.

---

### 2. Endpoint $b = 0$ in the Ball $L^b$ Estimate, Equation (5.4)

- **Source location**: `20221121_LaiSchiavone.tex`, Subsection 5.1, lines 1847–1850 (`arXiv:2211.11377v1`).
- **Source statement**: For $\psi(t, x) = e^{-t} \phi(x)$, Equation (5.4) asserts
  $$\int_{|x| \le 1 + t} \psi^b(x) \, \mathrm{d}x \approx \langle t \rangle^{\frac{n - 1}{2}(2 - b)}$$
  for any $b \in [0, 2]$ and $t \ge 0$.
- **Note**: At the left endpoint $b = 0$, $\psi(t, x)^0 = 1$, so the left-hand side equals the ball volume $\omega_n (1 + t)^n$, whereas the right-hand side equals $\langle t \rangle^{n - 1} = (1 + t^2)^{(n - 1)/2}$. For every $n \ge 1$ (in particular $n \in \{1, 2, 3\}$), $(1 + t)^n / \langle t \rangle^{n - 1} \sim t \to +\infty$ as $t \to +\infty$, so no upper comparability constant exists at $b = 0$ (in the displayed proof on lines 1876–1880, the exponential weight $e^{b(r - t)}$ ceases to decay at $b = 0$). Downstream in Subsection 5.2 (lines 2025–2047), Equation (5.4) is applied only at $b = 2 - \alpha$ with $\alpha = 2/\gamma \in (0, 2)$, where $b = 2(1 - 1/\gamma) \in (0, 2)$ is strictly positive.
- **Lean counterexample**: `Papers.arxiv_2211_11377.errata_intpsi_zero_exponent_counterexample` (and `Papers.arxiv_2211_11377.not_integral_ball_yzTestPsi_rpow_zero_le` in [`TestFunction.lean`](Papers/arxiv_2211_11377/TestFunction.lean)).
- **Formalized statement**: `Papers.arxiv_2211_11377.integral_ball_yzTestPsi_rpow_approx` and `Papers.arxiv_2211_11377.integral_ball_yzTestPsi_rpow_approx_one` establish the two-sided comparability for every $b > 0$ (in particular $b \in (0, 2]$).

---

### 3. Omitted Nonnegativity of the Subsolution in Lemma 5

- **Source location**: `20221121_LaiSchiavone.tex`, Appendix A, lines 2523–2553 (`arXiv:2211.11377v1`), generalizing Lemmas 3.1, 3.1', and 3.2 of T.-T. Li and Y. Zhou, *Discrete Contin. Dyn. Syst.* **1** (1995), 503–520.
- **Source statement**: Lemma 5 considers $h, k \colon [0, +\infty) \to \mathbb{R}$ satisfying $a(t) h''(t) + h'(t) \le b(t) N(h(t))$ and $a(t) k''(t) + k'(t) \ge b(t) N(k(t))$ for $t \ge 0$, where $a(t), b(t) > 0$ for $t \ge 0$ and $N(p) > 0$, $N'(p) > 0$ for $p > 0$, without restricting the sign of $h(t)$ (or the behavior of $N$ on $(-\infty, 0]$).
- **Note**: In Li–Zhou (1995), $N(p) = |p|^{1 + \alpha}$ (or $N$ is strictly increasing on $[0, \infty)$ and applied to nonnegative functions $h \ge 0$). If $N \colon \mathbb{R} \to \mathbb{R}$ satisfies $N(p) > 0$ and $N'(p) > 0$ for all $p > 0$ (for example $N(p) = p^2$, or the paper's even Orlicz profile $\Upsilon_\gamma(p)$) and $h$ takes negative values, then $N(h(t)) > N(k(t))$ can hold even when $h(t) < k(t)$, allowing $h'$ to overtake $k'$. Explicitly, with $a(t) = 1$, $b(t) = 2000$, $N(p) = p^2$, $h(t) = -\frac{1}{4} + 2t^2 - 2t^3$, and $k(t) = 0$, all hypotheses hold on $[0, +\infty)$ with $h(0) = -\frac{1}{4} < 0 = k(0)$ and $h'(0) = 0 \le k'(0)$, yet $h'(3/5) = \frac{6}{25} > 0 = k'(3/5)$. In all applications in Appendix A (`h = J`, `h = \overline{K}`, `h = 0`, `h = \overline{J}`), the subsolution satisfies $h(t) \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2211_11377.errata_comparison_subsolution_sign_counterexample` (and `ODE.exists_secondOrder_comparison_neg_counterexample`).
- **Formalized statement**: `ODE.secondOrder_comparison_of_nonneg` and `ODE.secondOrder_comparison_of_nonneg_of_hasDerivAt` add `∀ t ∈ Ico 0 T, 0 ≤ h t` (with `StrictMonoOn N (Ici 0)`) and establish both $h'(t) < k'(t)$ and $h(t) < k(t)$ on $(0, T)$.

---

### Proof-Level Formalization Notes (No Statement Change Required)

In Appendix A (lines 2574–2791), Lemma 4 itself holds as stated on finite existence intervals $[0, T)$ (`ODE.liZhou_blowup_lifespan_le` and `ODE.not_global_liZhou_blowup`), with two minor proof-level adaptations in the formalization, plus one standard solution-class convention:

1. Line 2575 contains a typographical slip (`If indeed I(0)=0` in place of `If indeed I'(0)=0`); moreover, shifting the initial time to $t_0 > 0$ when $I'(0) = 0$ would make $t_0$ depend on the function $I$ unless quantified uniformly, and line 2705 contains a typographical `N(K(t))` for `N(\overline{K}(t))`.
2. On lines 2755–2768 (case $0 < \lambda \le 1$), in the $\lambda = 1$ branch the transformed damping coefficient $b(t) = 1 - e^{-t}$ (line 2761) vanishes at $t = 0$ ($b(0) = 1 - e^0 = 0$; whereas in the $0 < \lambda < 1$ branch $b(t) = (1 - \lambda)(1 + t)^{-\lambda/(1 - \lambda)}[1 - \lambda(1 + t)^{-1/(1 - \lambda)}]$ has $b(0) = (1 - \lambda)^2 > 0$), so the strict inequality $0 < b(t)$ on line 2767 holds at $t > 0$ rather than at $t = 0$ when $\lambda = 1$. Similarly, the rescaled ODEs on lines 2695 and 2779 invoke auxiliary solutions $\overline{K}, \overline{J}$ on arbitrary intervals without appealing to an ODE existence step. In `ODE.liZhou_blowup_lifespan_le`, both steps are bypassed directly by an explicit unit-time exponential integrating factor (`liouville_timeChange`) followed by comparison against an explicit algebraic barrier $w(s) = \frac{1}{2}(1 - \eta s)^{-2/\beta_0}$ (`exists_blowup_barrier`), proving Lemma 4 with uniform constants under standard Lean axioms.
3. In [`EulerSystem.lean`](Papers/arxiv_2211_11377/EulerSystem.lean), `IsDampedEulerSolution` makes explicit the standard boundedness convention for classical $C^1$ solutions on compact time slabs $[0, T_0] \times \mathbb{R}^n$ ($0 < T_0 < T$), which is satisfied by all Kato–Majda local solutions constructed in [`LocalExistence.lean`](Papers/arxiv_2211_11377/LocalExistence.lean) and ensures unconditional finite speed of propagation.

## Source & Attribution

- **Title**: *Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces techniques*
- **Author(s)**: Ning-An Lai, Nico Michele Schiavone
- **Copyright**: Copyright © 2022 Ning-An Lai, Nico Michele Schiavone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.11377 (`arXiv:2211.11377v1`, dated 2022-11-21); DOI: https://doi.org/10.1007/s00028-023-00918-7; *J. Evol. Equ.* **23** (2023), 65.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled definition, lemma, proposition, and theorem in `20221121_LaiSchiavone.tex` (Sections 1–6 and Appendix A, `arXiv:2211.11377v1`) under standard Lean axioms, with zero `sorry`s and zero external axioms:

- **Classical damped compressible Euler system & local well-posedness (Sections 1 and 3)**: Classical $C^1([0, T) \times \mathbb{R}^n)$ positive-density solutions (`IsDampedEulerSolution`, including standard boundedness on compact time slabs $[0, T_0] \times \mathbb{R}^n$), lifespan $T_\varepsilon \in \mathrm{WithTop}\,\mathbb{R}$ (`eulerLifespan`), equivalence with the symmetric hyperbolic $(\theta, u)$ system (Equation (3.1)), local-in-time $C^1$ existence via the Kato–Majda quasilinear symmetric hyperbolic theorem (`dampedEuler_local_existence`), exact parameter scaling $(A, \overline{\rho}) \mapsto (1 / \gamma, 1)$ (`isDampedEulerSolution_rescale_iff`, `eulerLifespan_rescale`), and finite speed of propagation (`dampedEuler_finite_speed_of_propagation`).
- **Nonlinear damped wave reformulation (Subsection 3.1)**: Energy (Equation (3.7)) and weak (Equation (3.10)) integral formulations for $\rho - 1$.
- **Orlicz space foundations and specialized profiles (Section 4)**: General Orlicz dual-modular norms, norm equivalence $\lVert u \rVert_{L^\Phi} \le \lVert u \rVert_{(L^\Phi)} \le 2 \lVert u \rVert_{L^\Phi}$ (`luxemburgNorm ≤ orliczNorm ≤ 2 * luxemburgNorm`), and Orlicz–Hölder inequality (`PaperLib.MeasureTheory.Function.OrliczNorm`, Lemma 1), together with the specialized $N$-function $\Upsilon_\gamma$, auxiliary profile $\Xi_\gamma$, super-/sub-multiplicativity (Lemma 2), scaled Luxemburg norm estimate (Lemma 3), and two-sided pressure remainder bound $R(\rho - 1) \approx \Upsilon_\gamma(\rho - 1)$.
- **Yordanov–Zhang test functions, nonlinear Orlicz estimate, and functional ODE (Subsections 5.1–5.2)**: Radial Helmholtz eigenfunction $\phi$, damped test function $\psi(t, x) = e^{-t} \phi(x)$, positive-semidefinite Hessian trace $\mathrm{tr}[(\rho u \otimes u)\nabla^2 \psi] \ge 0$, ball $L^b$ estimates (Equation (5.4) for $b > 0$), Orlicz–Hölder nonlinear estimate (Subsection 5.2) for all $\gamma > 1$, weighted density functional $F(t) = \int (\rho - 1)\psi \, \mathrm{d}x$, and its exact second-order ODE (Subsection 5.1).
- **Li–Zhou two-power blow-up theory (Subsection 5.3 and Appendix A)**: Second-order differential comparison (Lemma 5, with the required nonnegativity hypothesis on the subsolution; see `## Formalization Notes`), strict convexity/positivity lemma (Lemma 6), and the two-power Li–Zhou blow-up and lifespan bound (Lemma 4, proved in `PaperLib.Analysis.ODE.LiZhouBlowup`).
- **Main results (Sections 2, 5.3, and 6)**:
  - **Theorem 1 (`Papers.arxiv_2211_11377.thm1`)**: For $n \in \{1, 2, 3\}$, $\gamma > 1$, $\lambda > 1$, $\mu \ge 0$, $R > 0$, and smooth compactly supported initial perturbations $\rho_0, u_0 \in C_c^\infty(\mathbb{R}^n)$ supported in $\{\lVert x \rVert \le R\}$ satisfying $\int \rho_0 \phi > 0$ and $\int u_0 \cdot \nabla\phi > 0$, there exist $\varepsilon_0 > 0$ and $C > 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$, $0 < T_\varepsilon < \infty$ and
    $$T_\varepsilon \le \begin{cases} C \varepsilon^{-2 / (3 - n)} & \text{if } n \in \{1, 2\}, \\ \exp(C \varepsilon^{-1}) & \text{if } n = 3. \end{cases}$$
    Includes explicit dimension specializations (`thm1_dim1`, `thm1_dim2`, `thm1_dim3`), undamped specialization $\mu = 0$ (`thm1_undamped`), general $(A, \overline{\rho}, R)$ version (`thm1_general`), and a concrete smooth compactly supported witness (`thm1_witness`).
  - **Theorem 2 (`Papers.arxiv_2211_11377.thm2`)**: For $n \in \{1, 2\}$, $\gamma > 1$, $\lambda = 1$, $0 \le \mu \le 3 - n$, $R > 0$, and smooth compactly supported initial perturbations satisfying the same positivity conditions, there exist $\varepsilon_0 > 0$ and $C > 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$, $0 < T_\varepsilon < \infty$ and
    $$T_\varepsilon \le \begin{cases} C \varepsilon^{-2 / (3 - n - \mu)} & \text{if } 0 \le \mu < 3 - n, \\ \exp(C \varepsilon^{-1}) & \text{if } \mu = 3 - n. \end{cases}$$
    Includes subcritical, critical, and undamped specializations (`thm2_subcritical`, `thm2_critical`, `thm2_undamped`) and a concrete 2D witness (`thm2_witness`).

## Section-to-Module Map

All paper-specific declarations are isolated in `namespace Papers.arxiv_2211_11377` and exported by [`Papers/arxiv_2211_11377.lean`](Papers/arxiv_2211_11377/).

| Paper section / items | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1, Sec. 3 (Eqs. (1.1), (1.2), (3.1), (3.2)) | [`EulerSystem.lean`](Papers/arxiv_2211_11377/EulerSystem.lean) | `IsDampedEulerSolution`, `eulerLifespan`, `isDampedEulerSolution_iff_rmain`, `dampedEuler_finite_speed_of_propagation` |
| Sec. 3 (lines 1413–1433) | [`LocalExistence.lean`](Papers/arxiv_2211_11377/LocalExistence.lean) | `thetaInitPerturbation`, `dampedEuler_local_existence`, `exists_eps_dampedEuler_local_existence`, `dampedEuler_local_existence_bump_3d` |
| Subsec. 3.1 (Eqs. (3.7), (3.10)) | [`WaveReformulation.lean`](Papers/arxiv_2211_11377/WaveReformulation.lean) | `eulerDampingCoeff`, `dampedEuler_wave_energy_formulation`, `dampedEuler_wave_weak_formulation` |
| Sec. 4 (Lemma 1) | `PaperLib.MeasureTheory.Function.OrliczNorm` | `MeasureTheory.orliczNorm`, `MeasureTheory.orliczNorm_le_two_mul_luxemburgNorm`, `MeasureTheory.abs_integral_mul_le_orliczNorm` |
| Sec. 4 (Eqs. (3.8), (4.4)–(4.9), Lemmas 2–3) | [`OrliczProfile.lean`](Papers/arxiv_2211_11377/OrliczProfile.lean) | `orliczUpsilon`, `orliczXi`, `orliczUpsilon_supermultiplicative`, `luxemburgNorm_le_of_integral_orliczUpsilon_le`, `eulerPressureRem_approx_orliczUpsilon` |
| Subsec. 5.1 (test functions $\phi, \psi$, Eq. (5.4)) | [`TestFunction.lean`](Papers/arxiv_2211_11377/TestFunction.lean) | `yzTestPhi`, `yzTestPsi`, `trace_outer_hessian_yzTestPsi_nonneg`, `integral_ball_yzTestPsi_rpow_approx` |
| Subsec. 5.2 (Orlicz–Hölder nonlinear estimates) | [`NonlinearEstimate.lean`](Papers/arxiv_2211_11377/NonlinearEstimate.lean) | `effectiveUpsilon`, `integral_orliczUpsilon_yzTestPsi_ge`, `integral_eulerPressureRem_yzTestPsi_ge` |
| Subsec. 5.1–5.3 (weighted density functional $F$ and ODE) | [`FunctionalODE.lean`](Papers/arxiv_2211_11377/FunctionalODE.lean) | `yzFunctional`, `yzFunctional_secondOrder_ode`, `multiplier_integral_lower_bound_and_pos`, `liZhou_lifespan_le_of_damped_two`, `exists_datapositivity_bump` |
| Subsec. 5.3, App. A (Lemmas 4–6) | `PaperLib.Analysis.ODE.LiZhouBlowup` | `ODE.secondOrder_comparison_of_nonneg`, `ODE.secondOrder_secondDeriv_pos`, `ODE.IsTwoPowerGrowth`, `ODE.liZhou_blowup_lifespan_le`, `ODE.not_global_liZhou_blowup` |
| Sec. 2, Subsec. 5.3 (Theorem 1, Remark 2.1) | [`Theorem1.lean`](Papers/arxiv_2211_11377/Theorem1.lean) | `scatteringMultiplier`, `thm1`, `thm1_dim1`, `thm1_dim2`, `thm1_dim3`, `thm1_undamped`, `isDampedEulerSolution_rescale_iff`, `thm1_general`, `thm1_witness` |
| Sec. 2, Sec. 6 (Theorem 2, Liouville transform) | [`Theorem2.lean`](Papers/arxiv_2211_11377/Theorem2.lean) | `scaleInvMultiplierM`, `critMultiplierL`, `critMultiplierVarpi`, `liouvilleFunctional`, `thm2`, `thm2_subcritical`, `thm2_critical`, `thm2_undamped`, `thm2_witness` |
| Statement discrepancies (Eq. (1.2), Eq. (5.4), Lemma 5) | [`Errata.lean`](Papers/arxiv_2211_11377/Errata.lean), `## Formalization Notes` | `errata_data_compact_support_incompatibility`, `errata_data_support_counterexample`, `errata_intpsi_zero_exponent_counterexample`, `errata_comparison_subsolution_sign_counterexample` |
