# The Aronsson Equation for Absolute Minimizers of Supremal Functionals in Carnot–Carathéodory Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Theorem 3.1** and all supporting propositions and lemmas from Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, *"The Aronsson equation for absolute minimizers of supremal functionals in Carnot–Carathéodory spaces"* (`arXiv:2202.14008v1`).

## Formalization Notes

The notes below record three statement discrepancies identified during the formalization of Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, *"The Aronsson equation for absolute minimizers of supremal functionals in Carnot–Carathéodory spaces"* (`main.tex`, `arXiv:2202.14008v1`), together with the explicit continuity and boundary-regularity convention used for `IsAbsoluteMinimizer`. For the first three items, a compiling Lean 4 counterexample on genuine Carnot–Carathéodory spaces satisfying all standing assumptions `(X1)`, `(X2)`, `(f1)`, and `(f2)` is formalized in `Papers/arxiv_2202_14008/Errata.lean`, alongside the amended statement used in the main formalization.

---

### 1. Unit-interval `[0, 1]` subunit parametrization in the Carnot–Carathéodory distance

- **Source location**: `main.tex` (`arXiv:2202.14008v1`), Section 1, line 146:
  > $d_X(x,y):=\inf\left\{\int_0^1|\dot{\gamma}(t)|dt\,:\,\gamma:[0,1]\longrightarrow U\text{ is subunit, }\gamma(0)=x\text{ and }\gamma(1)=y\right\}$,
  where a curve is *subunit* whenever it is horizontal with $\sum_{j=1}^m a_j^2(t) \le 1$ for a.e. $t\in[0,\delta]$.
- **Note**: Because the speed constraint $\sum_{j=1}^m a_j^2(t) \le 1$ is coupled to the fixed time interval $[0, 1]$, any subunit curve $\gamma : [0, 1] \to U$ has length at most $1$. Consequently, whenever two points have Carnot–Carathéodory distance strictly greater than $1$, the infimum over curves defined on $[0, 1]$ is over the empty set ($+\infty$), so $d_X$ is not finite on all pairs of points in $U$.
- **Lean counterexample (`Papers/arxiv_2202_14008/Errata.lean`)**:
  - `Papers.arxiv_2202_14008.stdFrame1D` on $U = \mathbb{R}^1$ satisfies `(X1)` and `(X2)` (`conditionX1_stdFrame1D_univ`, `conditionX2_stdFrame1D_univ`).
  - `Papers.arxiv_2202_14008.literalUnitSubunitEDist_eq_top_of_gt_one` proves that for any $x, y \in \mathbb{R}^1$ with $\|x - y\| > 1$ (e.g. $x = 0$, $y = 2$), the literal unit-interval infimum `literalUnitSubunitEDist` equals $\top$.
- **Amended definition (`Papers/arxiv_2202_14008/CarnotDefs.lean`)**:
  - `Papers.arxiv_2202_14008.IsSubunitCurve` and `Papers.arxiv_2202_14008.ccEDist` allow arbitrary finite time horizons $T \ge 0$ (equivalently, unnormalized Lipschitz horizontal curves on $[0, 1]$).

---

### 2. Reflection of the Hamiltonian in the viscosity supersolution definition

- **Source location**: `main.tex` (`arXiv:2202.14008v1`), Section 2.4, line 691 (and Section 3, Step 1, line 713):
  > We say that $u\in C(U)$ is a *viscosity supersolution* to the Aronsson equation $A_f[u]=0$ in $U$ if $-u$ is a viscosity subsolution to the Aronsson equation $A_f[u]=0$ in $U$.
- **Note**: For a general Hamiltonian $f(x, s, p)$ depending on $s$ or lacking evenness in $p$, $A_f[-\phi]{}(x_0) = -A_f[\phi]{}(x_0)$ does not hold; instead $A_{\tilde{f}}[-\phi]{}(x_0) = -A_f[\phi]{}(x_0)$ holds for the reflected Hamiltonian $\tilde{f}(x, s, p) := f(x, -s, -p)$. Without reflecting $f$, an absolute minimizer $u$ of $f$ can fail to have $-u$ be a viscosity subsolution of $A_f[-u] = 0$.
- **Lean counterexample (`Papers/arxiv_2202_14008/Errata.lean`)**:
  - On $U = B(0, 2) = (-2, 2) \subset \mathbb{R}^1$ (`errataDomain`) with `stdFrame1D` and $f(x, s, p) = (p_0 - x_0)^2$ (`errataHamiltonian`), `conditionX1_stdFrame1D_errataDomain`, `conditionX2_stdFrame1D_errataDomain`, `conditionF1_errataHamiltonian`, and `conditionF2_errataHamiltonian` verify all standing hypotheses.
  - `Papers.arxiv_2202_14008.errata_unreflected_supersolution_counterexample` proves that $u(x) = \frac{1}{2} x_0^2$ (`errataMinimizer`) is an absolute minimizer (`isAbsoluteMinimizer_errataMinimizer`) and viscosity solution (`isViscositySolution_errataMinimizer`), whereas `-u` fails to be a viscosity subsolution of the unreflected equation $A_f[-u] \le 0$ (`not_isViscositySubsolution_neg_errataMinimizer`, since $A_f[-u]{}(x_0) = 32 > 0$ at $x_0 = \text{EuclideanSpace.single } 0\ 1$ via `aronssonEval_neg_errataMinimizer_eq_32`).
- **Amended definition and theorem (`Papers/arxiv_2202_14008/AronssonDefs.lean`, `Papers/arxiv_2202_14008/MainTheorem.lean`)**:
  - `Papers.arxiv_2202_14008.IsViscositySupersolution` uses the standard test-from-below inequality $0 \le A_f[\phi]{}(x_0)$, and `isViscositySupersolution_iff_neg_subsolution_reflect` proves equivalence with $-u$ being a viscosity subsolution for `reflectHamiltonian f` (`(x, s, p) ↦ f (x, -s, -p)`).

---

### 3. Spatial dependence of the affine shift in the Step 4 change of variables

- **Source location**: `main.tex` (`arXiv:2202.14008v1`), Section 3, Step 4, lines 803–858:
  > $g(x,s,p):=f(x,u(0)+q\cdot x+G(s),q\cdot C(0)^T+G'(s)p)$
  with $u(x) = u(0) + q \cdot x + G(\bar{u}(x))$ and $\phi(x) = \phi(0) + q \cdot x + G(\bar{\phi}(x))$ (lines 805, 810, 813, 842–856).
- **Note**: Setting $\theta(x) = u(0) + q \cdot x$ gives $X\theta(x) = q \cdot C(x)^T$, which equals $q \cdot C(0)^T$ at $x = 0$ but differs from $q \cdot C(0)^T$ for $x \neq 0$ whenever the vector fields $X_1, \dots, X_m$ depend on $x$. Consequently, for spatially varying $X$, the identity $g(x, \bar{v}(x), X\bar{v}(x)) = f(x, v(x), Xv(x))$ fails for $x \neq 0$, $\bar{u}$ need not be an absolute minimizer for $g$ on any neighborhood of $0$, and $A_g[\bar{\phi}]{}(0)$ does not equal $G'(0) A_f[\phi]{}(0)$ because the $x$-derivatives of $C(x)$ contribute to $A_g[\bar{\phi}]{}(0)$.
- **Lean counterexample (`Papers/arxiv_2202_14008/Errata.lean`)**:
  - On $U = B(0, 1/8) = (-1/8, 1/8) \subset \mathbb{R}^1$ (`step4ErrataDomain`) with $X_1(x) = (1 + x_0) e_0$ (`step4ErrataFrame`), $f(x, s, p) = p_0^2$ (`step4ErrataF`), $u(x) = 0$ (`step4ErrataU`), and $\phi(x) = x_0 - x_0^2$ (`step4ErrataPhi`), all standing assumptions hold (`conditionX1_step4ErrataFrame`, `conditionX2_step4ErrataFrame`, `conditionF1_step4ErrataF`, `conditionF2_step4ErrataF`), $u$ is an absolute minimizer (`isAbsoluteMinimizer_step4ErrataU`), and $A_f[\phi]{}(0) = 4$ (`aronssonEval_step4ErrataPhi_zero`).
  - `Papers.arxiv_2202_14008.errata_step4_counterexample` proves that with the literal constant shift $q \cdot C(0)^T = -e_0$ and $G(s) = s + s^2/2$ (`step4ErrataLitHamiltonian`), $g(x, \bar{\phi}(x), X\bar{\phi}(x)) \neq f(x, \phi(x), X\phi(x))$ for every $x \in U \setminus \{0\}$ (`step4ErrataLitHamiltonian_ne_step4ErrataF`), $A_g[\bar{\phi}]{}(0) = 0 \neq 4 = G'(0) A_f[\phi]{}(0)$ (`aronssonEval_step4ErrataLitHamiltonian_phiBar_zero`), and $\bar{u}(x) = \sqrt{1 + 2x_0} - 1$ (`step4ErrataUBar`) is not an absolute minimizer for $g$ on any open neighborhood of $0$ (`not_isAbsoluteMinimizer_step4ErrataUBar`).
- **Amended construction (`Papers/arxiv_2202_14008/Step4Transform.lean`)**:
  - `Papers.arxiv_2202_14008.step4Hamiltonian` replaces the frozen vector $q \cdot C(0)^T$ with $X\theta(x) = \text{classicalXGrad } X\, \theta\, x$ where $\theta(x) = u(0) + \langle q, x \rangle$, preserving $g(x, \bar{v}(x), X\bar{v}(x)) = f(x, v(x), Xv(x))$ identically on a neighborhood of $0$ and restoring all Step 4 conclusions (`exists_step4_monotone_hamiltonian`, `exists_step4_competitor_ineq`).

---

### 4. Continuous representative and boundary regularity in `IsAbsoluteMinimizer`

- **Source location**: `main.tex` (`arXiv:2202.14008v1`), Section 2.2, line 252 (and Section 2.4, lines 655–663):
  > Therefore, in the following we identify $u \in W^{1,\infty}_{X,\text{loc}}(U)$ with its continuous representative.
  and $F(u, V) \le F(v, V)$ for any $V \Subset U$ and $v \in W_X^{1,\infty}(V)$ with $v|_{\partial V} = u|_{\partial V}$.
- **Note**: Because Lean formalizes functions pointwise on $\mathbb{R}^n$ while `MemWX1p X V ⊤ v` constrains only the restriction `volume.restrict V` (which ignores the measure-zero boundary `frontier V` of an open set `V`), omitting boundary continuity of competitors `v` would allow arbitrary redefinition on `frontier V` without affecting `supremalFunctional X f v V`. Explicitly requiring `ContinuousOn u U` and `ContinuousOn v (closure V)` in `Papers.arxiv_2202_14008.IsAbsoluteMinimizer` (`Papers/arxiv_2202_14008/AronssonDefs.lean`) matches `main.tex` line 252, makes `Set.EqOn v u (frontier V)` pointwise well-defined, and strengthens `main_theorem`.

## Source & Attribution

- **Title**: *The Aronsson equation for absolute minimizers of supremal functionals in Carnot–Carathéodory spaces*
- **Author(s)**: Andrea Pinamonti, Simone Verzellesi, Changyou Wang
- **Copyright**: Copyright © 2022 Andrea Pinamonti, Simone Verzellesi, Changyou Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.14008 (`arXiv:2202.14008v1`); DOI: https://doi.org/10.1112/blms.12773; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers/arxiv_2202_14008/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Coverage**: Formalizes all compiled mathematical definitions, propositions, lemmas, and theorems of `main.tex` (`arXiv:2202.14008v1`), including Propositions 2.1, 2.2, 2.5, 2.6, and 2.8, Lemmas 2.3, 2.4, 2.7, and 3.2, and Theorem 3.1 (`Papers.arxiv_2202_14008.main_theorem`), together with formal counterexamples and amended statements in `Papers/arxiv_2202_14008/Errata.lean` (see `## Formalization Notes`).

## Section-to-Module Map

All declarations live inside `namespace Papers.arxiv_2202_14008`.

| Paper Section | Source Reference | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §1 & §2.1–2.2 Preliminaries & CC spaces | `main.tex` lines 139–185, 209–252 | `Papers/arxiv_2202_14008/CarnotDefs.lean` | `coeffMatrix`, `classicalXGrad`, `horizHessian`, `IsHorizontalCurveOn`, `IsSubunitCurve`, `ccEDist`, `ccDist`, `IsCarnotSpace`, `ConditionX1`, `ConditionX2`, `HasWeakXGradOn`, `MemWX1p`, `MemWX1pLoc`, `IsC1XOn`, `IsC2XOn`, `IsXLipschitzOn`, `IsXLipschitzOn.continuousOn` |
| §2.2 Hörmander's theorem | `main.tex` lines 253–269 (Prop. 2.1) | `Papers/arxiv_2202_14008/HormanderJet.lean`, `Papers/arxiv_2202_14008/Hormander.lean` | `SatisfiesHormanderStep`, `proposition_hormander_carnot`, `conditionX1_of_satisfiesHormanderStep` |
| §2.3 Weak horizontal subgradient | `main.tex` lines 463–518, 937–963 (Prop. 2.2, Lemmas 2.3–2.4) | `Papers/arxiv_2202_14008/ConvexSubgradientLemmas.lean`, `Papers/arxiv_2202_14008/Subgradient.lean` | `IsQuasiconvex`, `iInter_closure_image_ball_subset_limitSetAvoid`, `iInter_closure_convexHull_closure_subset`, `IsLebesguePoint`, `IsAdmissibleNullSet`, `subgradient`, `proposition_equivalenza` |
| §2.3 Horizontal mollification & curve differentiability | `main.tex` lines 520–650 (Props. 2.5–2.6, Lemma 2.7) | `Papers/arxiv_2202_14008/HorizontalSobolev.lean`, `Papers/arxiv_2202_14008/HorizontalCurveDiff.lean`, `Papers/arxiv_2202_14008/Subgradient.lean` | `mollifyScalar`, `mollifyVec`, `hasWeakXGradOn_unique_ae`, `tendstoUniformlyOn_mollifyScalar`, `exists_friedrichs_commutator_modulus`, `exists_friedrichs_commutator_modulus_of_locallyLipschitzOn`, `proposition_derivabilitaac`, `proposition_derivabilitaacc1`, `lemma_sublevel` |
| §2.4 Supremal functionals & viscosity solutions | `main.tex` lines 653–701 (Prop. 2.8) | `Papers/arxiv_2202_14008/AronssonDefs.lean`, `Papers/arxiv_2202_14008/ConvexSubgradientLemmas.lean` | `ConditionF1`, `ConditionF2`, `reflectHamiltonian`, `supremalFunctional`, `IsAbsoluteMinimizer`, `IsHorizontallyElliptic`, `aronssonOp`, `aronssonEval`, `isHorizontallyElliptic_aronssonOp`, `IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution`, `isViscositySupersolution_iff_neg_subsolution_reflect`, `quasiconvex_inner_gradient_nonpos_of_contDiff` |
| §3 Steps 2–3: Crandall Hamilton–Jacobi family | `main.tex` lines 720–800 (Lemma 3.2) | `Papers/arxiv_2202_14008/MethodOfCharacteristics.lean`, `Papers/arxiv_2202_14008/CrandallStep.lean` | `exists_crandall_hj_family`, `lemma_crandall`, `exists_taylor_lower_bound_crandall`, `competitorNbd` |
| §3 Step 4: Nonlinear change of variable | `main.tex` lines 802–862 (competitor inequality) | `Papers/arxiv_2202_14008/WeakChainRule.lean`, `Papers/arxiv_2202_14008/Step4Transform.lean` | `hasWeakXGradOn_comp_contDiffOn`, `step4Poly`, `step4Inv`, `step4ShiftVec`, `step4ShiftFun`, `step4Hamiltonian`, `exists_step4_monotone_hamiltonian`, `exists_step4_competitor_ineq` |
| §3 Steps 1 & 5: Theorem 3.1 | `main.tex` lines 706–718, 863–931 (Thm. 3.1) | `Papers/arxiv_2202_14008/MainTheorem.lean` | `exists_cutoff_extension_ball`, `not_viscositySubsolution_at_zero`, `isViscositySubsolution_of_isAbsoluteMinimizer`, `isViscositySupersolution_of_isAbsoluteMinimizer`, `main_theorem` |
| Source clarifications & counterexamples | `main.tex` lines 146, 691, 803–858 | `Papers/arxiv_2202_14008/Errata.lean` | `literalUnitSubunitEDist_eq_top_of_gt_one`, `errata_unreflected_supersolution_counterexample`, `errata_step4_counterexample` |
