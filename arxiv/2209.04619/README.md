# Formalization of `arXiv:2209.04619`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Calamai and G. Infante, *"On fourth order retarded equations with
functional boundary conditions: a unified approach"* (`arXiv:2209.04619`, DOI
`10.3934/dcdss.2023006`).

## Formalization Notes

The following discrepancies in the compiled source text (`main.tex`,
corresponding to A. Calamai and G. Infante, *On fourth order retarded equations with functional
boundary conditions: a unified approach*, `arXiv:2209.04619`, DOI `10.3934/dcdss.2023006`) were
identified during formalization and resolved with explicit counterexamples and amended formulations.

### 1. Boundary Basis Polynomial $\gamma_3(t)$ for $j = 1$ (Section 3.1, `main.tex` line 490)

- **Source statement**: In Section 3.1 ("The case $j = 1$ in `\eqref{eq-fbc-all}`", `main.tex`
  lines 483–490), the boundary basis function solving
  $$u^{(4)}(t) = 0 \quad (t \in [0, 1]), \qquad u(0) = u'(0) = u''(0) = 0, \qquad u'(1) = 1$$
  is printed as $\gamma_3(t) = \frac{1}{2} t^3$.
- **Note**: Differentiating $u(t) = \frac{1}{2} t^3$ gives $u'(t) = \frac{3}{2} t^2$, so
  $u'(1) = \frac{3}{2} \ne 1$.
- **Formalized counterexample**: `Papers.arxiv_2209_04619.not_solves_bc1_gamma3_source_typo` in
  [GreenOperator.lean](Papers/arxiv_2209_04619/GreenOperator.lean) proves `deriv (fun t : ℝ ↦ t ^ 3 / 2) 1 ≠ 1`.
- **Formalization**: The unique polynomial solving $u^{(4)} = 0$, $u(0) = u'(0) = u''(0) = 0$, and
  $u'(1) = 1$ is $\gamma_{1, 3}(t) = \frac{1}{3} t^3$, implemented in `boundaryPoly 1 3`
  ([GreenKernels.lean](Papers/arxiv_2209_04619/GreenKernels.lean)) and proved to satisfy the boundary value problem and
  uniqueness in `iteratedDerivWithin_boundaryPoly_three_one` and
  `eqOn_boundaryPoly_three_of_solves`.

### 2. Upper Branch of Green's Function $k(t, s)$ for $j = 2$ (Section 3.1, `main.tex` line 513)

- **Source statement**: In Section 3.1 ("The case $j = 2$ in `\eqref{eq-fbc-all}`", `main.tex`
  lines 501–515), the Green's kernel for
  $$-u^{(4)}(t) = y(t) \quad (t \in [0, 1]), \qquad u(0) = u'(0) = u''(0) = u''(1) = 0$$
  is printed as
  $$k(t, s) = \frac{1}{6} \begin{cases}
    t^3 (1 - s)^2, & 0 \le t \le s \le 1, \\
    s (-t^3 + 3 t^2 - 3 s t + s^2), & 0 \le s \le t \le 1.
  \end{cases}$$
- **Note**: Along the diagonal $t = s \in (0, 1)$, the upper branch evaluates to
  $\frac{1}{6} s^3 (1 - s)^2$, whereas the lower branch evaluates to
  $\frac{1}{6} s (-s^3 + 3 s^2 - 3 s^2 + s^2) = \frac{1}{6} s^3 (1 - s)$. Because
  $s^3 (1 - s)^2 \ne s^3 (1 - s)$ for $s \in (0, 1)$, the printed kernel is discontinuous along
  the diagonal, fails to produce $C^2([0, 1], \mathbb{R})$ solutions for continuous forcing $y$
  (for example $y(s) = 1$), and violates $u''(1) = 0$ (which requires
  $c_2(s) = (1 - s)^{3 - 2} = 1 - s$ rather than $(1 - s)^2$).
- **Formalized counterexamples**: In [GreenOperator.lean](Papers/arxiv_2209_04619/GreenOperator.lean),
  `not_continuousOn_bc2GreenKernelSourceTypo` proves that `bc2GreenKernelSourceTypo` is not
  continuous on $[0, 1] \times [0, 1]$, and `not_solves_homogBVP_bc2GreenKernelSourceTypo` proves
  that $u(t) = \int_0^1 k_{\mathrm{typo}}(t, s)\,ds$ (corresponding to $y \equiv 1$) fails to be
  $C^2([0, 1], \mathbb{R})$ and fails to satisfy the homogeneous boundary value problem.
- **Formalization**: Replacing $(1 - s)^2$ by $(1 - s)$ in the upper branch $0 \le t \le s \le 1$ gives
  $k_2(t, s) = \bigl(t^3 (1 - s) - \max(t - s, 0)^3\bigr) / 6$ (`greenKernel 2` in
  [GreenKernels.lean](Papers/arxiv_2209_04619/GreenKernels.lean)), which is jointly continuous (`continuous_greenKernel 2`),
  nonnegative on $[0, 1]^2$ (`greenKernel_nonneg 2`), and yields the unique $C^4([0, 1], \mathbb{R})$
  solution of $-u^{(4)} = y$ with $u(0) = u'(0) = u''(0) = u''(1) = 0$
  (`contDiffOn_four_greenIntegral 2`, `neg_iteratedDerivWithin_four_greenIntegral 2`, and
  `eqOn_greenIntegral_of_solves_homogBVP 2` in [GreenOperator.lean](Papers/arxiv_2209_04619/GreenOperator.lean)).

### 3. Sign of the Boundary Functional $B[u]$ in Example 4.1 for Large Radii $\rho$ (Section 4, `main.tex` lines 602, 613)

- **Source statement**: In Section 4, Example 4.1 (, , `main.tex`
  lines 601–619), with $r = 1/2$, initial datum $\psi(t) = 1 - \cos t$ on $[-1/2, 0]$, prolonged
  datum $\widehat\psi_3(t) = \frac{1}{2} t^2$ on $[0, 1]$, and boundary functional
  $$B[u] = \frac{1}{1 + (u(1/2))^2} + \int_{-1/2}^1 t^3 (u''(t))^2\,dt,$$
  the text states for every $\rho \in (0, +\infty)$ that one may take the lower bound
  $\underline{\eta}_\rho = \frac{1}{1 + \rho^2} > 0$ for $B[u]$ on $\partial K_{\widehat\psi_3, \rho}$
  (and also writes $\underline{\delta}_\rho(t) = t$ globally on $\|\phi\|_{[-1/2, 0], 2} \le \rho + 1$).
- **Note**: On $[-1/2, 0)$, the weight $t^3$ is strictly negative while every
  $u \in \overline{K}_{\widehat\psi_3, \rho}$ satisfies $u''(t) = \widehat\psi_3''(t) = \cos t$,
  contributing the fixed negative integral
  $$\int_{-1/2}^0 t^3 \cos^2 t\,dt < -\frac{1}{128} < 0.$$
  For sufficiently large $\rho > 0$, choosing $u = \widehat\psi_3 + w \in \partial K_{\widehat\psi_3, \rho}$
  with $w \in K_0$ supported near $t = 0$ where $t^3$ is tiny while $u(1/2)$ is large makes the first
  term $\frac{1}{1 + (u(1/2))^2}$ smaller than $\frac{1}{128}$ while $\int_0^1 t^3 (u''(t))^2\,dt$
  remains negligible, yielding $B[u] < 0 < \frac{1}{1 + \rho^2}$. (In addition, on the full norm
  ball $\|\phi\|_{[-1/2, 0], 2} \le \rho + 1$ where $\phi(0)$ may be negative, the sharp global
  lower minorant in condition `(a)` is $\underline{\delta}_{\exp, \rho}(t) = t e^{-(\rho + 1)}$,
  while $\underline{\delta}(t) = t$ holds on $K_{\widehat\psi_3, \rho}$ where $u(t) \ge 0$.)
- **Formalized counterexample**: `Papers.arxiv_2209_04619.not_forall_exampleBoundaryFunctional_ge_one_div_one_add_sq`
  in [Examples.lean](Papers/arxiv_2209_04619/Examples.lean) constructs an explicit $C^2([-1/2, 1], \mathbb{R})$ perturbation
  $w \in K_0 \setminus \{0\}$, sets $\rho = \|w\|_{[-1/2, 1], 2} > 0$ and $u = \widehat\psi_3 + w \in
  \partial K_{\widehat\psi_3, \rho}$, and proves $B[u] < 0 < \frac{1}{1 + \rho^2}$.
- **Repairs**:
  1. **Verbatim functional on $\rho \in (0, 3/4]$**: For every $\rho \in (0, 3/4]$ and every
     $u \in \overline{K}_{\widehat\psi_3, \rho}$, $|u(1/2)| \le \rho + 1/8 \le 7/8$ and
     $\int_{-1/2}^0 t^3 \cos^2 t\,dt \ge -1/64$, so
     $B[u] \ge \frac{1}{1 + (\rho + 1/8)^2} - \frac{1}{64} > 0$. Theorems
     `exists_pos_classical_example41_verbatim` and `uncountable_solutions_example41_verbatim` in
     [Examples.lean](Papers/arxiv_2209_04619/Examples.lean) prove that the verbatim Example 4.1 problem admits uncountably
     many classical positive solution pairs $(\lambda_\rho, u_\rho)$ indexed by $\rho \in (0, 3/4]$.
  2. **All-radii $\rho \in (0, +\infty)$ repair with $|t|^3$**: Replacing $t^3$ by $|t|^3$ in
     `exampleRepairedBoundaryFunctional` ([ThreeLag.lean](Papers/arxiv_2209_04619/ThreeLag.lean)) yields
     $B_{\mathrm{rep}}[u] \ge \frac{1}{1 + (u(1/2))^2} \ge \frac{1}{1 + (\rho + 1/8)^2} > 0$ on
     $\overline{K}_{\widehat\psi_3, \rho}$ for every $\rho \in (0, +\infty)$, and theorems
     `exists_pos_classical_example41_repaired` and `uncountable_solutions_example41_repaired` in
     [Examples.lean](Papers/arxiv_2209_04619/Examples.lean) prove existence and uncountable multiplicity across all
     $\rho \in (0, +\infty)$.

## Source & Attribution

- **Title**: *On fourth order retarded equations with functional boundary conditions: a unified approach*
- **Author(s)**: Alessandro Calamai, Gennaro Infante
- **Copyright**: Copyright © 2022 Alessandro Calamai, Gennaro Infante (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04619 (`arXiv:2209.04619v1`); DOI: https://doi.org/10.3934/dcdss.2023006; Discrete and Continuous Dynamical Systems - S, 2024, 17(5&6): 2009–2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2209_04619` are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Every compiled
definition, construction, intermediate proposition, existence theorem, and example in
`main.tex` (Sections 2–4) is formalized across all four functional
boundary conditions $u^{(j)}(1) = \lambda B[u]$ ($j \in \{0, 1, 2, 3\}$), together with compiling
counterexamples and repairs for three source discrepancies documented in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2209_04619.lean](Papers/arxiv_2209_04619/): public root module re-exporting all six
  paper modules below.
- [Setting.lean](Papers/arxiv_2209_04619/Setting.lean): history-segment operator $u_t(\theta) = u(t + \theta)$ in
  $C^2([-r, 0], \mathbb{R})$ (`retardedSegment`), initial-datum admissibility (`IsAdmissibleInitialDatum`),
  $L^\infty$-bounded Carathéodory nonlinearities (`IsCaratheodoryNonlinearity`), the proper closed
  convex cone $K_0 \subseteq C^2([-r, 1], \mathbb{R})$ (`delayZeroCone`), and open affine cone balls
  $K_{\Psi, \rho} = \Psi + K_{0, \rho}$ (`delayAffineConeBall`) with relative closure and relative
  boundary characterizations.
- [GreenKernels.lean](Papers/arxiv_2209_04619/GreenKernels.lean): right-continuous Heaviside function (`heaviside`),
  boundary coefficients $c_j(s) = (1 - s)^{3 - j}$ (`boundaryCoeff`), Green's functions
  $k_j(t, s)$ (`greenKernel`) and unified representation
  $k_j(t, s) = \bigl(t^3 c_j(s) - \max(t - s, 0)^3\bigr) / 6$, boundary basis polynomials
  $\gamma_{j, i}(t)$ (`boundaryPoly`), and homogeneous BVP uniqueness on $[0, 1]$.
- [GreenOperator.lean](Papers/arxiv_2209_04619/GreenOperator.lean): $C^2([-r, 1], \mathbb{R})$ Heaviside lifts
  $t \mapsto k_j(t, s) H(t)$ (`greenKernelContDiff`) and $t \mapsto \gamma_{j, 3}(t) H(t)$
  (`boundaryKernelContDiff`), prolonged initial data $\widehat\psi_j$ (`prolongInitialDatum`),
  the $L^1([0, 1])$ Green integral operator (`greenIntegral`), and compiling counterexamples for
  Formalization notes 1 and 2 (`not_solves_bc1_gamma3_source_typo`, `not_continuousOn_bc2GreenKernelSourceTypo`,
  `not_solves_homogBVP_bc2GreenKernelSourceTypo`).
- [ThreeLag.lean](Papers/arxiv_2209_04619/ThreeLag.lean): reduction of parametrized fourth-order delay differential
  equations with three distinct lags $r_0, r_1, r_2 > 0$ to functional
  Carathéodory nonlinearities on $C^2([-r, 0], \mathbb{R})$ with $r = \max(r_0, r_1, r_2)$
  (`threeLagNonlinearity`, `IsThreeLagCaratheodoryMap.isCaratheodoryNonlinearity`), plus the
  initial datum, nonlinearity, verbatim boundary functional, and $|t|^3$-repaired boundary
  functional of Example 4.1.
- [Existence.lean](Papers/arxiv_2209_04619/Existence.lean): Carathéodory and classical fourth-order functional BVP
  predicates (`SolvesCaratheodoryFBVP`, `SolvesClassicalFBVP`), the perturbed Hammerstein operator
  $\mathcal{F} u(t) = \int_0^1 k_j(t, s) H(t) F(s, u_s)\,ds + H(t)\gamma_{j, 3}(t) B[u]$
  (`perturbedHammersteinOp`), precompactness of $\mathcal{F}(\overline{K}_{\widehat\psi_j, \rho})$
  via the Arzelà–Ascoli theorem on $C^2([-r, 1], \mathbb{R})$, equivalence with the functional BVP,
  and the unified positive eigenvalue existence theorem (`exists_pos_eigenvalue_fourthOrderFBVP`,
  `exists_pos_classical_fourthOrderFBVP`, generalizing Theorem 3.2  to all
  $j \in \{0, 1, 2, 3\}$).
- [Examples.lean](Papers/arxiv_2209_04619/Examples.lean): complete formalization of Example 4.1,
  including $\int_0^1 k_3(1, s) s\,ds = 3/40$ (`integral_greenKernel_three_one_mul_id`),
  verification of condition `(c)` (`example_cond_c_holds`), a disproof showing the verbatim
  functional $B[u]$ can become negative for large $\rho$ (`Erratum 3`,
  `not_forall_exampleBoundaryFunctional_ge_one_div_one_add_sq`), and existence of uncountably many
  positive classical solution pairs $(\lambda_\rho, u_\rho)$ both for the verbatim functional on
  $\rho \in (0, 3/4]$ (`uncountable_solutions_example41_verbatim`) and for the $|t|^3$-repaired
  functional across all $\rho \in (0, +\infty)$ (`uncountable_solutions_example41_repaired`).

## Reusable Supporting Theories

- `PaperLib.Analysis.FixedPoint.BirkhoffKellogg`: subspace relative topology (`relClosure`,
  `relInterior`, `relFrontier`), affine cone translates (`coneTranslate`), relative cone-ball
  closure and boundary formulas, and Hahn–Banach / Schauder proofs of the centered and affine-cone
  Birkhoff–Kellogg eigenvalue theorems (`exists_pos_eigenvalue_birkhoffKellogg_coneTranslate`,
  corresponding to Theorem 2.2 ).
- `PaperLib.Analysis.FunctionalSpaces.ContDiffInterval`: the Banach space $C^k([a, b], F)$
  (`ContDiffIcc k a b F`), within-interval derivatives, subinterval restriction, history-segment
  translation, $C^k$ gluing, and the Arzelà–Ascoli precompactness criterion.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2 (–) | `retardedSegment`, `IsAdmissibleInitialDatum`, `IsCaratheodoryNonlinearity`, `SolvesCaratheodoryFBVP`, `SolvesClassicalFBVP` |
| Section 2.1, Theorem 2.2 | `exists_pos_eigenvalue_birkhoffKellogg_coneTranslate` |
| Section 3 & Section 3.1 | `heaviside`, `greenKernel`, `boundaryPoly`, `greenKernelContDiff`, `boundaryKernelContDiff`, `prolongInitialDatum`, `greenIntegral`, `perturbedHammersteinOp`, `solvesCaratheodoryFBVP_iff_eq_add_smul_perturbedHammersteinOp` |
| Section 3, Theorem 3.2 & Section 3.1 | `exists_pos_eigenvalue_fourthOrderFBVP`, `exists_pos_classical_fourthOrderFBVP` |
| Section 4 | `threeLagMaxDelay`, `IsThreeLagCaratheodoryMap`, `threeLagNonlinearity`, `IsThreeLagCaratheodoryMap.isCaratheodoryNonlinearity` |
| Section 4, Example 4.1 (–) | `exampleProlongedInitialDatum`, `integral_greenKernel_three_one_mul_id`, `example_cond_c_holds`, `not_forall_exampleBoundaryFunctional_ge_one_div_one_add_sq`, `exists_pos_classical_example41_verbatim`, `uncountable_solutions_example41_verbatim`, `exists_pos_classical_example41_repaired`, `uncountable_solutions_example41_repaired` |
