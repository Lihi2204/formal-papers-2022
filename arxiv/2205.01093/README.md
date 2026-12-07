# Formalization of `arXiv:2205.01093`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. V. Fominyh (Alexander Fominyh), *The Subdifferential Descent Method in
a Nonsmooth Variational Problem* (`arXiv:2205.01093v1`).

## Formalization Notes

All discrepancies listed below refer to the compiled source
`nonsmooth_variational_problem.tex` (`arXiv:2205.01093v1`). Both
items are proved with explicit counterexamples and adjusted formulations under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **`Theorem 1.2` (`nonsmooth_variational_problem.tex:221–230`, `arXiv:2205.01093v1`) — Omission of
   boundary constraints (2) in the Rockafellar existence statement.**
   - *Source statement*: After listing Rockafellar's measurability, lower semicontinuity,
     convexity, and conjugate growth hypotheses (lines 222–228), line 230 states: *"Then if only
     for one absolutely continuous function $x(t)$ integral (1) is finite, then problem (1) has a
     solution in a class of absolutely continuous functions."* Unlike `Theorem 1.1` (line 219),
     neither the feasibility hypothesis nor the minimization domain includes the boundary
     conditions (2) ($x(0) = x_0$, $x(T) = x_T$).
   - *Counterexample (`Papers.arxiv_2205_01093.theorem_one_two_unconstrained_counterexample` in
     `Papers/arxiv_2205_01093/BolzaExistence.lean`)*: Taking $n = 1$, $T = 1$, and
     $f(x, y, t) = \|y\|^2 + (1 + \|x\|^2)^{-1}$, all hypotheses of `IsRockafellarBolzaIntegrand`
     hold (with $\mu(w, t) = \|w\|^2 / 4$ and $\sigma = \rho = 0$), and the constant trajectory
     $x_{\mathrm{feas}}(t) \equiv 0$ is absolutely continuous with $\overline{J}(x_{\mathrm{feas}}) = 1 < \infty$.
     However, for any absolutely continuous $x : [0, 1] \to \mathbb{R}$, continuity gives a bound
     $|x(t)| \le M$ on $[0, 1]$ and hence $\overline{J}(x) \ge (1 + M^2)^{-1} > 0$, while constant
     trajectories $x(t) \equiv k$ achieve cost $(1 + k^2)^{-1} \to 0$. Thus problem (1)
     without (2) has no minimizer.
   - *Repaired formalization (`Papers.arxiv_2205_01093.theorem_one_two_rockafellar_existence` in
     `Papers/arxiv_2205_01093/BolzaExistence.lean`)*: Restoring the boundary conditions
     `HasBoundaryConditions T x₀ xT` (Eq. (2)) in both the finite-cost feasibility assumption
     and the minimization domain (consistent with `Theorem 1.1` and Rockafellar, *Advances in
     Mathematics* 15, 1975) yields existence of an absolutely continuous minimizer via backward
     subinterval coercivity (`rockafellar_backward_coercivity_bound`) and direct-method weak-$L^1$
     lower semicontinuity.

2. **`Remark 5` (`nonsmooth_variational_problem.tex:649`, `arXiv:2205.01093v1`) — Penalty parameter
   comparison factor.**
   - *Source statement*: Relating the quadratic penalty $\lambda_1 \varphi(x, z) = \varepsilon_1$
     (where $\varphi(x, z) = \frac{1}{2} \int_0^T \|e(t)\|^2\,dt$ and
     $e(t) = x(t) - x_0 - \int_0^t z(\tau)\,d\tau$) to the $L^1$-type penalty
     $\lambda_2 \overline{\varphi}(x, z) = \varepsilon_2$ (where
     $\overline{\varphi}(x, z) = \int_0^T \|e(t)\|\,dt$), line 649 asserts via Hölder's inequality
     that $\lambda_1 = \frac{\varepsilon_1 T^2 \lambda_2^2}{2 \varepsilon_2^2}$, and illustrates
     this with $\lambda_1 = 100$, $\varepsilon_1 = \varepsilon_2 = 10^{-2}$, $T = 1$,
     $\lambda_2 = \sqrt{2}$.
   - *Counterexample (`Papers.arxiv_2205_01093.remark_five_erratum_counterexample` in
     `Papers/arxiv_2205_01093/ExamplesNormPenalty.lean`)*: Taking $T = 1$, $x_0 = 0$,
     $x(t) \equiv 10^{-2} / \sqrt{2}$, $z(t) \equiv 0$, $\varepsilon_1 = \varepsilon_2 = 10^{-2}$,
     and $\lambda_2 = \sqrt{2}$, we have $\overline{\varphi}(x, z) = 10^{-2} / \sqrt{2}$ so
     $\lambda_2 \overline{\varphi}(x, z) = \varepsilon_2$, and
     $\varphi(x, z) = \frac{1}{2} (10^{-2} / \sqrt{2})^2 = \frac{1}{4} \cdot 10^{-4}$.
     Hence $\frac{\varepsilon_1 T^2 \lambda_2^2}{2 \varepsilon_2^2} \varphi(x, z) = 100 \cdot
     \frac{1}{4} \cdot 10^{-4} = \frac{1}{4} \cdot 10^{-2} \ne \varepsilon_1$, whereas
     $\lambda_1 = \frac{2 \varepsilon_1 T \lambda_2^2}{\varepsilon_2^2} = 400$ satisfies
     $\lambda_1 \varphi(x, z) = \varepsilon_1$.
   - *Sharp relation (`Papers.arxiv_2205_01093.remark_five_cauchy_schwarz_bound` and
     `Papers.arxiv_2205_01093.remark_five_lambda_bound` in
     `Papers/arxiv_2205_01093/ExamplesNormPenalty.lean`)*: By the Cauchy–Schwarz inequality on $[0, T]$,
     $\left(\overline{\varphi}(x, z)\right)^2 \le T \int_0^T \|e(t)\|^2\,dt = 2 T \varphi(x, z)$
     (with equality when $\|e(t)\|$ is constant), so $\lambda_1 \varphi(x, z) = \varepsilon_1$ and
     $\lambda_2 \overline{\varphi}(x, z) = \varepsilon_2$ imply
     $\lambda_1 \le \frac{2 \varepsilon_1 T \lambda_2^2}{\varepsilon_2^2}$ (with equality when
     $\|e(t)\|$ is constant a.e.; rather than $\frac{\varepsilon_1 T^2 \lambda_2^2}{2 \varepsilon_2^2}$,
     which differs by a factor of $4/T$).

## Source & Attribution

- **Title**: *The Subdifferential Descent Method in a Nonsmooth Variational Problem*
- **Author(s)**: A. V. Fominyh (Alexander Fominyh)
- **Copyright**: Copyright © 2022 A. V. Fominyh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01093 (`arXiv:2205.01093v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations reside strictly in `namespace Papers.arxiv_2205_01093` and compile with
zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Analytical scope**: Every formal mathematical definition, construction, lemma, theorem,
  remark, and analytical example claim from `nonsmooth_variational_problem.tex`
  is formalized, including:
  - Function spaces $C_n[0, T]$ and $P_n[0, T]$, Riesz dual identification (`Remark 1`),
    Demyanov–Rubinov finite-dimensional and functional subdifferentials, uniform and absolute
    uniform subdifferentiability, and calculus rules;
  - Bolza existence under Tonelli–Ioffe (`Theorem 1.1`) and Rockafellar (`Theorem 1.2`, repaired)
    conditions via Ioffe sequential lower semicontinuity, backward coercivity, and weak-$L^1$ /
    Tonelli–Nagumo compactness;
  - Penalty reduction (`Remark 2`, Eqs. (8) and (9)), `Theorem 2` on the
    subdifferential of the integral functional, Eq. (16), and `Theorem 3` (`Remark 3`) on
    necessary optimality;
  - Minimum-norm subgradient (Eq. (20)), steepest descent direction (Eq. (19)), pointwise
    minimum-norm reduction (Eq. (21)), and `Lemma 1` on $L^2$-convergence of piecewise linear
    discretizations;
  - Analytical characterizations of `Examples 1–4` (global minimizers, step-by-step subdifferentials,
    Wirtinger–Poincaré inequality on $[0, 1]$, exact reduced and decoupled minima, and exact
    initial values) and `Remark 5`.
- **Statement repairs (`## Formalization Notes`)**: Two discrepancies in the source text (`Theorem 1.2`
  omitting boundary conditions (2), and `Remark 5` omitting a factor of $4/T$ in the
  penalty parameter relation) are accompanied by formal counterexamples and sharp amended theorems
  in [Formalization Notes](#formalization-notes).
- **Numerical and open portions**: Tables 1–2, Figures 1–2 (`1.png`–`3.png`, `44.png`, `55.png`,
  `66.png`), and the truncated/interpolated numerical iterates reported in `Examples 2–4` are
  computational illustrations rather than analytical theorems. As explicitly noted in `Remark 4`,
  convergence of the infinite subdifferential descent sequence itself is stated as an open problem
  beyond the scope of the paper.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2205_01093.lean](Papers/arxiv_2205_01093/) | Barrel re-export of all submodules |
| [Spaces.lean](Papers/arxiv_2205_01093/Spaces.lean) | Spaces $P_n[0, T]$, $C_n[0, T]$, primitive operator (Eq. (7)), $L^2$ pairing, and `Remark 1` |
| [Subdifferential.lean](Papers/arxiv_2205_01093/Subdifferential.lean) | Directional derivatives (Eqs. (3), (5)), Demyanov–Rubinov subdifferentials, calculus rules, Bolza predicates |
| [IntegralSubdiff.lean](Papers/arxiv_2205_01093/IntegralSubdiff.lean) | Integral functional subdifferential (Eq. (12)) and `Theorem 2` (Eqs. (11), (15)) |
| [PenaltyReduction.lean](Papers/arxiv_2205_01093/PenaltyReduction.lean) | Density of $C_n \times P_n$, dual extension, penalty functionals (Eqs. (8), (9)), `Remark 2`, $\nabla \psi$ |
| [PenaltyOptimality.lean](Papers/arxiv_2205_01093/PenaltyOptimality.lean) | Gateaux gradient $\nabla \varphi$, sum rule (Eq. (16)), and `Theorem 3` (Eq. (17)) |
| [DescentMethod.lean](Papers/arxiv_2205_01093/DescentMethod.lean) | Minimum-norm subgradient (Eq. (20)), steepest descent (Eq. (19)), reduction (Eq. (21)), `Lemma 1` |
| [BolzaLsc.lean](Papers/arxiv_2205_01093/BolzaLsc.lean) | Coercive lower bounds and Ioffe sequential lower semicontinuity |
| [BolzaCompactness.lean](Papers/arxiv_2205_01093/BolzaCompactness.lean) | Tonelli–Nagumo uniform integrability, weak-$L^1$ / uniform extraction, and `exists_min_bolza_of_apriori` |
| [BolzaExistence.lean](Papers/arxiv_2205_01093/BolzaExistence.lean) | `Theorem 1.1`, `Theorem 1.2` counterexample and repair, joint non-vacuity witness |
| [Examples.lean](Papers/arxiv_2205_01093/Examples.lean) | Analytical results for `Example 1` and `Example 2` |
| [ExamplesPoincare.lean](Papers/arxiv_2205_01093/ExamplesPoincare.lean) | Wirtinger–Poincaré inequality on $[0, 1]$ and analytical results for `Example 3` |
| [ExamplesNormPenalty.lean](Papers/arxiv_2205_01093/ExamplesNormPenalty.lean) | Analytical results for `Example 4`, `Remark 5` bound and counterexample, and non-vacuity witness |
