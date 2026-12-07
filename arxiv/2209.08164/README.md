# Formalization of `arXiv:2209.08164v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file logs mathematical discrepancies identified in the compiled preprint *Solutions of the Variational Equation for an nth Order Boundary Value Problem with an Integral Boundary Condition* by Benjamin L. Jeffers and Jeffery W. Lyons (`arXiv:2209.08164v1`, `main.tex`), together with constructive counterexamples on genuine ODE/BVP instances in [`ErrataWitnesses.lean`](Papers/arxiv_2209_08164/ErrataWitnesses.lean) and the sharp amended statements proved in the main formalization.

---

### 1. Upper Derivative Index `m_j` vs. `m_j - 1` in Boundary Conditions

- **Compiled location**: `main.tex`, lines 72 and 90–91 (Abstract and Section 1, equation `(1.2)`).
- **Statement in source**: The boundary conditions at each node $x_j$ ($1 \le j \le k$) are written for $0 \le i \le m_j$ where $\sum_{j=1}^k m_j = n$.
- **Mathematical issue**: Allowing $i = m_j$ imposes $(m_j + 1)$ scalar conditions at each of the $k$ nodes, totaling $\sum_{j=1}^k (m_j + 1) = n + k > n$ conditions for an $n$-th order ODE, rendering the boundary value problem overdetermined even for constant-function solutions. The intended index range for $m_j$ conditions at node $x_j$ is $0 \le i \le m_j - 1$ (indexed by `Fin (m j)` in Lean).
- **Counterexample (`ErrataWitnesses.lean`)**: `erratum1_overdetermined_false` exhibits $n = 2$, $k = 2$, $m = (1, 1)$, and $y'' = 0$ on $(0, 5)$ with $x = (1, 2)$, $c = 3$, $d = 4$, $p = 1$ (strictly satisfying $2 \le k \le n$ and $0 < x_1 < x_2 < c < d < 5$), where imposing the conditions for $0 \le i \le m_j$ ($y(1) = y'(1) = 0$ and $y(2) + \int_3^4 y = y'(2) + \int_3^4 y = 1$) has no solution.
- **Formalization**: Index derivatives at node $x_j$ by `i : Fin (m j)` ($0 \le i \le m_j - 1$) in `SatisfiesBoundaryConds` (`Defs.lean`) and throughout Theorems 2.2 and 3.1.

---

### 2. Missing `+ 1` Derivative Shift in Theorem 2.1, Parts `(b)` and `(c)`

- **Compiled location**: `main.tex`, lines 147 and 149 (Section 2, Theorem 2.1, parts `(b)` and `(c)`).
- **Statement in source**: Differentiating the initial value conditions $y^{(i)}(x_0) = c_i$ ($0 \le i \le n - 1$) with respect to $x_0$ is written as $\beta^{(i)}(x_0) = -y^{(i)}(x_0)$ in `(b)` and $\beta(x) = -\sum_{i=0}^{n-1} y^{(i)}(x_0)\alpha_i(x)$ in `(c)`.
- **Mathematical issue**: Differentiating $x_0 \mapsto y^{(i)}(x_0; x_0, c) = c_i$ with respect to $x_0$ by the chain rule yields $\frac{\partial y^{(i)}}{\partial x_0}(x_0) + y^{(i+1)}(x_0) = 0$, so $\beta^{(i)}(x_0) = -y^{(i+1)}(x_0)$ and $\beta(x) = -\sum_{i=0}^{n-1} y^{(i+1)}(x_0)\alpha_i(x)$.
- **Counterexample (`ErrataWitnesses.lean`)**: `erratum2_peano_shift_counterexample` takes $n = 2$, $f(x, v) = 0$ on $(0, 4)$, $x_0 = 1$, and $c = (1, 0)$ (satisfying `(i)–(iii)`), where $y(x; x_0, c) = 1$ is independent of $x_0$, so $\beta(x) = 0$, $\alpha_0(x) = 1$, and $\alpha_1(x) = x - 1$, whereas $-y^{(0)}(1) = -\sum_{i=0}^1 y^{(i)}(1)\alpha_i(1) = -1 \ne 0$.
- **Formalization**: `peano_part_b` and `peano_part_c` (`PeanoIVP.lean`) prove $\beta^{(i)}(x_0) = -y^{(i+1)}(x_0)$ and $\beta(x) = -\sum_{i=0}^{n-1} y^{(i+1)}(x_0)\alpha_i(x)$.

---

### 3. Fixed-Node Uniqueness Hypothesis in Theorem 2.2

- **Compiled location**: `main.tex`, lines 177–190 (Section 2, Theorem 2.2).
- **Statement in source**: Condition `(iv)` is stated at a fixed tuple $(x_1, \dots, x_k, c, d, p)$ (uniqueness of solutions to `(1.1)`–`(1.2)` at that single boundary configuration), and the conclusion asserts that for every $\varepsilon > 0$ there exists $\delta > 0$ such that any solution $y_\delta$ of perturbed data within $\delta$ is uniformly within $\varepsilon$ of $y$.
- **Mathematical issue**: Uniqueness of solutions at a single parameter tuple $(x_1, \dots, x_k, c, d, p)$ does not preclude non-uniqueness at arbitrarily close perturbed tuples $(t_1, \dots, t_k, \xi, \Delta, \rho)$, where two solutions with the same perturbed boundary values can remain macroscopically separated. Uniqueness at the perturbed configuration (or local uniqueness via `(v)`) is required for a single perturbed solution $y_\delta$ to be forced close to $y$.
- **Counterexample (`ErrataWitnesses.lean`)**: `erratum3_contdep_fixed_iv_nonunique` exhibits $n = 2$, $k = 2$, $m = (1, 1)$, $y'' = 2\,b(x, y')^3$ on $(0, 4)$ (where $b + 2 x b^3 = y'$, with general solution $y_{a,b}(s) = a + b s + b^3 s^2$), with $x = (1/2, 1)$, $c = 2$, $d = 3$, $p = -1/4$ (strictly satisfying $0 < x_1 < x_2 < c < d < 4$), and boundary values $(0, 0)$ (where $(y(1) - \frac{1}{4}\int_2^3 y(s)\,ds) - \frac{3}{4}y(1/2) = -\frac{37}{48}b^3 = 0$, uniquely forcing $y \equiv 0$), while for every $\delta > 0$ choosing $b > 0$ small and $\rho = -((1/2)b + (3/4)b^3)/(2b + (73/12)b^3)$ within $\delta$ of $-1/4$ admits both $y_1 \equiv 0$ and $y_2(s) = -(b / 2 + b^3 / 4) + b s + b^3 s^2$ with identical boundary values $(0, 0)$.
- **Formalization**: `continuous_dependence` (`ContinuousDependence.lean`) assumes local uniqueness around $(x, c, d, p)$ (and `continuous_dependence_fixed_nodes` establishes the Brouwer invariance-of-domain homeomorphism for fixed nodes and sufficiently small perturbations).

---

### 4. Sign of Integral-Limit Derivatives in Theorem 3.1, Parts `(c)` and `(d)`

- **Compiled location**: `main.tex`, lines 234 and 240 (Section 3, Theorem 3.1, parts `(c)` and `(d)`).
- **Statement in source**: Differentiating the $k$-th boundary condition $u^{(i)}(x_k) + \int_c^d p\,u(x)\,dx = y_{ik}$ with respect to the lower limit $c$ and upper limit $d$ is written with right-hand sides $-p\,y(c)$ in `(c)` and $+p\,y(d)$ in `(d)`.
- **Mathematical issue**: By the Fundamental Theorem of Calculus, $\frac{\partial}{\partial c}\bigl(u^{(i)}(x_k) + \int_c^d p\,u(x)\,dx\bigr) = z^{(i)}(x_k) - p\,y(c) + \int_c^d p\,z(x)\,dx = 0$, which rearranges to $z^{(i)}(x_k) + \int_c^d p\,z(x)\,dx = +p\,y(c)$. Similarly, differentiating with respect to $d$ yields $z^{(i)}(x_k) + \int_c^d p\,z(x)\,dx = -p\,y(d)$.
- **Counterexample (`ErrataWitnesses.lean`)**: `erratum4_integral_limit_sign_counterexample` constructs $n = 2$, $k = 2$, $m = (1, 1)$, $u'' = 0$ on $(-1, 5)$, $x = (0, 1)$, $c = 2$, $d = 3$, $p = 1$ (strictly satisfying $-1 < x_1 < x_2 < c < d < 5$), and boundary values $(1, 2)$, where $y(s) = 1$, $y(c) = 1$, $y(d) = 1$, and the exact derivatives satisfy $\frac{\partial u}{\partial c}(1) + \int_2^3 \frac{\partial u}{\partial c}(s)\,ds = +1 = +p\,y(c) \ne -p\,y(c)$ and $\frac{\partial u}{\partial d}(1) + \int_2^3 \frac{\partial u}{\partial d}(s)\,ds = -1 = -p\,y(d) \ne +p\,y(d)$.
- **Formalization**: `mainresult_part_c` and `mainresult_part_d` (`MainResult.lean`) prove $z^{(i)}(x_k) + \int_c^d p\,z(x)\,dx = p\,y(c)$ and $z^{(i)}(x_k) + \int_c^d p\,z(x)\,dx = -p\,y(d)$, respectively.

## Source & Attribution

- **Title**: *Solutions of the Variational Equation for an nth Order Boundary Value Problem with an Integral Boundary Condition*
- **Author(s)**: Benjamin L. Jeffers, Jeffery W. Lyons
- **Copyright**: Copyright © 2022 Benjamin L. Jeffers, Jeffery W. Lyons (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08164 (`arXiv:2209.08164v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of all definitions, hypotheses, intermediate theorems, and main results of Benjamin L. Jeffers and Jeffery W. Lyons, *"Solutions of the Variational Equation for an nth Order Boundary Value Problem with an Integral Boundary Condition"* (`arXiv:2209.08164v1`, 2022). Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

Four minor editorial/sign discrepancies in the compiled preprint (`arXiv:2209.08164v1`) are documented with constructive counterexamples and proved repairs in `## Formalization Notes` and [`ErrataWitnesses.lean`](Papers/arxiv_2209_08164/ErrataWitnesses.lean).

## Module Map

| Module | Source correspondence | Key declarations (`namespace Papers.arxiv_2209_08164`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2209_08164/Defs.lean) | Section 1–2 (`(1.1)`–`(1.2)`, `(2.1)`, conditions `(i)`–`(v)`) | `jetVec`, `IsNthOrderODESol`, `companionField`, `SatisfiesCondI`..`SatisfiesCondV`, `variationalCoeff`, `IsVariationalSol`, `BoundaryVec`, `SatisfiesBoundaryConds` |
| [`CompanionFlow.lean`](Papers/arxiv_2209_08164/CompanionFlow.lean) | Section 1–2 IVP reduction & flow | `hasDerivAt_jetVec_of_isNthOrderODESol`, `isNthOrderODESol_of_hasDerivAt_companionField`, `cutoffCompanionField`, `ivp_unique_on_Ioo`, `ivpSol`, `isNthOrderODESol_ivpSol`, `eqOn_ivpSol_of_isNthOrderODESol` |
| [`PeanoIVP.lean`](Papers/arxiv_2209_08164/PeanoIVP.lean) | Section 2, Theorem 2.1 | `contDiffAt_jetVec_ivpSol`, `alphaSol`, `betaSol`, `peano_part_a`, `peano_part_b`, `peano_part_c` |
| [`ContinuousDependence.lean`](Papers/arxiv_2209_08164/ContinuousDependence.lean) | Section 2, Theorem 2.2 | `boundaryEval`, `boundaryPackCLE`, `continuousOn_jetVec_ivpSol`, `tendstoUniformlyOn_jetVec_ivpSol`, `continuous_dependence`, `continuous_dependence_fixed_nodes` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2209_08164/ErrataWitnesses.lean) | Formalization notes counterexamples (`arXiv:2209.08164v1`) | `erratum1_overdetermined_false`, `erratum2_peano_shift_counterexample`, `erratum3_contdep_fixed_iv_nonunique`, `erratum4_integral_limit_sign_counterexample` |
| [`VariationalMatrix.lean`](Papers/arxiv_2209_08164/VariationalMatrix.lean) | Section 3 nonsingularity & `C^1` IVP | `reducedRowEquiv`, `variationalBoundaryMatrix`, `det_variationalBoundaryMatrix_ne_zero`, `cramer_slope_limit`, `contDiffAt_jetVec_ivpSol_joint`, `fderiv_jetVec_ivpSol_single` |
| [`VariationalBVP.lean`](Papers/arxiv_2209_08164/VariationalBVP.lean) | Section 3 local shooting family (`ImplicitContDiff`) | `BVPParam`, `shootResidual`, `contDiffAt_shootResidual`, `isInvertible_fderiv_shootResidual_snd`, `bvpInitJet`, `bvpSol`, `eventually_bvpSol_spec`, `contDiffAt_jetVec_bvpSol` |
| [`MainResult.lean`](Papers/arxiv_2209_08164/MainResult.lean) | Section 3, Theorem 3.1 | `mainresult_part_a_left`, `mainresult_part_a_last`, `mainresult_part_b_left`, `mainresult_part_b_last`, `mainresult_part_c`, `mainresult_part_d`, `mainresult_part_e`, `mainresult_joint_witness` |
