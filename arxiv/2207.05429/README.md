# Positive Invariance Condition for Continuous Dynamical Systems Based on Nagumo Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yunfei Song, *Positive Invariance Condition for Continuous Dynamical Systems Based on Nagumo Theorem* (`arXiv:2207.05429v1`).

## Formalization Notes

The following notes record statement discrepancies and minor typographical items observed while formalizing Yunfei Song, *Positive Invariance Condition for Continuous Dynamical Systems Based on Nagumo Theorem* (`invariancecondition.tex`, `arXiv:2207.05429v1`), together with the corresponding formal statements and counterexamples in `Papers/arxiv_2207_05429/`.

### 1. Initial-Time Quantification in Definition 2.1 vs. Theorem 2.2 (lines 196–223)

- **Source text**: Definition 2.1 (`invariancecondition.tex`, lines 196–201) defines a positively invariant set $\mathcal{S}$ solely from initial time $t_0 = 0$ ($x(0) \in \mathcal{S} \implies x(t) \in \mathcal{S}$ for all $t \ge 0$), whereas the immediately following prose (line 204), the global uniqueness hypothesis of Theorem 2.2 (line 218: "for every initial point $x(t_0) \in \mathcal{S}$"), and the downstream Section 3.2 criteria quantify over arbitrary initial times $t_0 \ge 0$.
- **Note**: For genuinely time-dependent systems $\dot{x}(t) = f(t, x(t))$, invariance solely from $t_0 = 0$ (`ODE.IsPositivelyInvariantFromZero`) does not imply $f(t, x) \in \mathcal{T}_{\mathcal{S}}(x)$ for all $t \ge 0$ and $x \in \partial\mathcal{S}$, because trajectories starting at $t_0 = 0$ can enter the interior of $\mathcal{S}$ before $f(t, \cdot)$ later points outward on $\partial\mathcal{S}$.
- **Formalization & Counterexample**:
  - `ODE.isPositivelyInvariantFromZero_sin_halfspace_counterexample` (`Papers/arxiv_2207_05429/Nagumo.lean`) constructs $\mathcal{S} = \{x \in \mathbb{R}^1 \mid 0 \le x_0\}$ and $f(t, x) = (\sin t)\,e_0$, where every trajectory starting in $\mathcal{S}$ at $t_0 = 0$ satisfies $x_0(t) = x_0(0) + 1 - \cos t \ge 0$ for all $t \ge 0$, while $0 \in \partial\mathcal{S}$ and $f(3\pi/2, 0) = -e_0 \notin \mathcal{T}_{\mathcal{S}}(0)$.
  - `ODE.isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt` establishes Nagumo's exact equivalence for forward invariance from all $t_0 \ge 0$, `ODE.isPositivelyInvariantFromZero_of_frontier_mem_posTangentConeAt` establishes sufficiency for $t_0 = 0$ invariance, and `ODE.isPositivelyInvariantFromZero_autonomous_iff_frontier` recovers the full equivalence for autonomous systems.

### 2. Quantifier Collision and Vertex/Mantle Split in Theorem 3.6 (lines 455–465)

- **Source text**: In Theorem 3.6, Eq. (16) (lines 461–464) writes
  $$\mathcal{T}_{\mathcal{E}}(x) \text{ (or } \mathcal{T}_{\mathcal{C_L}}\text{)} = \{y \in \mathbb{R}^n \mid y^T Q x \le 0, \text{ for all } x \in \mathcal{E} \text{ (or } \mathcal{C_L}\text{)}\},$$
  reusing the boundary base-point symbol $x$ as a universally quantified variable over the entire set $\mathcal{E}$ or $\mathcal{C_L}$.
- **Note**:
  1. For an ellipsoid $\mathcal{E} = \{x \in \mathbb{R}^n \mid x^T Q x \le 1\}$ ($Q \succ 0$) at $x \in \partial\mathcal{E}$, the tangent cone is the unquantified half-space $\{y \in \mathbb{R}^n \mid y^T Q x \le 0\}$, whereas quantifying over all $z \in \mathcal{E}$ collapses the set to $\{0\}$.
  2. For a Lorentz cone $\mathcal{C_L} = \{x \in \mathbb{R}^n \mid x^T Q x \le 0,\; x^T Q u_n \le 0\}$, the boundary splits into two regimes (as noted qualitatively on lines 447–449): at the vertex $0 \in \partial\mathcal{C_L}$, $\mathcal{T}_{\mathcal{C_L}}(0) = \mathcal{C_L} = \{y \in \mathbb{R}^n \mid \forall z \in \mathcal{C_L},\; y^T Q z \le 0\}$ by Stern–Wolkowicz self-duality (whereas $\{y \mid y^T Q 0 \le 0\} = \mathbb{R}^n$ is strictly larger), while at any nonzero mantle point $x \in \partial\mathcal{C_L} \setminus \{0\}$, $\mathcal{T}_{\mathcal{C_L}}(x) = \{y \in \mathbb{R}^n \mid y^T Q x \le 0\}$ (whereas the universally quantified formula yields $\mathcal{C_L}$, missing $-x \in \mathcal{T}_{\mathcal{C_L}}(x)$).
- **Formalization & Counterexamples**:
  - `Convex.ellipsoid_eq12_quantified_counterexample` and `Convex.lorentzCone_eq12_mantle_and_vertex_counterexample` (`Papers/arxiv_2207_05429/TangentCones.lean`) witness both discrepancies on $\mathbb{R}^2$.
  - `Convex.posTangentConeAt_ellipsoidSet_of_mem_frontier`, `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_zero_eq_setOf_forall`, and `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero` formalize the exact formulas.

### 3. Sufficiency Scope for Nonlinear Systems in Theorem 3.9 (lines 500–511)

- **Source text**: Theorem 3.9 (Eq. (19), lines 500–511) states that a V-polytope $\mathcal{P} = \mathrm{conv}\{x^1, \dots, x^{\ell_1}\}$ is positively invariant under Eq. (1) if and only if at each extreme point $x^i$, $f(t_0, x^i) = \sum_{j \ne i} \alpha_j^{(i)}(x^j - x^i)$ with $\alpha_j^{(i)} \ge 0$.
- **Note**: Checking $f(t_0, x^i) \in \mathcal{T}_{\mathcal{P}}(x^i)$ only at vertices is necessary for all continuous systems and both necessary and sufficient when $f(t_0, \cdot)$ is affine (or linear), but not sufficient for general nonlinear continuous vector fields, which can vanish at every vertex while pointing outward along the interior of a facet.
- **Formalization & Counterexample**:
  - `Invariance.polytopeV_eq23_nonlinear_counterexample` (`Papers/arxiv_2207_05429/PolyhedralInvariance.lean`) constructs a globally Lipschitz vector field on $\mathbb{R}^2$ agreeing with $(x_0 x_1)(e^0 + e^1)$ on the standard 2-simplex $\Delta_2 = \mathrm{conv}\{0, e^0, e^1\}$: $f(t, x^i) = 0$ at all three vertices, yet trajectories from $(1/2, 1/2) \in \Delta_2$ exit $\Delta_2$.
  - `Invariance.isPositivelyInvariantIVP_polytopeV_exists_nonneg` proves necessity for general continuous systems, and `Invariance.isPositivelyInvariantIVP_polytopeV_affine_iff` proves the exact equivalence for affine systems.

### 4. Sufficiency Scope for Affine Systems in Theorem 3.10 and Corollary 3.11 (lines 647–672)

- **Source text**: Theorem 3.10 (Eq. (30), lines 647–659) and Corollary 3.11 (Eq. (31), lines 661–672) state that a V-polyhedral cone $\mathcal{C_P} = \mathrm{cone}\{\hat{x}^1, \dots, \hat{x}^\ell\}$ (in particular $\mathbb{R}_+^n$) is positively invariant under Eq. (1) if and only if $f(t_0, x^i) \in \mathcal{T}_{\mathcal{C_P}}(x^i)$ at every generator ray $x^i$ (for $\mathbb{R}_+^n$, $f_j(t_0, e^i) \ge 0$ for all $j \ne i$).
- **Note**: Necessity holds for all continuous systems and sufficiency holds for linear systems $f(t, x) = A(t)x$ (yielding the Metzler condition $A_{ji}(t) \ge 0$ for $j \ne i$ on $\mathbb{R}_+^n$), but even affine systems $f(t, x) = Ax + c$ can satisfy the generator-ray condition while exiting at the origin $0 \in \mathcal{C_P}$.
- **Formalization & Counterexample**:
  - `Invariance.nonnegOrthantSet_eq25_affine_counterexample` (`Papers/arxiv_2207_05429/PolyhedralInvariance.lean`) exhibits the 2D affine system $f(t, (x_1, x_2)) = (x_2 - 1, x_1 - 1)$ on $\mathbb{R}_+^2$, which satisfies $f_2(t, e^1) = 0 \ge 0$ and $f_1(t, e^2) = 0 \ge 0$ at both generators $e^1, e^2$ while $f(t, 0) = (-1, -1) \notin \mathbb{R}_+^2$ causes trajectories from $0$ to exit $\mathbb{R}_+^2$.
  - `Invariance.isPositivelyInvariantIVP_polyhedralConeV_linear_iff` and `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_linear_iff` prove the exact linear equivalences.

### 5. Lorentz-Cone Optimization Constraints, Second-Order KKT, and Dimension Bound (lines 674–684, 795–844)

- **Source text & discrepancies**:
  1. *Dimension $n = 1$ in Theorem 3.12 (Eq. (32), lines 674–684)*: For $n = 1$, $\mathcal{C_L} = (-\infty, 0]$ has $\partial\mathcal{C_L} = \{0\}$, where $0^T Q f(t_0, 0) = 0 \le 0$ holds vacuously even when $f(t_0, 0) > 0$ exits $\mathcal{C_L}$ (`QuadraticOpt.lorentzCone_dim1_frontier_condition_counterexample` in `Papers/arxiv_2207_05429/QuadraticInvariance.lean`); for $n \ge 2$, Theorem 3.12 holds unconditionally (`QuadraticOpt.lorentzCone_isPositivelyInvariantIVP_iff`).
  2. *Hyperboloid constraint $x^T Q x = 1$ in Eqs. (46)–(50) (lines 795–841)*: Eqs. (46), (47), (49), and (50) (together with the Lagrangian in Eq. (48)) constrain $x^T Q x = 1,\; x^T Q u_n \le 0$ rather than the boundary of $\mathcal{C_L}$ ($x^T Q x = 0,\; x^T Q u_n \le 0$). Points with $x^T Q x = 1$ lie outside $\mathcal{C_L}$, and $x^T Q A x \le 0$ on $\{x \mid x^T Q x = 1,\; x^T Q u_n \le 0\}$ is not necessary for positive invariance of $\mathcal{C_L}$ (`QuadraticOpt.lorentz_eq39_hyperboloid_counterexample`).
  3. *Second-order KKT case $x^T Q u_n = 0$ in Eq. (50) (lines 831–844)*: When $x^T Q u_n < 0$, complementary slackness $\alpha x^T Q u_n = 0$ forces $\alpha = 0$ and Eq. (50) indeed implies $A^T Q + Q A - \eta Q \preceq 0$ (`QuadraticOpt.lorentz_secondOrderKKT_strict_le_zero`). However, when $x^T Q u_n = 0$ and $\alpha > 0$, Eq. (50) does not imply $A^T Q + Q A - \eta Q \preceq 0$ (`QuadraticOpt.lorentz_eq43_boundary_alpha_counterexample`).
- **Formalization**:
  - `QuadraticOpt.lorentzCrossSection` models the compact mantle cross-section $\{x \in \mathbb{R}^n \mid x^T Q x = 0,\; x^T Q u_n = -1\}$, proving equivalence with positive invariance (`QuadraticOpt.lorentzCone_isPositivelyInvariantIVP_iff_crossSection`), LICQ (`QuadraticOpt.hasLICQ_lorentzCrossSectionNLP`), first-order KKT (`QuadraticOpt.lorentzCrossSection_firstOrderKKT`), and the Stern–Wolkowicz $\mathcal{S}$-lemma characterization $\exists \eta \in \mathbb{R},\; A^T Q + Q A - \eta Q \preceq 0$ (`QuadraticOpt.lorentzCone_linear_isPositivelyInvariantIVP_iff_exists_lmi`).

### 6. Minor Typographical Notes

- **Lines 189–190 and 216**: Writes $f : \mathbb{R}_+ \times \mathbb{R}^n \to \mathbb{R}$ and "real valued continuous function" for the vector field $f(t, x) \in \mathbb{R}^n$ of $\dot{x}(t) = f(t, x)$.
- **Lines 408 and 417 (Theorem 3.4, Eq. (14))**: Writes upper summation index $k$ while declaring $j = 1, 2, \dots, \ell$, and line 415 writes $\mathcal{T_{C_P}}$ and $\mathcal{T_P}(x^i)$ for $\mathcal{C_P}$ and $\mathcal{T_{C_P}}(x^i)$.
- **Line 436 (Corollary 3.5, Eq. (15))**: Writes $\mathcal{T}_{\mathbb{R}_+^n}(x)$ on the left-hand side for the tangent cone at $e^i$.
- **Line 782 (Eq. (45))**: Writes $d^T(A^T Q + Q A)d = 0$ for the second equation $x^T(A^T Q + Q A - \eta Q)d = 0$ in Eq. (45).
- **Line 820 (Eq. (49))**: Writes $(A^T Q + Q A - \eta Q)x - \alpha x^T Q u_n = 0$ with the scalar $x^T Q u_n$ in place of the vector $Q u_n$ (corrected to $(A^T Q + Q A - \eta Q)x - \alpha Q u_n = 0$ in Eq. (50), line 835).

## Source & Attribution

- **Title**: *Positive Invariance Condition for Continuous Dynamical Systems Based on Nagumo Theorem*
- **Author(s)**: Yunfei Song
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.05429 (`arXiv:2207.05429v1`); arXiv math.DS (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, theorems, corollaries, and optimization models in `invariancecondition.tex` (`arXiv:2207.05429v1`) are formalized in `EuclideanSpace ℝ (Fin n)`. Where the literal preprint statements omit domain or regularity hypotheses (such as initial-time quantification `t₀ ≥ 0` in Definition 2.1, vertex-versus-mantle splitting in Theorem 3.6, affine/linear sufficiency restrictions in Theorems 3.9–3.10 and Corollary 3.11, and boundary-slice constraints in the Lorentz-cone optimization models), the formalization establishes the sharp amended theorems alongside compiling counterexamples witnessing the exact boundary of each hypothesis; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2207_05429.lean`: Root export module importing all six sections below.
- `Papers/arxiv_2207_05429/Nagumo.lean` (`Papers.arxiv_2207_05429.ODE`): Section 2.1 — non-autonomous initial value problems, forward positive invariance from `t₀ ≥ 0` and `t₀ = 0`, linear eigenvector-span positive invariance, Bouligand tangent cone distance-quotient `liminf` characterizations, and Nagumo's viability theorem for closed convex sets.
- `Papers/arxiv_2207_05429/ConvexSets.lean` (`Papers.arxiv_2207_05429.Matrix`, `Papers.arxiv_2207_05429.Convex`): Sections 1 and 2.2 — matrix spectral inertia, coordinate-update conventions, H-polyhedra, V-polyhedra, V-polytopes, H-polyhedral cones, V-polyhedral cones, the nonnegative orthant `ℝⁿ₊`, ellipsoids, and Lorentz cones with orthogonal spectral factorization.
- `Papers/arxiv_2207_05429/TangentCones.lean` (`Papers.arxiv_2207_05429.Convex`): Section 3.1 — explicit Bouligand tangent cones for H-polyhedra (Theorem 3.1), H-form `ℝⁿ₊` (Corollary 3.2), V-polytope vertices (Theorem 3.3), V-polyhedral cone generators (Theorem 3.4), V-form `ℝⁿ₊` basis rays (Corollary 3.5), and ellipsoids and Lorentz cones at the vertex and smooth mantle (Theorem 3.6).
- `Papers/arxiv_2207_05429/PolyhedralInvariance.lean` (`Papers.arxiv_2207_05429.Invariance`): Section 3.2 (polyhedral criteria) — positive invariance equivalences for H-polyhedra and H-polyhedral cones (Theorem 3.7) and H-form `ℝⁿ₊` (Corollary 3.8); necessity and affine/linear sufficiency for V-polytopes (Theorem 3.9); necessity and linear sufficiency for V-polyhedral cones (Theorem 3.10) and V-form `ℝⁿ₊` / Metzler matrices (Corollary 3.11).
- `Papers/arxiv_2207_05429/PolytopeOptimization.lean` (`Papers.arxiv_2207_05429.PolytopeOpt`): Section 3.2 (polytope verification models) — homogeneous barycentric reformulation Eq. (20), LP feasibility model Eq. (21), normal-equation solution, LP dual Eq. (22) strong duality, primal-dual slack system Eq. (23), and QP projection model Eq. (24) with unconditional attainment, LICQ, and KKT equivalence Eqs. (26)–(29).
- `Papers/arxiv_2207_05429/QuadraticInvariance.lean` (`Papers.arxiv_2207_05429.QuadraticOpt`): Section 3.2 (quadratic and conic criteria) — boundary positive invariance for ellipsoids (`1 ≤ n`) and Lorentz cones (`2 ≤ n`) (Theorem 3.12), ellipsoid boundary optimization Eqs. (33)–(45) with second-order KKT sufficiency and Lyapunov LMI equivalence, Lorentz-cone optimization Eqs. (46)–(50), compact mantle cross-section KKT analysis, and Stern–Wolkowicz $\mathcal{S}$-lemma LMI equivalence.
- `## Formalization Notes`: Statement discrepancies and formalization notes anchored to `invariancecondition.tex` (`arXiv:2207.05429v1`).
