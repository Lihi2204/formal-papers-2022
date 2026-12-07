# Formalization of `arXiv:2202.07316`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Optimization Conditions and Decomposable
Algorithms for Convertible Nonconvex Optimization* (`arXiv:2202.07316v1`, 2022) by Min Jiang,
Rui Shen, Zhiqing Meng, and Chuangyin Dang, carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record verified mathematical discrepancies and missing hypotheses observed while
formalizing Min Jiang, Rui Shen, Zhiqing Meng, and Chuangyin Dang, *Optimization Conditions and Decomposable
Algorithms for Convertible Nonconvex Optimization* (`arXiv:2202.07316v1`), referencing
`main.tex`. Every item listed below has an explicit counterexample
proved under standard Lean axioms in `Papers/arxiv_2202_07316/Errata.lean` or
`Papers/arxiv_2202_07316/DecomposableErrata.lean`, together with a sharp amended theorem in the
corresponding module.

### 1. Example 2.2 — Strong Uniform Convexity Domain (`main.tex:205-208`)

- **Source statement**: Claims $g(x, y) = x^4 + y^4$ is strong uniform convex for $(x, y) \ne 0$.
- **Note**: $\mathbb{R}^2 \setminus \{0\}$ is not convex; moreover, at axis points such as
  $(1, 0)$ in any convex region meeting an axis (e.g., $\{x > 0\}$), $\nabla^2 g(1, 0) =
  \operatorname{diag}(12, 0)$ is singular, so no positive-definite $B(1, 0)$ can satisfy the
  second-order lower bound along $(0, t)$ for small $t > 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_example2_2_strongUniform` (`Errata.lean`) proves
    `¬ IsStrongUniformConvexOn {z | z ≠ 0} g` and `¬ IsStrongUniformConvexOn {z | 0 < z (Sum.inl 0)} g`.
  - `Papers.arxiv_2202_07316.isStrongUniformConvexOn_ex2_2_quadrant` (`BasicProperties.lean`)
    establishes strong uniform convexity on each open quadrant $\{ (x, y) \mid s_1 x > 0 \wedge s_2 y > 0 \}$.

### 2. Proposition 2.1 — State-Dependent Converse (`main.tex:217-226`)

- **Source statement**: Asserts that for $C^2$ $g$ and matrix-valued $B(x, y)$, $g$ is weak
  (respectively strong) uniform convex with $B$ if and only if
  $d^\top \nabla^2 g(x, y) d \ge d^\top B(x, y) d \ge (>) 0$ everywhere.
- **Note**: The forward direction holds for general $B(x, y)$, while the converse fails when
  $B$ depends on $(x, y)$: for $g(x) = x^4$ and $B(x) = 12 x^2$, $\nabla^2 g(x) = B(x) \ge 0$
  everywhere, yet at $x = 1$, $d = -1$, $g(0) - g(1) = -1 < -4 + 6 = g'(1)(-1) + \frac{1}{2} d^\top B(1) d$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_prop2_1_converse` (`Errata.lean`).
  - `Papers.arxiv_2202_07316.IsWeakUniformConvexWithOn.hessianMatrix_le`,
    `IsStrongUniformConvexWithOn.hessianMatrix_le`,
    `isWeakUniformConvexWithOn_univ_of_hessianMatrix_ge`, and
    `isStrongUniformConvexWithOn_univ_of_hessianMatrix_ge` (`BasicProperties.lean`) prove the
    forward direction in full generality and the converse for constant PSD/PD matrices $B$.

### 3. Proposition 2.2(2) — Closedness of $X(f)$ Without Continuity (`main.tex:280`)

- **Source statement**: Claims $X(f)$ and $X(\bm{g})$ are closed sets when $S = \mathbb{R}^n$.
- **Note**: While $X(\bm{g})$ is always closed on $\mathbb{R}^n \times \mathbb{R}^m$ (since
  finite-dimensional convex constraints $g_i$ are continuous), $X(f)$ need not be closed for
  discontinuous CN functions $f$: in Example 2.7 ($f(x) = (x_1 + x_2 - 1)^2 + \|x\|_0$),
  $((1/(k+1), 0), (1, 1/(k+1)^2, 0, 1)) \in X(f)$ converges to $((0, 0), (1, 0, 0, 1)) \notin X(f)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_prop2_2_cnPointSet_not_closed` (`Errata.lean`).
  - `Papers.arxiv_2202_07316.isClosed_cnPointSet_of_continuous` (`BasicProperties.lean`) adds
    continuity of `f`, `P.obj`, and `P.eqCon`.

### 4. Example 2.4 — Missing Factor of $2$ in Second CN Form (`main.tex:293`)

- **Source statement**: Writes a second weak uniform exact CN form for $f(x_1, x_2) = 2 x_1 x_2$ as
  $[0.5 (x_1 + x_2)^2 - 0.5 y_1 : x_1^2 + x_2^2 - y_1]$.
- **Note**: On $x_1^2 + x_2^2 - y_1 = 0$, $0.5 (x_1 + x_2)^2 - 0.5 (x_1^2 + x_2^2) = x_1 x_2$
  rather than $2 x_1 x_2$ (off by a factor of $2$; e.g., at $x = (1, 1)$ the unique feasible point
  $y_1 = 2$ yields $1 \ne 2 = f(1, 1)$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_example2_4_second_form` (`Errata.lean`) proves
    `¬ IsCNFormOn P₂_lit univ univ ex2_4_f` for the literal $0.5$-scaled formula.
  - `ex2_4_P₂` and `isWeakUniformExactCNFormOn_ex2_4_P₂` (`BasicProperties.lean`) use the
    rescaled form $[(x_1 + x_2)^2 - y_1 : x_1^2 + x_2^2 - y_1]$.

### 5. Proposition 2.7 — Differentiability and Derivative Positivity for Strong/Uniform Composition (`main.tex:340-344`)

- **Source statement**: Claims $\phi(f)$ preserves weak uniform and strong uniform (exact) CN
  for every monotone increasing convex $\phi : \mathbb{R} \to \mathbb{R}$.
- **Note**: While weak uniform (exact) CN composition holds for every monotone convex $\phi$
  (even without differentiability, via an auxiliary scalar epigraph variable `t`), strong uniform
  and uniform (exact) CN fail for degenerate $\phi$: taking the constant monotone convex function
  $\phi(t) = 0$ collapses $f(x) = x^2$ (strong uniform and strong uniform exact CN) to
  $\phi \circ f \equiv 0$, which is not strong uniform CN.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_prop2_7_strongUniform` (`Errata.lean`) establishes
    `IsStrongUniformCNOn univ f`, `IsStrongUniformExactCNOn univ f`, `ConvexOn ℝ univ φ`,
    `Monotone φ`, and `¬ IsStrongUniformCNOn univ (φ ∘ f)`.
  - `IsWeakUniformCNOn.comp_convexOn_monotone` and `IsWeakUniformExactCNOn.comp_convexOn_monotone`
    hold without differentiability (`AlgebraCN.lean`), while `IsStrongUniformCNOn.comp_convexOn_deriv_pos`,
    `IsStrongUniformExactCNOn.comp_convexOn_deriv_pos` add `Differentiable ℝ φ` and `∀ t, 0 < deriv φ t`,
    and `IsUniformCNOn.comp_convexOn_deriv_ge`, `IsUniformExactCNOn.comp_convexOn_deriv_ge` add
    `∃ c > 0, ∀ t, c ≤ deriv φ t`.

### 6. Remark After Theorem 3.2 — Positive Definiteness at Non-Optimal Points (`main.tex:508`)

- **Source statement**: Asserts that if $(\bm{x}^*, \bm{y}^*)$ is not optimal for `(CNP)`, then
  $B(\bm{x}^*, \bm{y}^*)$ is not positive definite or $\bm{d}^{*\top} B(\bm{x}^*, \bm{y}^*) \bm{d}^* = 0$.
- **Note**: At any non-optimal point where $B(z^*)$ is positive definite and $T(z^*)$ allows
  strict descent, `(WCNP1)(z*)` achieves a strictly negative minimum at $\bar{d} \ne 0$, where both
  $B(z^*) \succ 0$ and $\bar{d}^\top B(z^*) \bar{d} > 0$. For $f(x) = x^2$ with
  $g(x, y) = x^2 + y^2$, $g_1(x, y) = y$, $B = 2 I_2$, and $z^* = (1, 0)$, the minimizer is
  $\bar{z} = (0, 0)$ ($\bar{d} = (-1, 0)$) with $\bar{d}^\top B \bar{d} = 2 > 0$.
- **Counterexample**: `Papers.arxiv_2202_07316.counterexample_thm3_2_remark_posDef` (`Errata.lean`).

### 7. Theorems 3.4 and 3.5 — Local Optimality of `(CNP)` vs. `(CNO)` (`main.tex:577-600`)

- **Source statement**: Claims that if $(\bm{x}^*, \bm{y}^*) \in X(f)$ and $X(\bm{g}) \cap
  O(\bm{x}^*, \bm{y}^*) \cap K_w(\bm{x}^*, \bm{y}^*) = \emptyset$ (resp. $K_c$) for a
  neighborhood $O$ of $(\bm{x}^*, \bm{y}^*)$, then $(\bm{x}^*, \bm{y}^*)$ is locally optimal for
  `(CNP)` and $\bm{x}^*$ is locally optimal for `(CNO)`.
- **Note**: Local optimality of `(CNP)` at $(\bm{x}^*, \bm{y}^*)$ holds, but because the
  minimizing branch $Y_g(\bm{x})$ may jump discontinuously at $\bm{x}^*$, $\bm{x}^*$ need not be
  locally optimal for `(CNO)`: for $f(x) = \min(x^2, x^2 + 2x)$ with $g(x, y) = (x+y)^2 - y$ and
  $g_1(x, y) = y^2 - y$, $z^* = (0, 0) \in X(f)$ is an isolated branch minimizer for `(CNP)`, while
  $f(x) < 0 = f(0)$ for $x \in (-1, 0)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_thm3_4_thm3_5_local_cno` (`Errata.lean`).
  - `theorem3_4_cnp`, `theorem3_5_cnp` (`(CNP)` local optimality unconditionally) and
    `theorem3_4_cno`, `theorem3_5_cno` (`(CNO)` local optimality under a continuous slice selection
    near `x*` passing through `y*`) in `OptimalityConditions.lean`.

### 8. Theorem 3.6(i) — Missing Constraint Qualification (`main.tex:614-624`)

- **Source statement**: Asserts $\nabla g(\bm{x}^*, \bm{y}^*)^\top \bm{d} \ge 0$ for all
  $\bm{d} \in T_0(\bm{x}^*, \bm{y}^*)$ at every local minimizer of `(CNP)` without a constraint
  qualification.
- **Note**: Fails when $\nabla g_i(\bm{x}^*, \bm{y}^*)$ are linearly dependent (e.g., $g(x, y) = x^2 + y$
  and $g_1(x, y) = y^2$ at $z^* = (0, 0)$, where $\nabla g_1(0, 0) = 0$ and $d = (0, -1) \in T_0$
  gives $\langle \nabla g(0, 0), d \rangle = -1 < 0$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_thm3_6_i_without_cq` (`Errata.lean`).
  - `Papers.arxiv_2202_07316.theorem3_6_part1` (`OptimalityConditions.lean`) includes LICQ.

### 9. Theorem 4.2 — Factor of $1/2$ in Equation (38) (`main.tex:888`)

- **Source statement**: Equation (38) writes $\frac{\bar{\rho}}{2} \bm{d}_j^* + \nabla g(\bm{x}^*, \bm{y}^*)
  + \sum_{i=1}^r \alpha_i^* \nabla g_i(\bm{x}^*, \bm{y}^*) = 0$.
- **Note**: Differentiating $\nabla_j g(\bm{x}^*, \bm{y}^*)^\top \bm{d}_j + \frac{\bar{\rho}}{2} \|\bm{d}_j\|^2$
  yields $\bar{\rho} \bm{d}_j^*$ (projected to block $j$) rather than $\frac{\bar{\rho}}{2} \bm{d}_j^*$:
  even on $f(x_0, x_1) = (x_0 + 1)^2 + x_1^2$ with $\bar{\rho} = 2$ and $g_{j0}(x_j, y_j) = y_j$ at
  $z^* = 0$ (satisfying Slater's condition and `(UCNP)_j` minimization at $d_0^* = (-1, 0), d_1^* = 0$),
  neither the block-projected nor the unprojected $\frac{\bar{\rho}}{2}$-equation admits multipliers
  $\alpha^* \ge 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_thm4_2_eq38` (`DecomposableErrata.lean`).
  - `Papers.arxiv_2202_07316.theorem4_2_part2` (`Decomposable.lean`) formalizes the
    exact block KKT stationarity condition with $\bar{\rho} \bm{d}_j^*$.

### 10. Theorem 4.5(ii) — Consecutive-Step Limit and Fritz–John Normalization (`main.tex:966, 972, 974-980`)

- **Source statement**: Equations (44)–(47) claim that any limit point $(\bm{x}^*, \bm{y}^*)$ of
  an infinite Algorithm 1 trajectory (with bounded merit and bounded sublevel sets $S(\pi, g)$)
  belongs to $X(\bm{g})$ and satisfies $\eta \nabla g(\bm{x}^*, \bm{y}^*) + \sum_i \lambda_i \nabla g_i(\bm{x}^*, \bm{y}^*) = 0$
  with $\eta > 0$.
- **Note**:
  1. **Strict positivity $\eta > 0$ fails without a constraint qualification**: normalizing
     $\eta_j^k = 1 / (1 + \sum |\alpha_{ji}^{k+1}|)$ can send $\eta \to 0$. On the 2-block strongly
     uniform convex CN system $g(x_0, y_0, x_1, y_1) = x_0^2 + (y_0 - 2)^2 + x_1^2 + y_1^2$ with
     $g_{00} = y_0^2$, $g_{10} = y_1$, $z^k = (0, 2^{-k}, 0, 0)$, $\sigma_k = 8^{k+1}$,
     $\alpha_{00}^k = 2^{k+1} - 1$, $\alpha_{10}^k = 0$, all Algorithm 1 hypotheses and consecutive-step
     convergence hold and $z^k \to 0 \in X(\bm{g})$, where normalized Fritz–John holds with
     $\eta = 0, \lambda_{00} = 1, \lambda_{10} = 0$, while no multipliers with $\eta > 0$ exist.
  2. **Passing to the limit on non-separable objectives requires consecutive-step convergence (or block separability)**:
     passing $(\bm{x}_j^k, \bm{y}_j^k \mid (\bm{x}^{k-1}, \bm{y}^{k-1})_j)$ to the limit along a subsequence
     fails when $z^{k+1} - z^k \not\to 0$. On the 2-block convex-polynomial system
     $g = x_0^2 + \frac{1}{2}(x_0 + x_1)^2 + \frac{1}{2}(y_0 - 2)^2 + \frac{1}{2}(y_1 - 2)^2$ with
     $g_{j0} = x_j^2 - y_j$, $z^k = ((-1)^k, 1, (-1)^k, 1)$, $\alpha^k \equiv -1$, $\sigma_k = 2^k$,
     merit and level sets are bounded and $z^{2k} \to (1, 1, 1, 1) \in X(\bm{g})$, yet even normalized
     Fritz–John ($\eta \ge 0$) fails at $(1, 1, 1, 1)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_07316.counterexample_thm4_5_ii_non_kkt` (`DecomposableErrata.lean`).
  - `Papers.arxiv_2202_07316.counterexample_thm4_5_ii_fj_without_step_conv` (`DecomposableErrata.lean`).
  - `theorem4_5_part2b` (`Decomposable.lean`) proves normalized Fritz–John stationarity ($\eta \ge 0$,
    $\eta + \sum_{j,i} |\lambda_{ji}| = 1$) under consecutive-step convergence;
    `theorem4_5_part2b_separable` removes the consecutive-step assumption for block-separable
    objectives; and `theorem4_5_part2c_licq` establishes $\eta > 0$ and KKT multipliers under LICQ.

## Source & Attribution

- **Title**: *Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization*
- **Author(s)**: Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang
- **Copyright**: Copyright © 2022 Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07316 (`arXiv:2202.07316v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

All mathematical definitions, examples, lemmas, theorems, corollaries, repairs, and counterexamples
live strictly inside `namespace Papers.arxiv_2202_07316` and are built on canonical `Mathlib`,
`TauCeti`, and `PaperLib` types:

- Euclidean primal, auxiliary, and joint variable spaces `EuclideanSpace ℝ ι`, `EuclideanSpace ℝ κ`,
  and `EuclideanSpace ℝ (ι ⊕ κ)` (embedded via `pairEmb` and projected via `fstProj` / `sndProj`).
- Constrained convertible nonconvex programs `(CNP)` represented via
  `Optimization.NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty` (`PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`).
- Clarke subdifferential `TauCeti.clarkeSubdiff` (`PaperLib.Analysis.Variational.ClarkeCalculus`)
  for Noll's first-order models (`IsFirstOrderModelOn`).
- Hessians (`Optimization.hessianMatrix`, `PaperLib.Optimization.NonlinearProgramming.SecondOrder`),
  Frank–Wolfe quadratic attainment (`Optimization.exists_isMinOn_quad_add_linear_of_bddBelow`,
  `PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment`),
  KKT / LICQ / MFCQ (`PaperLib.Optimization.NonlinearProgramming.{KarushKuhnTucker,MFCQ}`),
  and Fritz–John optimality (`IsFritzJohnPoint`, `PaperLib.Optimization.NonlinearProgramming.FritzJohn`).
- Strong convexity (`StrongConvexOn`, `Mathlib.Analysis.Convex.Strong`,
  `TauCeti.Analysis.Convex.Strong`) shown equivalent to uniform convexity (`Def 2.1(ii)`).

### Summary of Formalized Content and Source Clarifications

Every theoretical definition, proposition, theorem, corollary, and worked mathematical example in
`main.tex` (up to `\end{document}`) is formalized under standard
Lean axioms. Verified mathematical discrepancies and missing hypotheses in the source preprint are
documented in `## Formalization Notes`, together with compiling counterexamples in
`Papers/arxiv_2202_07316/Errata.lean` and `Papers/arxiv_2202_07316/DecomposableErrata.lean`, and
amended formulations (constant-$B$ converses in Proposition 2.1, quadrant domains in Example 2.2,
continuity in Proposition 2.2(2), $1/2$-rescaling of Example 2.4's second form, derivative
positivity conditions for strong/uniform composition in Proposition 2.7, continuous CN-point
selections for `(CNO)` local optimality in Theorems 3.4–3.5, LICQ in Theorem 3.6, the exact
quadratic gradient in Theorem 4.2, and normalized Fritz–John stationarity under consecutive-step
convergence or block separability plus LICQ recovery of $\eta > 0$ in Theorem 4.5(ii)).

Standard well-definedness and typographical clarifications in `main.tex`:
- **Definition 1.2 (M3)** (`main.tex:145`): `IsFirstOrderModelOn` (`Defs.lean`) uses Noll's
  standard axiom $\limsup_{j \to \infty} \phi(y_j, x_j) \le \phi(y, x)$ (resolving the omitted
  `limsup` operand and stray `f(y_j) \le` prefix in `main.tex:145`).
- **Proposition 2.6** (`main.tex:330-335`): `IsExactCNOn.div` and its uniform variants
  (`AlgebraCN.lean`) include the standard nonvanishing denominator hypothesis `∀ x ∈ S₁, f₂ x ≠ 0`.
- **Example 3.2** (`main.tex:676, 682-686`): `ex32Prog` (`OptimalityConditions.lean`) aligns the
  objective `y₁^2 + y₃^2` with `main.tex:682` and Example 2.7 (fixing the display index typo
  `y₁^2 + y₂^2` at `main.tex:676`); `example3_2_wcnp_kkt_and_no_lcnp` (`Supplement.lean`) checks the
  `(WCNP)` KKT solution and failure of nonnegative `(LCNP)` KKT multipliers at `(0, 0, 0, 1, 0, 1)`.
- **Theorem 4.5** (`main.tex:966, 972`): `alg1Merit` (`Decomposable.lean`) uses $\sigma_k$ matching
  `main.tex:971` (resolving the $\rho_k$ display typo in `main.tex:972` and the repeated sentence on
  level-set boundedness at `main.tex:966`).

The empirical Matlab benchmark tables in Section 4 (Examples 4.2–4.5 floating-point iteration counts,
approximate iterates, and wall-clock runtimes in Tables 1–8) are experimental software outputs; all
underlying optimization formulations, decomposability structures, unique global optima, and block
overlap properties in Examples 4.1–4.5 are proved rigorously in `DecomposableExamples.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_07316.lean` | Root export module re-exporting all submodules |
| `Papers/arxiv_2202_07316/Defs.lean` | Definitions 1.1–1.2 (lower-/upper-$C^k$, first-order models) and Definitions 2.1–2.2 (weak/strong/uniform convexity, CN and exact CN forms, slice sets) |
| `Papers/arxiv_2202_07316/BasicProperties.lean` | Uniform/strong convexity equivalence, hierarchies, Propositions 2.1–2.2, Examples 2.1–2.7 |
| `Papers/arxiv_2202_07316/AlgebraCN.lean` | Propositions 2.3–2.7 (negation, conic/linear combinations, product, quotient, monotone convex composition) |
| `Papers/arxiv_2202_07316/OptimalityConditions.lean` | Section 3 cones, descent sets, Lagrangian, Theorems 3.1–3.6, Corollaries 3.1–3.5, Examples 3.1–3.2 |
| `Papers/arxiv_2202_07316/Decomposable.lean` | Section 4 block decomposition, Definition 4.1, Propositions 4.1–4.2, Theorems 4.1–4.4, Algorithm 1, Theorem 4.5 |
| `Papers/arxiv_2202_07316/DecomposableExamples.lean` | Section 4 worked examples (Examples 4.1–4.5) |
| `Papers/arxiv_2202_07316/Errata.lean` | Compiling counterexamples for Section 2–3 verified discrepancies in `main.tex` |
| `Papers/arxiv_2202_07316/DecomposableErrata.lean` | Compiling counterexamples for Section 4 verified discrepancies (`Theorem 4.2` eq. (38) and `Theorem 4.5(ii)`) |
| `Papers/arxiv_2202_07316/Supplement.lean` | Section 2 `ex2_7_f` remark refutations, `T₁ ∩ X(g)` subproblem criteria, Example 3.2 `(WCNP)` KKT check, `(CNP)_j` attainment, Theorem 4.5 infinite-trajectory joint witness |
