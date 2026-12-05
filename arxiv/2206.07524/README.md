# Solving Fuzzy Quadratic Programming Problems with a Proposed Algorithm (`arXiv:2206.07524v1`)

Lean 4 formalization of Sajal Chakroborty, *"Solving Fuzzy Quadratic Programming Problems with a Proposed Algorithm"* (`arXiv:2206.07524v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on minor typographical and statement discrepancies encountered when formalizing Sajal Chakroborty, *"Solving Fuzzy Quadratic Programming Problems with a Proposed Algorithm"* (`arXiv:2206.07524v1`, `SajalFQP.tex`).

1. **Definition 2.1 (`SajalFQP.tex:71`) — Membership function domain**:
   - **Source text**: Introduces a fuzzy set $\tilde{A}$ in a universal set $\mathcal{X}$ with membership function $\mu_{\tilde{A}} : \mathbb{R} \to [0, 1]$.
   - **Formalization note**: For a general universal set $\mathcal{X}$, the domain of $\mu_{\tilde{A}}$ is $\mathcal{X}$ rather than $\mathbb{R}$. The formalization bridges directly to `FuzzySet.IsUnitIntervalValued` over an arbitrary universe `X`.

2. **Definition 2.6 (`SajalFQP.tex:101`) — Triangular membership numerator on $[a_1, a_2]$**:
   - **Source text**: Writes the first branch of $\mu_{\tilde{A}}(x)$ for $x \in [a_1, a_2]$ as $\frac{x - a_2}{a_2 - a_1}$ (which is nonpositive on $[a_1, a_2)$).
   - **Formalization note**: The standard triangular membership function is $\frac{x - a_1}{a_2 - a_1}$ on $[a_1, a_2]$ (matching the $\alpha$-cut lower endpoint $A_\alpha^L = a_1 + \alpha(a_2 - a_1)$ in line 108). `TriangularFuzzyNum.toFuzzyNumber` uses `FuzzyNumber.triangular` and satisfies `TriangularFuzzyNum.apply_of_lt`.

3. **Equations (1), (3), (5), (6), and (7) (`SajalFQP.tex:58, 144, 187, 196, 205`) — Constraint index range**:
   - **Source text**: Indexes constraints by $i = 1, \dots, n$, reusing the variable count $n$.
   - **Formalization note**: `FuzzyQP` separates the finite variable index type `ι` from the finite constraint index type `κ`, recovering square systems as the special case `κ = ι`.

4. **Section 3, Proposition 3.1 (`SajalFQP.tex:157–174`) — Levelwise $\alpha$-cut matrix definiteness**:
   - **Source text**: States Proposition 3.1 for a symmetric positive semidefinite fuzzy matrix $\tilde{Q}$ without explicitly spelling out the $\alpha$-cut levelwise matrices $Q_\alpha^L$ and $Q_\alpha^U$.
   - **Formalization note**: Since $Q_\alpha^L = (1 - \alpha) Q^1 + \alpha Q^2$ and $Q_\alpha^U = (1 - \alpha) Q^3 + \alpha Q^2$, positive (semi)definiteness of the vertex matrices $Q^1, Q^2, Q^3$ implies positive (semi)definiteness for all $\alpha \in [0, 1]$ (`FuzzyQP.lowerQuad_posSemidef_of_vertices`, `FuzzyQP.upperQuad_posSemidef_of_vertices`, `FuzzyQP.lowerQuad_posDef_of_vertices`, `FuzzyQP.upperQuad_posDef_of_vertices`). `FuzzyQP.isFuzzyConvexOn_obj` and `FuzzyQP.isStrictFuzzyConvexOn_obj` state the convexity results directly in terms of `(P.lowerQuad α).PosSemidef` / `(P.upperQuad α).PosSemidef` (and `PosDef` for strict convexity) on the nonnegative orthant.

5. **Section 4, Steps 4–5 (`SajalFQP.tex:216, 226`) — Gradient Lipschitz constants and nonnegativity constraints**:
   - **Source text**: Describes $K_\alpha$ and $M_\alpha$ as Lipschitz constants of $z_\alpha^L$ and $z_\alpha^U$ (rather than of their gradients $\nabla z_\alpha^L$ and $\nabla z_\alpha^U$), and writes $\mathbb{S}_L = \{x : A_\alpha^L x \le b_\alpha^L\}$ and $\mathbb{S}_U = \{x : A_\alpha^U x \le b_\alpha^U\}$ without repeating the $x \ge 0$ constraints of Equations (6) and (7).
   - **Formalization note**: A non-linear quadratic objective is not globally Lipschitz on $\mathbb{R}^n$, whereas its gradient $x \mapsto Q x + c$ is globally Lipschitz (`norm_qpGrad_sub_le`). `ProjectedGradient.lean` states Steps 4–5 with Lipschitz constants of `qpGrad` and projection onto the full feasible sets `FuzzyQP.euclidLowerFeasibleSet α` and `FuzzyQP.euclidUpperFeasibleSet α` incorporating $x \ge 0$.

6. **Section 4 (`SajalFQP.tex:48, 192–208`) — Ordering of parametric QP optimal values**:
   - **Source text**: States that the solutions of Equations (6) and (7) provide lower and upper bounds on the FQP objective.
   - **Formalization note**: Pointwise on the nonnegative orthant, $z_\alpha^L(x) \le z_\alpha^U(x)$ holds unconditionally for all $\alpha \in [0, 1]$ (`FuzzyQP.lowerObj_le_upperObj`). Because $b_\alpha^L \le b_\alpha^U$ while $A_\alpha^L x \le A_\alpha^U x$ for $x \ge 0$, the feasible region $\mathbb{S}_U(\alpha)$ need not be a subset of $\mathbb{S}_L(\alpha)$ when $b_\alpha^L < b_\alpha^U$; `FuzzyQP.lowerObj_opt_le_upperObj_opt_of_subset` proves $\min_{\mathbb{S}_L(\alpha)} z_\alpha^L \le \min_{\mathbb{S}_U(\alpha)} z_\alpha^U$ whenever $\mathbb{S}_U(\alpha) \subseteq \mathbb{S}_L(\alpha)$ (in particular whenever $b_\alpha^L = b_\alpha^U$, proved in `FuzzyQP.upperFeasibleSet_subset_lowerFeasibleSet_of_rhs_eq`).

7. **Section 5 (Equations (8) and (9)) & Section 6 (Table 1) — Numerical example expressions and spectral definiteness**:
   - **Typographical $\alpha$-cut expressions**: From $\tilde{a}_{22} = (-2, -1, -0.5)$ and $\tilde{b}_2 = (3, 4, 5)$ in the unnumbered Section 5 example, the exact $\alpha$-cuts are $b_{2,\alpha}^L = 3 + \alpha$, $a_{22,\alpha}^U = -0.5 - 0.5\alpha$, and $b_{2,\alpha}^U = 5 - \alpha$, whereas Equation (8) prints $2 + 2\alpha$ and Equation (9) prints $0.5 - 0.5\alpha$ and $6 - 2\alpha$. `liuExampleFQP_lowerRhs_apply`, `liuExampleFQP_upperMat_apply`, `liuExampleFQP_upperRhs_apply`, and `liuExampleFQP_alphaCut_errata_check` verify the exact $\alpha$-cuts from the Section 5 example (which also yield the Table 1 optimal value $-4.0833 \approx -49/12$ at $\alpha = 0$ in `liuExampleFQP_lower_zero_opt`).
   - **Definiteness at $\alpha = 0$ and exact $\alpha = 1$ optimum**: For `liuExampleFQP`, $Q_\alpha^U$ is positive definite for all $\alpha \in [0, 1]$ (`liuExampleFQP_upperQuad_posDef`) and $Q_\alpha^L$ is positive definite for $\alpha \in [1/10, 1]$ (`liuExampleFQP_lowerQuad_posDef`), whereas at $\alpha = 0$ the lower Hessian $Q_0^L = \begin{pmatrix} 4 & -3 \\ -3 & 2 \end{pmatrix}$ has determinant $-1 < 0$ and is indefinite (`not_liuExampleFQP_lowerQuad_posSemidef_zero`). Even so, $(11/12, 1/6)$ is the unique global minimizer of $z_0^L$ on $\mathbb{S}_L(0)$ with value $-49/12$ (`liuExampleFQP_lower_zero_opt`, `liuExampleFQP_lower_zero_unique_opt`), and at $\alpha = 1$ the exact common global minimum is $(17/20, 1/20)$ with value $-167/80 = -2.0875$ (`liuExampleFQP_one_opt`, where Table 1 lists $-2.0872$ from finite-tolerance iterative termination).

## Source & Attribution

- **Title**: *Solving Fuzzy Quadratic Programming Problems with a Proposed Algorithm*
- **Author(s)**: Sajal Chakroborty
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.07524 (`arXiv:2206.07524v1`); arXiv math.GM (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2206_07524` and build directly on canonical `FuzzySet`, `FuzzyNumber`, `Optimization.qpObj`, `Optimization.IsQPFeasible`, `Optimization.IsQPPrimalOpt`, `Optimization.convexProj`, `Matrix.PosSemidef`, and `Matrix.PosDef` definitions. Every proof uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

1. **`Papers/arxiv_2206_07524/Defs.lean`** — Definitions (Sections 1–4):
   - `TriangularFuzzyNum`, `TriangularFuzzyNum.toFuzzyNumber`, `TriangularFuzzyNum.alphaLower`, `TriangularFuzzyNum.alphaUpper` (Definition 2.6, bridged to `FuzzyNumber` and `FuzzySet`).
   - `FuzzyNumberLe`, `FuzzyNumberLt`, `IsFuzzyConvexOn`, `IsStrictFuzzyConvexOn`, and `FuzzyOptProblem` (Definitions 2.7–2.8).
   - `IsNonnegQPFeasible`, `nonnegQPFeasibleSet`, `FuzzyQP`, induced $\alpha$-cut parameters (`lowerCost`, `upperCost`, `lowerQuad`, `upperQuad`, `lowerMat`, `upperMat`, `lowerRhs`, `upperRhs`), fuzzy objective `obj`, parametric quadratic objectives `lowerObj` / `upperObj`, and feasible regions `lowerFeasibleSet`, `upperFeasibleSet`, and `alphaFeasibleSet` (Equations (1), (3), (5), (6), and (7)).

2. **`Papers/arxiv_2206_07524/ConvexityAndBounds.lean`** — Fuzzy Convexity & Parametric Bounds (Sections 2–4):
   - $\alpha$-cut endpoint monotonicity and closed-form interval arithmetic (`TriangularFuzzyNum.levelSet_add`, `levelSet_smul_of_nonneg`, `levelSet_smul_of_nonpos`, `levelSet_mul`, `apply_of_lt`).
   - Identification of `(P.obj x).lower α` and `(P.obj x).upper α` with `P.lowerObj α x` and `P.upperObj α x` on the nonnegative orthant (`FuzzyQP.lower_obj_eq_lowerObj`, `FuzzyQP.upper_obj_eq_upperObj`).
   - Proposition 3.1: preservation of positive (semi)definiteness under convex combinations and from vertex matrices to $\alpha$-cuts, fuzzy convexity (`FuzzyQP.isFuzzyConvexOn_obj`) and strict fuzzy convexity (`FuzzyQP.isStrictFuzzyConvexOn_obj`) of the quadratic objective on the nonnegative orthant, convexity/closedness of the parametric feasible sets, local-to-global optimality (`FuzzyQP.isQPPrimalOpt_lower_of_isLocalMinOn`, `FuzzyQP.isQPPrimalOpt_upper_of_isLocalMinOn`), and uniqueness under positive definiteness.
   - Section 4 parametric inequalities and Step-6 modal coincidence: `FuzzyQP.lowerObj_le_upperObj`, monotonicity in $\alpha \in [0, 1]$ (`FuzzyQP.lowerObj_mono_alpha`, `FuzzyQP.upperObj_anti_alpha`), coincidence of lower and upper QPs at $\alpha = 1$ (`FuzzyQP.lowerObj_one_eq_upperObj_one`, `FuzzyQP.lowerFeasibleSet_one_eq_upperFeasibleSet_one`, `FuzzyQP.isQPPrimalOpt_lower_one_iff_upper_one`), and optimal value ordering under feasible set inclusion (`FuzzyQP.lowerObj_opt_le_upperObj_opt_of_subset`).

3. **`Papers/arxiv_2206_07524/ProjectedGradient.lean`** — Projected Gradient Descent (Section 4, Steps 4–5):
   - Euclidean quadratic objective `euclidQPObj` and gradient `qpGrad`, exact second-order Taylor increment (`euclidQPObj_sub_eq`), $L$-smooth quadratic upper bound (`euclidQPObj_le_quadratic_upper`), and positive-semidefinite convexity lower bound (`euclidQPObj_ge_linear_lower`).
   - Projected gradient operator `pgStep` and iteration `pgIter` using `Optimization.convexProj`, establishing feasibility invariance (`pgStep_mem`, `pgIter_mem`), sufficient descent (`euclidQPObj_pgStep_le`), monotone objective decrease (`antitone_euclidQPObj_pgIter`), fixed-point global optimality (`pgStep_eq_self_iff_isMinOn`), and $O(1/k)$ suboptimality bounds (`euclidQPObj_pgIter_sub_le`), together with specializations to `FuzzyQP.lowerPGStep`, `FuzzyQP.lowerPGIter`, `FuzzyQP.upperPGStep`, and `FuzzyQP.upperPGIter`.

4. **`Papers/arxiv_2206_07524/NumericalExample.lean`** — Numerical Example & Table 1 Verification (Sections 5–6):
   - Liu's two-variable triangular FQP instance `liuExampleFQP : FuzzyQP (Fin 2) (Fin 2)` (unnumbered Section 5 example), closed-form $\alpha$-cut parameters (Equations (8) and (9)), and joint feasibility of `0` across $\alpha \in [0, 1]$.
   - Spectral definiteness characterization: `liuExampleFQP_upperQuad_posDef` across $\alpha \in [0, 1]$, `liuExampleFQP_lowerQuad_posDef` on $\alpha \in [1/10, 1]$, and indefiniteness of `liuExampleFQP.lowerQuad 0` (`not_liuExampleFQP_lowerQuad_posSemidef_zero`).
   - Exact global optima and objective values: `(11/12, 1/6)` with objective `-49/12` (`≈ -4.0833`) for the lower QP at $\alpha = 0$ (`liuExampleFQP_lower_zero_opt`), `(1/2, 0)` with objective `-1` for the upper QP at $\alpha = 0$ (`liuExampleFQP_upper_zero_opt`), and `(17/20, 1/20)` with coinciding objective `-167/80 = -2.0875` at $\alpha = 1$ (`liuExampleFQP_one_opt`).

See `## Formalization Notes` for minor statement discrepancies and formalization notes on the source preprint.
