# Formalization of *Effective numerical computation of $p(x)-$Laplace equations in 2D* (`arXiv:2204.08054v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below apply to `aragon-bonder-rubio.tex` (`arXiv:2204.08054v2`, dated `2022-04-17`). Each entry has a compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions together with the amended statement proved under standard Lean axioms.

### 1. Exponent in the Vector Algebraic Recovery Formula (Section 2, line 167)

- **Source statement**: After setting $t_n = |\nu_n|$ in $|\nu_n|^{p-2}\nu_n + \nu_n = \eta_n + \nabla u_n$ and solving the scalar equation $t_n(t_n^{p-2} + 1) = |\eta_n + \nabla u_n|$, Section 2 (line 167) writes
  $$\nu_n = \frac{\eta_n + \nabla u_n}{t_n^{p-1} + 1}.$$
- **Note**: Factoring out $\nu_n$ from $|\nu_n|^{p-2}\nu_n + \nu_n = (t_n^{p-2} + 1)\nu_n$ requires dividing by $t_n^{p-2} + 1$ rather than $t_n^{p-1} + 1$ (notice that Section 3, line 244 writes the consistent denominator $x^{s-2} + 1$).
- **Lean counterexample**: `Papers.arxiv_2204_08054.erratum_line167_counterexample` in [`ScalarAlgorithm.lean`](Papers/arxiv_2204_08054/ScalarAlgorithm.lean). At $p = 3$ and $w = (6, 0) \in \mathbb{R}^2$, the scalar root is $t_n = 2$; dividing by $2^{3-1} + 1 = 5$ gives $(6/5, 0)$, which fails $\|\nu\|^{3-2}\nu + \nu = (6, 0)$.
- **Formalized statement**: `solveAlgVecEq`, `pLaplaceVec_add_self_eq_iff`, and `existsUnique_pLaplaceVec_add_self_eq` in [`ScalarAlgorithm.lean`](Papers/arxiv_2204_08054/ScalarAlgorithm.lean) use $(t^{p-2} + 1)^{-1} w$ (giving $(2, 0)$ in `solveAlgVecEq_three_six`).

### 2. Sign of the Divergence Forcing Vector in the Discrete Linear Step (Section 3.2, lines 225 and 229)

- **Source statement**: Section 3.2 defines the $N_{\mathrm{n}} \times 1$ divergence vector (line 225) by
  $$\mathtt{g}(k) = \int_\Omega (\eta - \nu)\cdot \nabla \phi_k\,dx$$
  and updates the finite element solution via (line 229)
  $$A \mathtt{u} = \mathtt{g} + \mathtt{f}.$$
- **Note**: Multiplying the continuous PDE $-\Delta u_n = \nabla \cdot (\eta_n - \nu_{n-1}) + f$ from (2.1) (line 140) by a test function $\phi_k \in H_0^1(\Omega)$ and integrating by parts gives
  $$\int_\Omega \nabla u_n \cdot \nabla \phi_k\,dx = \int_\Omega f \phi_k\,dx - \int_\Omega (\eta_n - \nu_{n-1})\cdot \nabla \phi_k\,dx,$$
  which matches Section 4 (line 358) and corresponds to $A \mathtt{u} = \mathtt{f} - \mathtt{g}$ (or defining $\mathtt{g}(k) = -\int_\Omega (\eta - \nu)\cdot\nabla\phi_k\,dx$). With the positive sign `g + f`, an exact discrete $p$-Laplacian solution $(u^*, \nu^*, \eta^*)$ fails to be a fixed point whenever $|\nabla u^*|^{p-2} \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2204_08054.erratum_lines225_229_sign_counterexample` in [`FEMDiscretization.lean`](Papers/arxiv_2204_08054/FEMDiscretization.lean) on the $2 \times 2$ unit-square triangulation `unitSquare2x2Mesh` with $p = 4$ and interior value $u^*_4 = 1$: `(A u*)_4 = 4 = f_4 - g_4 = 24 - 20`, whereas `g_4 + f_4 = 44 ≠ 4`.
- **Formalized statement**: `femDecompStep`, `femDecompStep_weakPoisson`, and `femDecompStep_fixedPoint_iff` in [`FEMDiscretization.lean`](Papers/arxiv_2204_08054/FEMDiscretization.lean) use `fVec - divVector T η ν`.

### 3. Unconstrained Multiplier in the Backward Direction of the Saddle-Point Characterization (Section 4.1, Theorem 4.2, lines 299–301)

- **Source statement**: Theorem 4.2 (lines 299–301, citing Glowinski Chapter VI, Theorem 2.1) states that $(u^*, \nu^*, \eta^*)$ is a saddle point of $\mathcal{L}_r$ if and only if $u^*$ is a solution of (4.1) and $\nabla u^* = \nu^*$.
- **Note**: While the forward implication holds, the backward implication omits the dual multiplier optimality condition $\eta^* = |\nabla u^*|^{p(x)-2}\nabla u^*$ a.e. on $\Omega$. In fact, maximizing $\mathcal{L}_r(u^*, \nu^*, \cdot)$ over $\eta$ enforces $\nabla u^* = \nu^*$ a.e., whereas minimizing $\mathcal{L}_r(\cdot, \cdot, \eta^*)$ over $(u, \nu)$ forces both the primal Euler–Lagrange equation and $\eta^* = |\nabla u^*|^{p(x)-2}\nabla u^*$ a.e.
- **Lean counterexample**: `Papers.arxiv_2204_08054.erratum_saddleBackward_counterexample` in [`VariationalSaddle.lean`](Papers/arxiv_2204_08054/VariationalSaddle.lean) on the unit disk in $\mathbb{R}^2$ with smooth non-constant exponent `witnessExp` ($2 < p(x) \le 3$): taking $f = 0$, $u^* = 0$, $\nu^* = 0$, and $\eta^* = (1, 0)$ satisfies `IsPrimalMin` and $\nabla u^* = \nu^*$, yet $(u^*, \nu^*, \eta^*)$ fails `IsSaddlePoint` for every $r \ge 0$.
- **Formalized statement**: `isSaddlePoint_forward`, `isSaddlePoint_backward`, `isSaddlePoint_iff`, and `exists_isSaddlePoint_iff` in [`VariationalSaddle.lean`](Papers/arxiv_2204_08054/VariationalSaddle.lean) prove that $(u^*, \nu^*, \eta^*)$ is a saddle point iff $u^*$ solves (4.1), $\nabla u^* = \nu^*$ a.e., and $\eta^* = J_{p(\cdot)}(\nabla u^*)$ a.e. (and equivalently $u^*$ solves (4.1) iff there exists $\eta^* \in L^{p'(\cdot)}(\Omega; \mathbb{R}^n)$ making $(u^*, \nabla u^*, \eta^*)$ a saddle point).

### 4. Omitted Positivity and $L^2$ Regularity Hypotheses in the Convergence Theorem (Section 4.2, Theorem 4.3, lines 332–340)

- **Source statement**: After introducing the augmented Lagrangian $\mathcal{L}_r$ for any $r \ge 0$ (line 282) and taking initial multipliers in $(L^{p'(x)}(\Omega))^N$ (lines 287 and 307), Theorem 4.3 (lines 332–340) states convergence $u_n \to u^*$ in $H_0^1(\Omega)$, $\nu_n \to \nu^*$ in $(L^2(\Omega))^N$, $\eta_{n+1}-\eta_n \to 0$ in $(L^2(\Omega))^N$, and boundedness of $\eta_n$ in $(L^2(\Omega))^N$ under the sole stated assumption $p(x) \ge 2$.
- **Note**: The proof relies on strict positivity $r > 0$, boundedness of $\Omega$, $p_+ < \infty$, and $(L^2(\Omega))^N$ regularity of both $\eta_1$ and $\eta^*$ (as in Glowinski Chapter VI, Theorem 5.1):
  1. When $r = 0$ and $\eta_1 = 0$, $f = 0$, `(0, 0, 0)` is a saddle point of $\mathcal{L}_0$, while Step (4.2) reduces to $0 = 0$ and leaves $u_n \in W_0^{1,p(\cdot)}(\Omega)$ completely undetermined.
  2. Even when $r = 1 > 0$, $\Omega$ is bounded, $p \ge 2$ is constant with $p_+ < \infty$, and $\eta^* \in (L^2(\Omega))^N$, an initial multiplier $\eta_1 \in (L^{p'(x)}(\Omega))^N \setminus (L^2(\Omega))^N$ (permitted by lines 287 and 307) propagates the non-$L^2$ singularity along $\eta_{k+1} = \eta_k + r(\nabla u_k - \nu_k)$ because $\nabla u_k, \nu_k \in (L^2(\Omega))^N$, so $\eta_k \notin (L^2(\Omega))^N$ for all $k \ge 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2204_08054.erratum_glowinski_r_zero_counterexample` in [`GlowinskiConvergence.lean`](Papers/arxiv_2204_08054/GlowinskiConvergence.lean) on the unit disk in $\mathbb{R}^2$ with $p \equiv 2$, $f = 0$, $r = 0$, and saddle point $(0, 0, 0)$: taking $u_k = k \cdot u_0$ (for a nonzero bump $u_0 \in \mathscr{D}(\Omega)$), $\nu_k = 0$, $\eta_k = 0$ satisfies `IsVariationalDecompSeq`, while `W1px0.toH10L _ (u k)` diverges in $H_0^1(\Omega)$.
  - `Papers.arxiv_2204_08054.erratum_glowinski_eta_not_l2_counterexample` in [`GlowinskiErrata.lean`](Papers/arxiv_2204_08054/GlowinskiErrata.lean) on the bounded square `ex4Domain = (-1, 1)^2 ⊆ B(0, 2)` with constant $p \equiv 4 \ge 2$, $r = 1 > 0$, $f = 0$, and saddle point $(0, 0, 0)$ satisfying $\eta^* = 0 \in L^2$: choosing $\eta_1(x) = (0, |x_0|^{-1/2}) \in (L^{4/3}(\Omega))^2 \setminus (L^2(\Omega))^2$ and $u_k = 0$ yields a valid sequence in `IsVariationalDecompSeq` for which $\eta_k \notin (L^2(\Omega))^2$ for every $k \ge 1$ and no $L^2$-bound on $(\eta_k)$ exists.
- **Formalized statement**: `glowinski_convergence` and `glowinski_convergence_lp` in [`GlowinskiConvergence.lean`](Papers/arxiv_2204_08054/GlowinskiConvergence.lean) prove all four convergence and boundedness conclusions directly under standard Lean axioms under the explicit hypotheses $p \in \mathscr{P}(\mathbb{R}^{n+1})$, $2 \le p_-$, bounded open $\Omega \subseteq B(c, R)$, $0 < r$, and $\eta_1, \eta^* \in L^2(\Omega; \mathbb{R}^{n+1})$ (accompanied by `witness_glowinski_convergence_nonconst` in [`GlowinskiErrata.lean`](Papers/arxiv_2204_08054/GlowinskiErrata.lean) for non-constant `witnessExp`).

## Source & Attribution

- **Title**: *Effective numerical computation of $p(x)-$Laplace equations in 2D*
- **Author(s)**: Adriana Aragon, Julian Fernandez Bonder, Diana Rubio
- **Copyright**: Copyright © 2022 Adriana Aragon, Julian Fernandez Bonder, Diana Rubio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08054 (`arXiv:2204.08054v2`, source `aragon-bonder-rubio.tex`, 2022-04-17); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization of the mathematical definitions, variational theory, convergence proofs, finite element discretization, and analytical PDE benchmarks from `arXiv:2204.08054v2` (`aragon-bonder-rubio.tex`), formalized in **Lean 4** (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` variable-exponent Sobolev, $p$-Laplace, and planar $P_1$ finite element infrastructure.

### Formalization Scope

- **Fully formalized under standard Lean axioms**:
  - Continuous decomposition–coordination iteration, scalar root reduction $t^{p-1} + t = r$, vector algebraic solver, and bisection convergence (Sections 1–2).
  - 2D $P_1$ triangular mesh geometry, stiffness matrix assembly, Dirichlet lifting, sufficient reachability criterion for interior symmetric positive definiteness, discrete Poisson well-posedness, discrete decomposition–coordination step with bisection limit, fixed-point characterization, relative-error stopping criterion, and a concrete $2 \times 2$ unit-square witness with discontinuous exponent (Section 3; empirical MATLAB software timings $\sim 75\text{s}$–$81\text{s}$, $52\text{s}$ and $100 \times 100$ mesh visualizations in Sections 3 and 5 are computational runs in the external MATLAB script rather than mathematical theorems).
  - Primal variable-exponent variational problem (4.1), Euler–Lagrange equivalence, `EReal`-valued augmented Lagrangian $\mathcal{L}_r$, repaired saddle-point characterization, and first-order optimality conditions (Section 4.1).
  - Variational decomposition–coordination sequence, direct Lyapunov proof of Glowinski's strong convergence theorem in $H_0^1(\Omega) \times L^2(\Omega)^N$ under the explicit hypotheses $0 < r$, bounded open $\Omega \subseteq B(c, R)$, $p \in \mathscr{P}(\mathbb{R}^{n+1})$ with $2 \le p_- \le p_+ < \infty$, and $\eta_1, \eta^* \in L^2(\Omega)^{n+1}$ (see `## Formalization Notes` for the $r = 0$ and $r > 0$, $\eta_1 \notin L^2$ counterexamples), and $r = 1$ equivalence with the continuous iteration (Section 4.2).
  - Exact classical and weak solutions, unique solvability, and variational properties for all five PDE test problems in Section 5 (Examples 1–5).
  - Compiling counterexamples and adjusted formulations for four statement discrepancies documented in `## Formalization Notes`.

## Section-to-Module Map

| Paper section | Source lines / references | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | (1.1) (lines 91–130) | [`VariationalSaddle.lean`](Papers/arxiv_2204_08054/VariationalSaddle.lean), [`FEMDiscretization.lean`](Papers/arxiv_2204_08054/FEMDiscretization.lean), [`NumericalExamples.lean`](Papers/arxiv_2204_08054/NumericalExamples.lean) | `IsPrimalMin`, `isPrimalMin_iff_weakEq`, `existsUnique_discretePoisson`, weak PDE solutions in Examples 1–5 |
| Section 2 | (2.1)–(2.3) (lines 131–168) | [`ScalarAlgorithm.lean`](Papers/arxiv_2204_08054/ScalarAlgorithm.lean) | `scalarRoot`, `existsUnique_scalarRoot`, `solveAlgVecEq`, `bisectionInterval`, `tendsto_bisectionMidpoint`, `IsWeakPoissonStep`, `IsDecompCoordIter`, `exists_decompCoordIter_witness_unitDisk`, `erratum_line167_counterexample` |
| Section 3 | Mesh, $P_1$ FEM, §3.1–§3.3 (lines 174–265) | [`FEMDiscretization.lean`](Papers/arxiv_2204_08054/FEMDiscretization.lean) | `Triangulation2D`, `stiffnessMatrix`, `interiorStiffness`, `posDef_interiorStiffness_of_dirichlet_reachable`, `existsUnique_discretePoisson`, `femDecompStep`, `femDecompStep_bisection`, `femDecompStep_fixedPoint_iff`, `relError`, `IsConverged`, `unitSquare2x2Mesh`, `exists_nontrivial_femDecompStep_unitSquare2x2`, `erratum_lines225_229_sign_counterexample` |
| Section 4.1 | (4.1), $\mathcal{L}_r$, Definition 4.1, Theorem 4.2 (lines 267–302) | [`VariationalSaddle.lean`](Papers/arxiv_2204_08054/VariationalSaddle.lean) | `primalObj`, `IsPrimalMin`, `isPrimalMin_iff_weakEq`, `l2Penalty`, `augLagrangian`, `IsSaddlePoint`, `isSaddlePoint_forward`, `isSaddlePoint_backward`, `isSaddlePoint_iff`, `exists_isSaddlePoint_iff`, `IsSaddlePoint.primal_weak_eq`, `IsSaddlePoint.dual_var_ineq`, `witness_exists_nonzero_saddle`, `witness_exists_nonzero_saddle_memLp_two`, `erratum_saddleBackward_counterexample` |
| Section 4.2 | (4.2)–(4.4), Theorems 4.3–4.4 (lines 305–381) | [`GlowinskiConvergence.lean`](Papers/arxiv_2204_08054/GlowinskiConvergence.lean) | `IsVariationalDecompSeq`, `IsVariationalDecompSeq.step_a_eq`, `IsVariationalDecompSeq.memLp_two_eta`, `glowinski_convergence`, `glowinski_convergence_lp`, `decompCoordIter_iff_variationalDecompSeq`, `witness_glowinski_convergence`, `erratum_glowinski_r_zero_counterexample` |
| Section 4.2 (companion) | Theorem 4.3 (lines 332–340) | [`GlowinskiErrata.lean`](Papers/arxiv_2204_08054/GlowinskiErrata.lean) | `witness_glowinski_convergence_nonconst`, `erratum_glowinski_eta_not_l2_counterexample` |
| Section 5 | Examples 1–5 (lines 383–527) | [`NumericalExamples.lean`](Papers/arxiv_2204_08054/NumericalExamples.lean) | `ex1Domain`, `ex1Sol`, `weak_pHarmonic_ex1Sol`, `ex2Domain`, `ex2Sol`, `weak_torsion_ex2Sol`, `exists_w1p_ex2Sol_weak_torsion`, `ex3Domain`, `ex3Exp`, `ex3ExpGlobal`, `ex3Sol`, `weak_pxHarmonic_ex3Sol`, `ex4Domain`, `existsUnique_ex4_torsionSol_p115`/`p4`/`p50`, `ex5Domain`, `ex5Exp`, `IsEx5WeakTorsionSol`, `isEx5WeakTorsionSol_iff_isMinOn`, `IsEx5WeakTorsionSol.eq` |
| Umbrella | Sections 1–5 | [`../arxiv_2204_08054.lean`](Papers/arxiv_2204_08054/) | Re-exports all six submodules |

Supporting reusable variable-exponent Lebesgue–Sobolev modules created alongside this paper live in `PaperLib.Analysis.VariableLebesgue.Space` and `PaperLib.Analysis.VariableLebesgue.Sobolev`.

## Verification

```bash
lake build PaperLib.Analysis.VariableLebesgue.Space PaperLib.Analysis.VariableLebesgue.Sobolev
lake exe runLinter --no-build PaperLib.Analysis.VariableLebesgue.Space PaperLib.Analysis.VariableLebesgue.Sobolev
lake exe axioms --module Papers.arxiv_2204_08054
lake exe axioms --module PaperLib.Analysis.VariableLebesgue.Space
lake exe axioms --module PaperLib.Analysis.VariableLebesgue.Sobolev
lake exe module-system Papers.arxiv_2204_08054 PaperLib.Analysis.VariableLebesgue.Space PaperLib.Analysis.VariableLebesgue.Sobolev
```
