# Monotone Methods for Semilinear Parabolic and Elliptic Equations on Graphs (`arxiv-2208.06637`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled TeX source `sx1f.tex` of Yuanyang Hu and Chengxia Lei, *Monotone methods for semilinear parabolic and elliptic equations on graphs*, `arXiv:2208.06637v6` (submitted 2022-08-13, updated 2022-10-15). Every mathematical statement discrepancy below is accompanied by compiling counterexamples on finite, simple, undirected, connected weighted graphs in `Papers/arxiv_2208_06637/Errata.lean`.

### 1. Theorem 4.5 (`sx1f.tex`, L1197–1211): Unordered Inequality (4.12) and Continuity for Picard Convergence

- **Source statement**: Theorem 4.5 assumes $f(x, u) - f(x, v) \ge -M(u - v)$ for all $x \in \bar{\Omega}$ and $u, v \in [\underline{c}, \bar{c}]$ (equation (4.12)), omitting the ordering condition $u \ge v$, and does not assume continuity of $f(x, \cdot)$ on $[\underline{c}, \bar{c}]$. The proof (L1315–1352) defines monotone Picard iterates $(-\Delta_\Omega + M) u_{m+1} = f(x, u_m) + M u_m$ and passes to the limit $f(x, u_m) \to f(x, u_\infty)$.
- **Counterexamples (`Errata.lean`)**:
  - **Unordered (4.12) collapses to affine reactions**: Without $u \ge v$, swapping $u$ and $v$ in (4.12) forces $f(x, u) - f(x, v) = -M(u - v)$ identically (`erratum_thm44_unordered_forces_affine`), excluding every nonlinear reaction term in the paper—in particular the logistic term $f(r) = r(a - b r)$ ($a, b > 0$) on $[0, a/b]$ fails unordered (4.12) for every $M > 0$ (`erratum_thm44_logistic_fails_unordered`).
  - **Discontinuous Picard limit**: Under the intended ordered one-sided Lipschitz condition $v \le u \implies f(x, u) - f(x, v) \ge -M(u - v)$ without continuity of $f(x, \cdot)$, on $K_2$ with $\Omega = \{0\}$, Dirichlet $\phi = 0$, $f(r) = 1$ for $r < 1$ and $f(r) = 2$ for $r \ge 1$ ($M = 1$), $\underline{u} \equiv 0$, $\bar{u}(0) = 3$, $\bar{u}(1) = 0$, the Picard iterates $\underline{u}_m(0) = 1 - 2^{-m}$ converge monotonically to $u_\infty(0) = 1$, which does not solve $-\Delta_\Omega u = f(u)$ since $1 \ne 2 = f(1)$ (`erratum_thm44_discontinuous_picard_fails`).
- **Amended formalization**: `elliptic_bvp_monotone_method` (`EllipticMonotone.lean`) assumes the ordered one-sided Lipschitz condition `v ≤ u → -M * (u - v) ≤ f x u - f x v` together with `ContinuousOn (f x)` on $[\underline{c}, \bar{c}]$, explicitly producing the Picard sequences `u_low_seq`, `u_up_seq` satisfying $(-\Delta_\Omega + M) u_{m+1} = f(x, u_m) + M u_m$ and converging to the minimal and maximal solutions in $[\underline{u}, \bar{u}]$. Remark 4.6 (two-sided Lipschitz, which implies continuity) is formalized in `elliptic_bvp_monotone_method_lipschitz`.

### 2. Section 5.1 Monotonicity and Convergence Theorems (`sx1f.tex`, L1526–1531, L1585–1597, L1601–1606): Boundedness, Continuity, and Equilibrium Equation

- **Source statements**: Theorems 5.2 (L1526–1531) and 5.4 (L1601–1606) assert that any monotone nondecreasing (or nonincreasing) global solution $u(x, t)$ of the autonomous parabolic initial-boundary value problem of Section 5.1.1 (resp. Cauchy problem of Section 5.1.2) converges uniformly as $t \to +\infty$ to a solution of the elliptic problem (1.11) (resp. (1.9)), without assuming that $u$ is bounded on $\bar{\Omega} \times [0, \infty)$ (resp. $V \times [0, \infty)$) or that $f(x, \cdot)$ is continuous. Furthermore, both Theorem 5.3 (`sx1f.tex`, L1585–1597) and Theorem 5.4 (`sx1f.tex`, L1601–1606) reference (1.9) (which includes general drift $\vec{b}$ and potential $c$), whereas their proofs operate on the pure-Laplacian steady-state operator $-\Delta_V e = f(x, e)$.
- **Counterexamples (`Errata.lean`)**:
  - **Unbounded monotone global solutions**: On the unit-weight complete graph $K_2$ with $\mu \equiv 1$ and $\Omega = \{0\}, \partial\Omega = \{1\}$, the monotone solution $u(x, t) = t$ of the Neumann IBV $u_t - \Delta_\Omega u = 1$ (`erratum_thm45_unbounded_ibv_neumann`), the monotone solution $u(0, t) = t, u(1, t) = 0$ of the Dirichlet IBV $u_t - \Delta_\Omega u = u + 1$ (`erratum_thm45_unbounded_ibv_dirichlet`), and the monotone solution $u(x, t) = t$ of the Cauchy problem $u_t - \Delta_V u = 1$ (`erratum_thm45c_unbounded_cauchy`) admit no finite limits as $t \to +\infty$.
  - **Discontinuous reaction term**: For $f(x, r) = 1 - r$ if $r < 1$ and $f(x, r) = 1$ if $r \ge 1$, the bounded strictly monotone global solution $u(x, t) = 1 - e^{-t}$ converges uniformly to $e \equiv 1$, which solves neither $-\Delta_V e = f(x, e)$ nor the Neumann BVP $-\Delta_\Omega S = f(x, S)$ (`erratum_thm45_45c_discontinuous_non_equilibrium`).
  - **Drift/potential mismatch in (1.9)**: For $f \equiv 0$, $\vec{b} = 0$, $c \equiv 1$, the bounded constant solution $u \equiv 1$ of $u_t - \Delta_V u = 0$ converges to $1$, which does not satisfy $-\Delta_V e + c(x) e = 0$ (`erratum_thm45c_drift_mismatch`).
- **Amended formalization**: `parabolic_ibv_tendsto_of_monotone` / `parabolic_ibv_tendsto_of_antitone` (`MonotonicityConvergenceIBV.lean`) and `parabolic_cauchy_tendsto_of_monotone` / `parabolic_cauchy_tendsto_of_antitone` (`MonotonicityConvergenceCauchy.lean`) explicitly assume $u(x, t) \in [a, b]$ and continuity of $f(x, \cdot)$ on $[a, b]$, and Section 5.1.2 (`parabolic_cauchy_monotone_of_subsol`, `parabolic_cauchy_antitone_of_supersol`, and the convergence theorems in `MonotonicityConvergenceCauchy.lean`) formulates the Cauchy steady-state sub-/supersolution and equilibrium equations with $\vec{b} = 0, c = 0$.

### 3. Theorem 5.5 (`sx1f.tex`, L1669–1679): Threshold Condition for Positive Equilibrium Existence

- **Source statement**: Theorem 5.5 asserts unconditionally for all $a, b > 0$ that the Dirichlet elliptic logistic equation $-\Delta_\Omega u = u(a - b u)$ on $\Omega$ with $u = 0$ on $\partial\Omega$ admits a unique positive solution $u_s(x)$, before branching on whether $a > \lambda_1$ or $a \le \lambda_1$.
- **Counterexamples (`Errata.lean` & `ApplicationsIBV.lean`)**: Multiplying $-\Delta_\Omega v = v(a - b v)$ by the positive principal Dirichlet eigenfunction $\phi_1$ and integrating by parts gives $(a - \lambda_1) \int_\Omega \phi_1 v \, d\mu = b \int_\Omega \phi_1 v^2 \, d\mu > 0$, forcing $a > \lambda_1$. Thus no positive solution of the Dirichlet elliptic logistic equation exists whenever $a \le \lambda_1$ (`dirichlet_logistic_elliptic_no_pos_of_le`), witnessed concretely on $K_2$ with $\lambda_1 = 1$, $a = 1/2, b = 1$ (`erratum_thm51_no_pos_equilibrium_k2`) and on the five-vertex graph of Example 5.1 with $a = 0.1 < \lambda_1, b = 1$ (`erratum_thm51_no_pos_equilibrium_example`).
- **Amended formalization**: `dirichlet_logistic_dichotomy` (`ApplicationsIBV.lean`) establishes global existence and uniqueness of the parabolic solution for all $a, b > 0$, unique positive equilibrium existence and convergence $u \to u_s$ when $a > \lambda_1$, and nonexistence of any positive equilibrium together with convergence $u \to 0$ when $a \le \lambda_1$.

### 4. Theorem 5.7 (`sx1f.tex`, L1813–1822): Behavior of $f(u)$ for $u > 1$

- **Source statement**: Theorem 5.7 assumes $u_0 \ge 0, \not\equiv 0$ on $V$ (allowing values above $1$) together with (1.2), (1.3), and the KPP monotonicity condition on $f(u)/u$ over $(0, 1]$, none of which constrain $f(u)$ on $(1, \infty)$. The proof (L1824, L1836) uses $M = \max\{1, \max_V u_0\}$ as a supersolution and requires $f(v)/(1 - v) \ge 0$ for all positive solutions $v$ of $-\Delta_V v = f(v)$.
- **Counterexample (`Errata.lean`)**: On $K_2$ with unit weights and $\mu \equiv 1$, the cubic $f(r) = r(1 - r)(2 - r)$ satisfies (1.2), (1.3), and strict monotonicity of $f(r)/r = (1 - r)(2 - r)$ on $(0, 1]$ (with $f'(1) = -1 < 0$), while $v \equiv 2$ is a second positive equilibrium distinct from $1$ and the global solution $u(x, t) \equiv 2$ for $u_0 \equiv 2$ does not converge to $1$ (`erratum_thm51b_kpp_above_one`).
- **Amended formalization**: `ApplicationsCauchy.lean` proves both `cauchy_kpp_global_convergence` (arbitrary $u_0 \ge 0, \not\equiv 0$ with the additional assumption $f(r) < 0$ for all $r > 1$) and `cauchy_kpp_global_convergence_Icc` (for $u_0$ valued in $[0, 1]$, requiring no assumption on $f$ outside $[0, 1]$).

### 5. Theorem 5.9 (`sx1f.tex`, L1907–1918): Allen–Cahn Extinction Criterion and Behavior for $u > 1$

- **Source statement**: Under the standing assumption $u_0 : V \to \mathbb{R}^+$ of (1.6) (`sx1f.tex`, L143) and a bistable nonlinearity satisfying (1.2) and (1.4), Theorem 5.9 asserts: (i) existence of a unique nonnegative global solution; (ii) extinction $u \to 0$ whenever $e^{1/2}[u_0(x) - \rho]^+ \mu(x) < \alpha - \rho$ (equation (5.16)); and (iii) propagation $u \to 1$ whenever $u_0 > \alpha$, without constraining $f(u)$ on $(1, \infty)$.
- **Source of the discrepancy in (5.16)**: In L1942–1943, the estimate drops the exponential damping $e^{-\mu_j / (2s)}$ inside the spectral sum $\sum_{j=0}^{N-1} e^{-\mu_j / (2s)} \Psi_j(x) \Psi_j(y) \mu(y)$ despite sign changes in $\Psi_j(x) \Psi_j(y)$, and introduces a spurious extra factor $\mu(x)$ even though the completeness identity $\sum_j \Psi_j(x) \Psi_j(y) \mu(y) = \delta_{xy}$ already absorbs $\mu(y)$.
- **Counterexamples (`Errata.lean`)**:
  - **Failure of (5.16)**: On $K_2$ with unit weights and $\mu \equiv 1/100$, the bistable nonlinearity $f(r) = r(1 - r)(r - 1/3)$ satisfies (1.2), (1.4) (with $\alpha = 1/3$, $f'(0) = -1/3 < 0$, $\int_0^1 f = 1/36 > 0$) and $f(r) < 0$ for all $r > 1$. With $\rho = 0$ and $u_0 \equiv 2/3 \in (0, 1)$, (5.16) holds at every vertex ($e^{1/2} \cdot (2/3) \cdot (1/100) < 1/3$), yet the unique global solution satisfies $u(x, t) \ge 2/3$ for all $t \ge 0$ and does not converge to $0$ (`erratum_thm2c_extinction_criterion_fails`).
  - **Failure of propagation without $f(r) < 0$ for $r > 1$**: For $f(r) = r(1 - r)(r - 1/4)(2 - r)$ (satisfying (1.2) and (1.4) with $\alpha = 1/4$, $\int_0^1 f = 13/240 > 0$) and $u_0 \equiv 2 > \alpha$, the constant solution $u \equiv 2$ does not converge to $1$ (`erratum_thm2c_propagation_above_one`).
- **Amended formalization**: `ApplicationsCauchy.lean` establishes the sharp heat-kernel extinction criterion $e^{1/2} \sum_{y \in V} K(x, y, \frac{1}{2 s(\rho)}) [u_0(y) - \rho]^+ < \alpha - \rho$ (`cauchy_allenCahn_extinction_heatKernel`, where `wholeHeatKernel` incorporates $\mu(y)$ so $\sum_y K(x, y, t) = 1$), its pointwise corollary $e^{1/2} [u_0(y) - \rho]^+ < \alpha - \rho$ without the spurious $\mu(x)$ factor (`cauchy_allenCahn_extinction_pointwise`), propagation under $f(r) < 0$ for $r > 1$ (`cauchy_allenCahn_propagation`), and combined dichotomies both on $[0, \infty)$ and on $[0, 1]$ (`cauchy_allenCahn_global_dichotomy`, `cauchy_allenCahn_global_dichotomy_Icc`).

### 6. Minor Notation and Typographical Notes

- **Boundary-domain typos**: Equation (2.3) (L291) and the $a = 1.8$ equilibrium display in Example 5.1 (L2027) print $u = 0$ on $\Omega$ for the Dirichlet boundary condition $u = 0$ on $\partial\Omega$; the concluding sentence of Theorem 4.7 (L1397) prints $\bar{\Omega}$ in place of $V$. The formalization uses $\partial\Omega$ and $V$ in agreement with the proofs.
- **Multi-vertex guards in spectral propositions**: Propositions 2.1 (L278–282) and 2.3 (L306–311) state $0 = \mu_0 < \mu_1$ and $0 = K_1 < K_2$, implicitly requiring $|V| > 1$ and $|\Omega| > 1$; `prop_whole_eigenpairs` and `prop_neumann_eigenpairs` guard the second-eigenvalue positivity with `1 < Fintype.card V` and `1 < Ω.card`.
- **Eigenvalue ordering in Example 5.1 (L2009)**: The preprint lists the three Dirichlet eigenvalues as $\lambda_1 = (5 - \sqrt{13})/6$, $\lambda_2 = (5 + \sqrt{13})/6$, $\lambda_3 = 4/3$, whereas their ascending order is $(5 - \sqrt{13})/6 < 4/3 < (5 + \sqrt{13})/6$ (`ExampleGraph.lean`).

## Source & Attribution

- **Title**: *Monotone methods for semilinear parabolic and elliptic equations on graphs*
- **Author(s)**: Yuanyang Hu, Chengxia Lei
- **Copyright**: Copyright © 2022 Yuanyang Hu, Chengxia Lei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06637 (`arXiv:2208.06637v6`, submitted 2022-08-13, updated 2022-10-15); arXiv math.AP, math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all compiled mathematical definitions, propositions, lemmas, theorems, remarks, and the concrete five-vertex example in `sx1f.tex`, isolated inside `namespace Papers.arxiv_2208_06637` and exported through `Papers/arxiv_2208_06637.lean`.

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms, no external megatheorems, and no open-conjecture hypotheses.
- **Statement discrepancies**: Five mathematical statement discrepancies in Sections 4.2, 5.1, and 5.2 of the preprint (unordered (4.12) and missing continuity for Picard convergence in Theorem 4.5, missing boundedness/continuity hypotheses and (1.9) drift/potential reference in Theorems 5.2, 5.3, and 5.4, unconditional positive equilibrium existence stated prior to $a > \lambda_1$ in Theorem 5.5, unconstrained behavior of $f(u)$ for $u > 1$ in Theorems 5.7 and 5.9, and the extinction criterion (5.16) in Theorem 5.9) are amended in the formalized theorems and backed by compiling counterexamples on finite connected weighted graphs in `Papers/arxiv_2208_06637/Errata.lean`. Full details are documented in `## Formalization Notes`.
- **Numerical plots**: Figure 5.1 (`1a.eps`, `1b.eps`, omitted from the source archive) illustrates numerical simulations of Example 5.1; the exact graph, Dirichlet spectrum, parameter thresholds, and asymptotic extinction/establishment conclusions of Example 5.1 are formally proved in `ExampleGraph.lean` and `ApplicationsIBV.lean`.

## Module Overview

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2.1 | Weighted graphs (`IsWeightedGraph`), induced subgraph domains (`IsSubgraphDomain`), Laplacians $\Delta_V, \Delta_\Omega$, normal derivative, gradient form, Green identities, Kron reduction for Neumann boundary conditions, Sobolev Hilbert spaces $H^1(V)$ and $H_0^1(\bar{\Omega})$, and parabolic regularity classes. |
| `Eigenvalues.lean` | Sec. 2.2 | Whole-graph, Dirichlet, and Neumann eigenpairs (`prop_whole_eigenpairs`, `prop_dirichlet_eigenpairs`, `prop_neumann_eigenpairs`), Parseval identities, completeness, and positivity of the principal Dirichlet eigenfunction (`dirichletEigenvec_zero_pos`). |
| `WeakMaximumPrinciples.lean` | Sec. 3.2–3.3 | Weak maximum and comparison principles for parabolic IBV (Theorem 3.4), parabolic Cauchy (Theorem 3.6), elliptic BVP (Theorem 3.8), and elliptic Cauchy (Theorem 3.9) inequalities. |
| `LinearParabolic.lean` | Sec. 3.1 | Spectral Duhamel existence, regularity, and uniqueness for linear parabolic IBV (Theorem 3.1, Remark 3.2) and linear parabolic Cauchy (Theorem 3.3) problems, plus closed-interval `[0, T]` solvers. |
| `StrongMaximumPrinciples.lean` | Sec. 3.2 | Spectral Dirichlet, Neumann, and whole-graph heat kernels (positivity, stochasticity, exponential linear solutions) and strong maximum principles (Theorems 3.5 and 3.7). |
| `EllipticMonotone.lean` | Sec. 4.2 | Linear elliptic solvability via Lax–Milgram and Kron reduction; monotone iterative method for semilinear elliptic BVP (Theorem 4.5, Remark 4.6) and elliptic Cauchy (Theorem 4.7) equations. |
| `ParabolicMonotoneIBV.lean` | Sec. 4.1.1 | Parabolic IBV upper/lower solutions, ordering (Theorem 4.1), finite-horizon monotone iteration (Theorem 4.2), and global $[0, \infty)$ gluing. |
| `ParabolicMonotoneCauchy.lean` | Sec. 4.1.2 | Parabolic Cauchy upper/lower solutions, ordering (Theorem 4.3), finite-horizon monotone iteration (Theorem 4.4), and global $[0, \infty)$ gluing. |
| `MonotonicityConvergenceIBV.lean` | Sec. 5.1.1 | Time monotonicity/antitonicity (Theorem 5.1) and uniform convergence of bounded monotone global IBV solutions to equilibria (Theorem 5.2). |
| `MonotonicityConvergenceCauchy.lean` | Sec. 5.1.2 | Time monotonicity/antitonicity (Theorem 5.3) and uniform convergence of bounded monotone global Cauchy solutions to equilibria (Theorem 5.4). |
| `ExampleGraph.lean` | Sec. 5.2 (Ex. 5.1) | Five-vertex weighted graph $\bar{\Omega}$, exact ascending Dirichlet eigenvalues $(5 - \sqrt{13})/6 < 4/3 < (5 + \sqrt{13})/6$, and threshold inequalities $0.1 < \lambda_1 < 1.8$. |
| `ApplicationsIBV.lean` | Sec. 5.2.1 & Ex. 5.1 | Dirichlet logistic extinction/establishment dichotomy (Theorem 5.5), Neumann logistic convergence to $a/b$ (Theorem 5.6), and concrete dynamics for Example 5.1. |
| `ApplicationsCauchy.lean` | Sec. 5.2.2 | KPP global convergence (Theorem 5.7), negative-reaction extinction (Lemma 5.8), Allen–Cahn comparison slope, and repaired heat-kernel extinction and propagation dichotomy (Theorem 5.9). |
| `Errata.lean` | Sec. 4.2, 5.1–5.2 | Compiling counterexamples on finite connected weighted graphs for all statement discrepancies documented in `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Source Item (`sx1f.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 2.1 definitions (L193–273) | `IsWeightedGraph`, `vertexBoundary`, `subgraphClosure`, `IsSubgraphDomain`, `normalDeriv`, `laplacianV`, `laplacianOmega`, `gradForm`, `gradNorm`, `gradDot`, `graphIntegral`, `H1GraphSpace`, `H01SubgraphSpace`, `IsParabolicC0`, `IsParabolicC1`, `IsParabolicL1` (`Defs.lean`) |
| Prop. 2.1 (L278–282) | `prop_whole_eigenpairs` (`Eigenvalues.lean`) |
| Prop. 2.2 (L299–304) | `prop_dirichlet_eigenpairs`, `dirichletEigenvec_zero_pos` (`Eigenvalues.lean`) |
| Prop. 2.3 (L306–311) | `prop_neumann_eigenpairs` (`Eigenvalues.lean`) |
| Thm. 3.1 & Rem. 3.2 (L320–480) | `linear_parabolic_ibv_exists_unique`, `linear_parabolic_ibv_exists_unique_Ico`, `linear_parabolic_ibv_exists_unique_Icc` (`LinearParabolic.lean`) |
| Thm. 3.3 (L484–529) | `linear_parabolic_cauchy_exists_unique`, `linear_parabolic_cauchy_exists_unique_Icc` (`LinearParabolic.lean`) |
| Thm. 3.4 (L537–593) | `parabolic_ibv_weak_max_principle`, `parabolic_ibv_weak_max_principle_Ioc`, `parabolic_ibv_weak_max_principle_boundary` (`WeakMaximumPrinciples.lean`) |
| Thm. 3.5 (L596–693) | `parabolic_ibv_strong_max_principle`, `parabolic_ibv_strong_max_principle_dirichlet`, `parabolic_ibv_strong_max_principle_neumann` (`StrongMaximumPrinciples.lean`) |
| Thm. 3.6 (L699–748) | `parabolic_cauchy_weak_max_principle` (`WeakMaximumPrinciples.lean`) |
| Thm. 3.7 (L750–822) | `parabolic_cauchy_strong_max_principle` (`StrongMaximumPrinciples.lean`) |
| Thm. 3.8 (L829–860) | `elliptic_bvp_weak_max_principle_robin`, `elliptic_bvp_weak_max_principle` (`WeakMaximumPrinciples.lean`) |
| Thm. 3.9 (L864–873) | `elliptic_cauchy_weak_max_principle` (`WeakMaximumPrinciples.lean`) |
| Def. 4.1 (L886–896), Thms. 4.1, 4.2 (L898–1029) | `IsParabolicIBVUpperSol`, `IsParabolicIBVLowerSol`, `parabolic_ibv_ordering`, `parabolic_ibv_monotone_method`, `parabolic_ibv_global_exists_unique_of_bounds` (`ParabolicMonotoneIBV.lean`) |
| Def. 4.2 (L1034–1043), Thms. 4.3, 4.4 (L1045–1169) | `IsParabolicCauchyUpperSol`, `IsParabolicCauchyLowerSol`, `parabolic_cauchy_ordering`, `parabolic_cauchy_monotone_method`, `parabolic_cauchy_global_exists_unique_of_bounds` (`ParabolicMonotoneCauchy.lean`) |
| Def. 4.3 (L1187–1195), Thm. 4.5, Rem. 4.6 (L1197–1373) | `IsEllipticBVPUpperSol`, `IsEllipticBVPLowerSol`, `elliptic_bvp_monotone_method`, `elliptic_bvp_monotone_method_lipschitz` (`EllipticMonotone.lean`) |
| Def. 4.4 (L1377–1382), Thm. 4.7 (L1384–1492) | `IsEllipticCauchyUpperSol`, `IsEllipticCauchyLowerSol`, `elliptic_cauchy_monotone_method` (`EllipticMonotone.lean`) |
| Thm. 5.1 (L1509–1522), Thm. 5.2 (L1526–1573) | `parabolic_ibv_monotone_of_subsol`, `parabolic_ibv_antitone_of_supersol`, `parabolic_ibv_monotone_of_subsol_locallyLipschitz`, `parabolic_ibv_antitone_of_supersol_locallyLipschitz`, `parabolic_ibv_tendsto_of_monotone`, `parabolic_ibv_tendsto_of_antitone` (`MonotonicityConvergenceIBV.lean`) |
| Thm. 5.3 (L1585–1597), Thm. 5.4 (L1601–1643) | `parabolic_cauchy_monotone_of_subsol`, `parabolic_cauchy_antitone_of_supersol`, `parabolic_cauchy_monotone_of_subsol_locallyLipschitz`, `parabolic_cauchy_antitone_of_supersol_locallyLipschitz`, `parabolic_cauchy_tendsto_of_monotone`, `parabolic_cauchy_tendsto_of_antitone` (`MonotonicityConvergenceCauchy.lean`) |
| Thm. 5.5 (L1669–1770) | `dirichlet_logistic_global_exists_unique`, `dirichlet_logistic_elliptic_exists_unique_pos`, `dirichlet_logistic_elliptic_no_pos_of_le`, `dirichlet_logistic_tendsto_pos`, `dirichlet_logistic_tendsto_zero`, `dirichlet_logistic_dichotomy` (`ApplicationsIBV.lean`) |
| Thm. 5.6 (L1780–1803) | `neumann_logistic_global_convergence` (`ApplicationsIBV.lean`) |
| Thm. 5.7 (L1813–1881) | `cauchy_kpp_elliptic_unique_pos`, `cauchy_kpp_global_convergence`, `cauchy_kpp_global_convergence_Icc` (`ApplicationsCauchy.lean`) |
| Lem. 5.8 (L1891–1899) | `cauchy_extinction_of_neg_on_Ioc`, `cauchy_extinction_of_neg_on_Ioc_locallyLipschitz` (`ApplicationsCauchy.lean`) |
| Allen–Cahn slope, Thm. 5.9 (L1901–1965) | `allenCahnSlope`, `cauchy_allenCahn_global_exists_unique`, `cauchy_allenCahn_extinction_heatKernel`, `cauchy_allenCahn_extinction_pointwise`, `cauchy_allenCahn_propagation`, `cauchy_allenCahn_global_dichotomy`, `cauchy_allenCahn_global_dichotomy_Icc` (`ApplicationsCauchy.lean`) |
| Ex. 5.1 (L1980–2031) | `dirichletEigenvalue_example_zero`, `dirichletEigenvalue_example_one`, `dirichletEigenvalue_example_two`, `example_a_small_lt_eig1`, `example_eig1_lt_a_large` (`ExampleGraph.lean`); `example_dirichlet_logistic_extinction`, `example_dirichlet_logistic_establishment` (`ApplicationsIBV.lean`) |
