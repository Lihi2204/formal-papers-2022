# Existence Results and Numerical Solution of Fourth-Order Nonlinear Functional Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dang Quang A, Nguyen Thanh Huong, and Dang Quang Long**, *"Existence results and numerical solution of fully fourth order nonlinear functional differential equations"*, `arXiv:2208.05685v1` (`Paper1_11-8_.tex`).

## Source & Attribution

- **Title**: *Existence results and numerical solution of fully fourth order nonlinear functional differential equations*
- **Author(s)**: Dang Quang A, Nguyen Thanh Huong, Dang Quang Long
- **Copyright**: Copyright © 2022 Dang Quang A, Nguyen Thanh Huong, Dang Quang Long (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05685 (`arXiv:2208.05685v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, proposition, theorem, analytical benchmark claim, and proof in `arXiv:2208.05685v1` is formalized under standard Lean axioms with zero external axioms or unproved hypotheses (see `## Formalization Notes` for sharpened hypotheses and benchmark parameter notes):

1. **Clamped-Beam Green's Function & Quadrature Foundation (`PaperLib/Analysis/ODE/ClampedBeamBVP/`)**:
   - Explicit clamped-beam kernels $G_0, G_1, G_2, G_3$ and jump-averaged kernel $G_3^*$ on $[0, 1]^2$, symmetry, reflection identities, joint continuity, interior positivity, and sharp $L^1$ bounds $M_0 = \frac{1}{384}$, $M_1 = \frac{1}{72\sqrt{3}}$, $M_2 = \frac{1}{12}$, and $M_3 = \frac{1}{2}$ with attainment points (`PaperLib.Analysis.ODE.ClampedBeamBVP.Basic`).
   - Cubic Hermite boundary interpolant $g$, integral operators $\mathcal{G}_0, \dots, \mathcal{G}_3$, $C^n \to C^{n+4-m}$ regularity lifting, four-fold integration by parts, and classical BVP equivalence (`PaperLib.Analysis.ODE.ClampedBeamBVP.Operators`).
   - Arbitrary-split piecewise-$C^2$ and Lipschitz composite-trapezoidal quadrature bounds giving uniform $O(N^{-2})$ accuracy for $\mathcal{G}_0, \mathcal{G}_1, \mathcal{G}_2$, interior-node $O(N^{-2})$ and global $O(N^{-1})$ bounds for $G_3^*$, uniform $O(N^{-1})$ discrete $L^1$ kernel convergence, and exact $\frac{1}{4N}$ boundary and off-grid quadrature error formulas (`PaperLib.Analysis.ODE.ClampedBeamBVP.Quadrature`).

2. **Operator Reduction, Existence & Uniqueness (`Papers/arxiv_2208_05685/Existence.lean`)**:
   - Equivalence between classical $C^4([0, 1])$ solutions of the fourth-order functional BVP with deviating arguments $\varphi_0, \dots, \varphi_3$ (`isSolution_iff`, `isSolution_iff_iteratedDeriv_of_continuousOn`) and fixed points of $A\psi(t) = f(t, U(t))$ (`BVPProblem.prop1_iff`).
   - Banach contraction existence and uniqueness on the closed ball $B[0, M] \subseteq C([0, 1], \mathbb{R})$ (`BVPProblem.thm1_existsUnique_fixedPt`, `BVPProblem.thm1`) together with a counterexample demonstrating why the a priori bound (Eq. (18)) is essential for uniqueness when $f$ is constrained only on $\mathcal{D}_M$ (`thm1_nonunique_without_aPrioriBound`).

3. **Continuous Iterative Scheme & Regularity Lift (`Papers/arxiv_2208_05685/ContinuousIteration.lean`, `Papers/arxiv_2208_05685/BenchmarkConvergence.lean`)**:
   - Pointwise, uniform `supNormIcc`, and asymptotic `Tendsto` contraction convergence estimates $\|u_k^{(m)} - u^{(m)}\|_{C[0,1]} \le M_m \frac{q^k}{1 - q} \|\psi_1 - \psi_0\|_{C[0,1]} \to 0$ for $0 \le m \le 3$ (`thm2`, `thm2_supNorm`, `thm2_canonical`, `thm2_canonical_supNorm`, `thm2_tendsto`).
   - Inductive $C^2 \to C^6$ regularity across iterations (`prop2`, `prop2_canonical`) and uniform-in-$k$ $C^2([0, 1])$ derivative bounds on $\psi_k$ (`exists_uniform_c2_bound_iterPsi`).

4. **Discrete Trapezoidal Scheme, Counterexamples & Repaired Convergence (`Papers/arxiv_2208_05685/DiscreteScheme.lean`, `Papers/arxiv_2208_05685/DiscreteConvergence.lean`, `Papers/arxiv_2208_05685/BenchmarkConvergence.lean`)**:
   - Uniform-grid composite-trapezoidal discrete iteration (`discPsi`, `discU`–`discZbar`), quadrature bounds (`prop3_op012`, `prop3_eqTp1_eqTp3`, `prop3_op3_interior`, `prop3_op3_global`), and formal counterexamples for boundary/off-grid $G_3^*$ quadrature and unguarded $O(h^2)$ discrete convergence (`prop3_op3_boundary_counterexample`, `prop3_op3_delay_counterexample`, `prop4_uncoupled_counterexample`, `prop4_coupled_counterexample`, `prop4_boundary_margin_counterexample`).
   - Discrete $\mathcal{D}_M$ invariance under strict margin $0 \le M_b < M$ for $N \ge N_0$ (`exists_threshold_discState_mem_domainD`), uniform-in-$k$ global $O(N^{-1})$ discrete convergence and total error estimates (`prop4_converges_of_strictBound`, `thm3_converges_of_strictBound`), and full second-order $O(N^{-2})$ recovery when $L_7 = 0$ across all grid nodes for $U_k, Y_k, V_k$ and across interior grid nodes for $\Psi_k, Z_k$ (`prop4_secondOrder_of_noDelayedThirdDeriv`, `thm3_secondOrder_of_noDelayedThirdDeriv`).

5. **Section 4 Benchmark Problems (`Papers/arxiv_2208_05685/Examples.lean`, `Papers/arxiv_2208_05685/DiscreteConvergence.lean`, `Papers/arxiv_2208_05685/BenchmarkConvergence.lean`)**:
   - Analytical verification of Examples 1–6: Hermite polynomials and derivative sup-norms, verified Lipschitz and contraction constants on $\mathcal{D}_M$, exact classical solutions for Examples 1, 2 (proportional-delay repair), 3, and 5, concrete continuous and discrete convergence theorems for Examples 1, 2 (repaired), 3, and 4 (`example1_continuous_convergence`, `example1_discrete_secondOrder_convergence`, `example2Repaired_discrete_secondOrder_convergence`, `example3_discrete_convergence`, `example4Eq45_discrete_convergence`, `example4Display_discrete_convergence`), strict positivity $u \ge \frac{123}{128}$ on $B[0, 15]$ for Example 2, and proofs that no finite $M > 0$ bounds $f$ on $\mathcal{D}_M$ in Examples 5 and 6. Floating-point iteration tables (Tables 1–5) and the illustrative plot (`exam4.eps`, Figure 1) record empirical numerical runs rather than theorem statements.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_05685.lean` | Top-level umbrella exporting `namespace Papers.arxiv_2208_05685` |
| `Papers/arxiv_2208_05685/Existence.lean` | Sections 1–2: `BVPProblem`, `opA`, Proposition 2.1, Theorem 2.2, uniqueness-scope witness |
| `Papers/arxiv_2208_05685/ContinuousIteration.lean` | Section 3 (continuous): iterates, Theorem 3.1 (`thm2`), Proposition 3.2 (`prop2`), uniform $C^2$ bounds |
| `Papers/arxiv_2208_05685/DiscreteScheme.lean` | Section 3 (discrete): grid scheme, Proposition 3.3 (`prop3_*`), quadrature & iteration counterexamples |
| `Papers/arxiv_2208_05685/DiscreteConvergence.lean` | Section 3–4 (convergence): sharpened Proposition 3.4 & Theorem 3.5 ($O(h)$ global, $O(h^2)$ for $L_7 = 0$) and benchmark specializations |
| `Papers/arxiv_2208_05685/Examples.lean` | Section 4: Examples 1–6, exact solutions, parameter verifications, and discrepancy witnesses |
| `Papers/arxiv_2208_05685/BenchmarkConvergence.lean` | Uniform `supNormIcc` / canonical `thm2` variants, nodal `prop3_eqTp1_eqTp3`, and convergence theorems for Examples 1, 2 (repaired), and 4 |

## Formalization Notes

The following mathematical clarifications and sharpened hypotheses were established when formalizing `Paper1_11-8_.tex` (`arXiv:2208.05685v1`):

1. **Scope of uniqueness in Theorem 2.2 (`Paper1_11-8_.tex:145-172`)**:
   Theorem 2.2 assumes boundedness $|f| \le M$ and Lipschitz continuity of $f$ only on the compact box $\mathcal{D}_M$ (Eq. (14)). Because $f$ is unconstrained outside $\mathcal{D}_M$, uniqueness holds within the class of $C^4([0, 1])$ solutions satisfying Eq. (18) ($|u^{(i)}(t)| \le \|g^{(i)}\| + M_i M$ for $0 \le i \le 3$), rather than unconditionally among all $C^4([0, 1])$ solutions on $\mathbb{R} \times \mathbb{R}^8$. `Papers.arxiv_2208_05685.thm1_nonunique_without_aPrioriBound` (`Existence.lean`) constructs a globally continuous nonlinearity with homogeneous boundary data, $M = 1$, and $L = 0$ on $\mathcal{D}_1$ admitting both $u_1(t) = 0$ (satisfying Eq. (18)) and $u_2(t) = 100 t^2 (1 - t)^2$ (leaving $\mathcal{D}_1$), while `Papers.arxiv_2208_05685.BVPProblem.thm1` proves existence and uniqueness within `SatisfiesAPrioriBound M`.

2. **Boundary and off-grid quadrature order for $G_3^*$ in Proposition 3.3 (`Paper1_11-8_.tex:291-300`)**:
   Since $G_3(t, s)$ has a unit jump across $s = t$, midpoint averaging $G_3^*(t, t) = \frac{1}{2}(G_3(t, t^-) + G_3(t, t^+))$ cancels the first-order jump contribution at interior grid nodes $t_i$ ($1 \le i \le N - 1$), where $s = t_i$ has full trapezoidal weight $h = 1/N$ (`prop3_op3_interior`). At the boundary node $t_0 = 0$ (`prop3_op3_boundary_counterexample`, $\psi \equiv 1$) and at off-grid delayed arguments such as $\varphi_3 \equiv 1/4$ along $N = 4m + 1$ (`prop3_op3_delay_counterexample`, $\psi \equiv 1$), the quadrature error equals $\frac{1}{4N}$, precluding uniform $O(h^2)$ in Eq. (28) (at $i = 0, N$) and Eq. (30) while yielding uniform global $O(N^{-1})$ (`prop3_op3_global`) and uniform $O(N^{-2})$ for $m = 0, 1, 2$ across all grid and delayed points (`prop3_op012`, `prop3_eqTp1_eqTp3`).

3. **Discrete ball invariance and convergence order in Proposition 3.4 and Theorem 3.5 (`Paper1_11-8_.tex:303-325`)**:
   Without carrying forward the $C^2$ regularity hypotheses of Proposition 3.2 and a strict bound $|f| \le M_b < M$ on $\mathcal{D}_M$, coarse-grid discrete iterates can leave $\mathcal{D}_M$ even for $C^2$ data (`prop4_boundary_margin_counterexample`, $N = 3$, $\Psi_1(0) = 2 > 1$). Moreover, even for $C^\infty$ data, the $1/(4N)$ boundary error in $G_3^*$ enters $Z_k(0)$ (`prop4_uncoupled_counterexample`) and propagates through $u'''(\varphi_3(t))$ into all components $\Psi_1, U_2, Y_2, V_2, Z_2$ when $L_7 > 0$ (`prop4_coupled_counterexample`). Under $C^2$ regularity and strict margin $0 \le M_b < M$, `exists_threshold_discState_mem_domainD`, `prop4_converges_of_strictBound`, and `thm3_converges_of_strictBound` establish discrete $\mathcal{D}_M$ invariance for $N \ge N_0$ and uniform-in-$k$ global $O(N^{-1})$ convergence; when additionally $L_7 = 0$, `prop4_secondOrder_of_noDelayedThirdDeriv` and `thm3_secondOrder_of_noDelayedThirdDeriv` recover $O(N^{-2})$ globally for $U_k, Y_k, V_k$ and at interior grid nodes for $\Psi_k, Z_k$.

4. **Section 4 benchmark parameter and formula notes (`Paper1_11-8_.tex:373-470`)**:
   - **Example 2 (`Paper1_11-8_.tex:373-389`)**: Eq. (34) prints constant delay $u(1/2)$ while stating exact solution $u(t) = e^t$, whereas at $t = 0$ we have $e^0 = 1 \neq e^{1/2}$ (`example2_not_exact_isSolution`). Both the literal constant-delay problem (`example2Prob`, `example2_existsUnique`) and the proportional-delay problem $u^{(4)}(t) = e^{-t}[u(t)]^{3/2}u(t/2)$ (`example2RepairedProb`, `example2Repaired_exact_isSolution`, `example2Repaired_existsUnique`, `example2Repaired_discrete_secondOrder_convergence`) are formalized, alongside strict positivity $u(t) \ge \frac{123}{128}$ on $B[0, 15]$ (`example2_inducedState_pos_on_ball`).
   - **Example 3 (`Paper1_11-8_.tex:412-427`)**: On $\mathcal{D}_{20}$, $\|g''\| + 20 M_2 = \frac{29}{3} - 2e$, so $\frac{1}{9}(\frac{29}{3} - 2e) \approx 0.470011 > 0.47 = L_2$ and $\frac{2}{9}(\frac{29}{3} - 2e) \approx 0.940023 > 0.94 = L_4$ (`example3_printed_L_counterexample`), and the printed Lipschitz vector yields $q > 0.71 > 0.6446$ (`example3_printed_q_counterexample`) while still $< 1$. Replacing $(L_2, L_4)$ with $(0.471, 0.941)$ satisfies all hypotheses of Theorem 2.2 with $q < 1$ (`example3_thm1_hypotheses`, `example3_existsUnique`, `example3_discrete_convergence`).
   - **Example 4 (`Paper1_11-8_.tex:451-470`)**: Eq. (36) prints $\frac{1}{2}u'(t)u'(\varphi_1(t))$, whereas the displayed formula for $f$ on line 464 prints coefficient $1$ (matching $L_2 = L_3 = 3.7$ and $M = 23$). Both formulations satisfy Theorem 2.2 and converge globally at rate $O(N^{-1})$ (`example4Eq45_existsUnique`, `example4Display_existsUnique`, `example4Eq45_discrete_convergence`, `example4Display_discrete_convergence`).

5. **Minor typographical details (`Paper1_11-8_.tex:124,219,225`)**:
   Line 124 describes $g(t)$ as a polynomial of "second degree" rather than cubic Hermite degree $3$ (used explicitly in Section 4, e.g., line 347); line 219 writes $h = a/N$ for the uniform step $h = 1/N$ on $[0, 1]$; and line 225 (Eq. (23)) prints six zero arguments instead of eight in $f(t_i, 0, \dots, 0)$. The formalization uses the cubic Hermite polynomial (`hermitePoly`), $h = 1/N$ (`gridNode`), and the full $\mathbb{R}^8$ zero state (`discPsi_canonical_zero_eq`).
