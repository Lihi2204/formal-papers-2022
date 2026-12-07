# Local Solvability for a 1D Quasilinear Wave Equation with Far-Field Degeneracy (`arXiv:2203.08100`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case* (`arXiv:2203.08100v1`, `main.tex`).

## Formalization Notes

The following three formalization notes document typographical discrepancies between formulas printed in `main.tex` (`arXiv:2203.08100v1`) and the mathematically intended statements and identities used in the formalization.

### 1. Typographical Duplication of $\partial_t$ in Theorem 1.1 (Equation (1.16), `main.tex` line 217)

- **Source location**: `main.tex`, Section 1.2, Theorem 1.1, equation (1.16) (line 217).
- **Note**: In the statement of Theorem 1.1, printed equation (1.16) reads
  $$|\partial_t ((u_t \pm u^a u_x)(t,x))| + |\partial_t ((u_t \pm u^a u_x)(t,x))| \leq C_4 \langle x \rangle^{-\gamma},$$
  duplicating the time derivative $\partial_t$ in both summands. As confirmed by the function-space bounds (3.5)–(3.6) in Section 3 (which require $|f_x(t,x)| \leq A_4 \langle x \rangle^{-\gamma}$ and $|f_t(t,x)| \leq A_5 \langle x \rangle^{-\gamma}$ for $f \in Y_{\beta, j}$), the second summand is intended to be the spatial derivative $\partial_x$:
  $$|\partial_t ((u_t \pm u^a u_x)(t,x))| + |\partial_x ((u_t \pm u^a u_x)(t,x))| \leq C_4 \langle x \rangle^{-\gamma}.$$
- **Formalization (`Papers/arxiv_2203_08100/MainTheorem.lean`)**:
  - `Papers.arxiv_2203_08100.main_theorem` and `Papers.arxiv_2203_08100.last_pr` formalize the intended bound $|\partial_t ((u_t \pm u^a u_x)(t,x))| + |\partial_x ((u_t \pm u^a u_x)(t,x))| \leq C_4 \langle x \rangle^{-\gamma}$, matching equations (3.5)–(3.6).

### 2. Time Argument in the Linear Variational Equation (Equation (2.12), `main.tex` line 376)

- **Source location**: `main.tex`, Section 2, Lemma 2.2, equation (2.12) (line 376).
- **Note**: For characteristic curves $x_{\pm}(s; t, x)$ solving $\partial_s x_{\pm}(s; t, x) = \pm u(s, x_{\pm}(s; t, x))^a$ with $x_{\pm}(t; t, x) = x$, the printed variational ODE writes
  $$\frac{d}{ds}\partial_x x_{\pm}(s; t, x) = \pm a\, u(t, x_{\pm}(s; t, x))^{a-1} u_x(t, x_{\pm}(s; t, x))\,\partial_x x_{\pm}(s; t, x),$$
  evaluating $u^{a-1} u_x$ at the initial parameter $t$ rather than the integration time $s$. Differentiating $\partial_s x_{\pm}(s; t, x) = \pm u(s, x_{\pm}(s; t, x))^a$ with respect to $x$ at fixed $(s, t)$ yields
  $$\frac{d}{ds}\partial_x x_{\pm}(s; t, x) = \pm a\, u(s, x_{\pm}(s; t, x))^{a-1} u_x(s, x_{\pm}(s; t, x))\,\partial_x x_{\pm}(s; t, x).$$
- **Formal counterexample and repair (`Papers/arxiv_2203_08100/Characteristics.lean`)**:
  - `Papers.arxiv_2203_08100.counterexample_printed_lve_eq` constructs $u(s, x) = 3 + \frac{s}{T + 1}\arctan x$ on $[0, T] \times \mathbb{R}$ (for any $T > 0$ and $a = 1$), verifies all regularity and weighted decay bounds of Lemma 2.2, and proves that the printed right-hand side vanishes at $(s, t, x) = (T, 0, 0)$ whereas $\frac{d}{ds}\partial_x x_+(s; 0, 0)\big|_{s=T} \neq 0$.
  - `Papers.arxiv_2203_08100.x_d_lm` proves the repaired variational ODE with $(s, x_{\pm}(s; t, x))$.

### 3. Propagation Speed and Quadratic Source Signs in the Generalized Transport System (Equation (4.7), `main.tex` lines 897–904)

- **Source location**: `main.tex`, Section 4.2, equation (4.7) (lines 897–904).
- **Note**: For the generalized equation $\partial_t^2 u = \partial_x(c(u)^2 \partial_x u) + F(u)\partial_x u$ with generalized Riemann invariants $R = u_t + c(u) u_x$ and $S = u_t - c(u) u_x$, the printed system (4.7) writes
  $$\partial_t R - u^a \partial_x R = \frac{c'}{2c}(RS - S^2) + F(u)\frac{R - S}{2c}, \qquad \partial_t S + u^a \partial_x S = \frac{c'}{2c}(RS - R^2) + F(u)\frac{R - S}{2c}.$$
  Expanding $(\partial_t \mp c(u)\partial_x)(u_t \pm c(u) u_x)$ using $u_x = \frac{R - S}{2 c(u)}$ and $u_t = \frac{R + S}{2}$ gives propagation speed $c(u)$ on the left-hand side and quadratic factors $(R^2 - RS)$ and $(S^2 - RS)$ on the right-hand side:
  $$\partial_t R - c(u)\partial_x R = \frac{c'(u)}{2c(u)}(R^2 - RS) + F(u)\frac{R - S}{2c(u)}, \qquad \partial_t S + c(u)\partial_x S = \frac{c'(u)}{2c(u)}(S^2 - RS) + F(u)\frac{R - S}{2c(u)}.$$
- **Formal counterexample and repair (`Papers/arxiv_2203_08100/Defs.lean` & `Papers/arxiv_2203_08100/Section4.lean`)**:
  - `Papers.arxiv_2203_08100.counterexample_fs_c_assumptions` and `Papers.arxiv_2203_08100.counterexample_printed_fs_c` take $T = 1$, $a = 1$, $\alpha = \beta = 0$, $c(\theta) = \theta$, $F(\theta) = -2\theta(1 - (\theta - 2)^2 - \theta(\theta - 2))$, and $u(t, x) = 2 + \tanh x$ on $[0, 1] \times \mathbb{R}$, verify every assumption of Section 4.2 (equations (4.2)–(4.6) and the PDE), and prove that at $(t, x) = (1, 0)$ both equations of printed (4.7) yield $-2 = -6$.
  - `Papers.arxiv_2203_08100.repaired_fs_c_identity` and `Papers.arxiv_2203_08100.counterexample_repaired_fs_c` prove the amended identities on $[0, T] \times \mathbb{R}$.

## Source & Attribution

- **Title**: *Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case*
- **Author(s)**: Yuusuke Sugiyama
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.08100 (`arXiv:2203.08100v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable compiled result in `main.tex` (Lemma 2.1, Lemma 2.2, Proposition 3.1, Proposition 3.2, Proposition 3.3, Proposition 3.4, Theorem 1.1, the power-decay initial-data Remark 1.2, the power nonlinearity $F(\theta) = \theta^b$ with $b \geq a$, and the repaired generalized Riemann-invariant transport identities in Section 4.2) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 4.1 (formal heuristic derivation of the 1D elasticity system from $-\infty$ to $x$), Section 4.3 (expository summary of finite-time blow-up and degeneracy criteria from the author's earlier papers), and Section 4.4 (open remark on the multi-dimensional problem) contain no theorem statements in the source and are outside the formalization scope.
- Three minor typographical slips in `main.tex` (equations (1.16), (2.12), and (4.7)) are documented in `## Formalization Notes`, with explicit counterexamples and proved amended identities for (2.12) and (4.7).

## Module Structure

| Module | Source Correspondence (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_08100/Defs.lean` | §1.1–1.2, §3, §4.2 ((1.1), (2.1), (2.2), (3.39), (4.7)) | `japaneseBracket`, `gammaExp`, `timeDeriv`, `spaceDeriv`, `IsWaveCauchySol`, `riemannR`, `riemannS`, `IsRiemannTransportSol`, `isRiemannTransportSol_of_isWaveCauchySol`, `isWaveCauchySol_of_isRiemannTransportSol`, `repaired_fs_c_identity` |
| `Papers/arxiv_2203_08100/Characteristics.lean` | §2 ((2.3)–(2.13), Lemma 2.1, Lemma 2.2) | `charField`, `charCurve`, `charPlus`, `charMinus`, `lip_x_lm`, `contDiff_charCurve_space`, `deriv_charCurve_space_eq_exp`, `x_d_lm`, `counterexample_printed_lve_eq` |
| `Papers/arxiv_2203_08100/Section4.lean` | §4.2 ((4.2)–(4.7)) | `counterexampleC`, `counterexampleF`, `counterexampleU`, `counterexample_fs_c_assumptions`, `counterexample_printed_fs_c`, `counterexample_repaired_fs_c` |
| `Papers/arxiv_2203_08100/LinearMap.lean` | §3 ((3.1)–(3.6), (3.7), (3.8), (3.13)) | `InSetX`, `InSetY`, `rhsN1L`, `rhsN2L`, `phiR`, `phiS`, `phiU`, `phi_solves_linear_transport`, `integral_riemann_diff_div_rpow` |
| `Papers/arxiv_2203_08100/PointwiseBounds.lean` | §3 (Proposition 3.1, (3.14)–(3.29)) | `chosenA2`, `chosenA5`, `phi_sup_bounds`, `phi_grad_bounds` |
| `Papers/arxiv_2203_08100/SelfMapEstimates.lean` | §3 (Proposition 3.1) | `phi_time_deriv_bounds`, `phi_uniform_lipschitz` |
| `Papers/arxiv_2203_08100/SelfMap.lean` | §3 (Proposition 3.1) | `phi_def` |
| `Papers/arxiv_2203_08100/Contraction.lean` | §3 (Proposition 3.2, (3.30)–(3.32)) | `slabSupNorm`, `pr_con_pointwise`, `pr_con` |
| `Papers/arxiv_2203_08100/PicardIteration.lean` | §3 (Proposition 3.3) | `picardIter`, `picardIter_in_set`, `picardIter_cauchy` |
| `Papers/arxiv_2203_08100/PicardLimit.lean` | §3 (Proposition 3.3) | `picardLimitU`, `picardLimitR`, `picardLimitS`, `picardIter_cauchy_and_limit` |
| `Papers/arxiv_2203_08100/FixedPoint.lean` | §3 (Proposition 3.3, (3.33)–(3.37)) | `picard_limit_integral_eqs`, `linSource1`, `linSource2`, `psiV`, `psiW`, `spaceDeriv_rhsNL_eq_linSource` |
| `Papers/arxiv_2203_08100/RiemannToWave.lean` | §3 ((3.36)–(3.37)) | `continuousOn_psiVW`, `exists_linear_grad_fixed_point` |
| `Papers/arxiv_2203_08100/WaveEquivalence.lean` | §3 (Proposition 3.3, Proposition 3.4, (3.40)–(3.43)) | `riemann_transport_from_fixed_point`, `wave_sol_of_transport_and_init_compat` |
| `Papers/arxiv_2203_08100/PicardGradConvergence.lean` | §3 (Proposition 3.3) | `spaceDeriv_picardIter_tendstoUniformlyOn`, `deriv_charCurve_picard_tendstoUniformlyOn` |
| `Papers/arxiv_2203_08100/NonlinearFixedPoint.lean` | §3 (Proposition 3.3) | `picard_grad_tendsto_slab`, `pr_non`, `pr_non_unique` |
| `Papers/arxiv_2203_08100/MainTheorem.lean` | §1.1, §3 (Proposition 3.4, Theorem 1.1, Remark 1.2) | `last_pr`, `wave_sol_is_fixed_point`, `main_theorem`, `remark_ab1_implies_ab2`, `remark_ab2_implies_ab1`, `remark_power_initial_data`, `power_nonlinearity_assumptions`, `main_theorem_inhabited` |
| `Papers/arxiv_2203_08100.lean` | Umbrella export | Imports all 16 modules above |
