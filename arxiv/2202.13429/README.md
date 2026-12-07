# DeepPropNet — A Recursive Deep Propagator Neural Network for Learning Evolution PDE Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical discrepancies in the compiled LaTeX source `DeepPropNet6.tex` (`arXiv:2202.13429v1`, dated February 27, 2022), each accompanied by a compiling Lean 4 counterexample on genuine mathematical objects satisfying all standing assumptions of the paper and a proof of the amended statement.

### 1. Upper Spatial Integration Limit in Duhamel's Formula (`\eqref{Dalemb}`, lines 127–131)

- **Source location**: `DeepPropNet6.tex`, Section 1 (`sec:evoop`), `\eqref{Dalemb}` (lines 127–131).
- **Note**: For the inhomogeneous constant-speed 1D wave Cauchy problem $\partial_{tt} u - c^2 \partial_{xx} u = f(x, t)$ with $u(x, 0) = u_0(x)$ and $u_t(x, 0) = v_0(x)$ ($c = \mathrm{const}$), the printed Duhamel double integral writes the upper spatial limit as $x + c(t + \tau)$:
  $$u(x, t) = \frac{1}{2}(u_0(x - ct) + u_0(x + ct)) + \frac{1}{2c}\int_{x - ct}^{x + ct} v_0(\xi)\, d\xi + \frac{1}{2c}\int_0^t \int_{x - c(t - \tau)}^{x + c(t + \tau)} f(\xi, \tau)\, d\xi\, d\tau.$$
  The upper spatial limit of the backward light cone at time $\tau \in [0, t]$ should be $x + c(t - \tau)$, not $x + c(t + \tau)$.
- **Counterexample (`WavePropagator.lean`)**: Take $c = 1$, $u_0 = 0$, $v_0 = 0$, and the continuous, compactly supported source
  $$f(\xi, \tau) = \max\bigl(0,\, 1 - 4(\xi - 2)^2\bigr) \cdot \max\bigl(0,\, 1 - 4(\tau - \tfrac{1}{2})^2\bigr)$$
  (`erratumSource₁`), which is supported inside $[3/2, 5/2] \times [0, 1]$ (`hasCompactSupport_erratumSource₁`, `support_erratumSource₁_subset`). At $(x, t) = (0, 1)$, the true causal domain $\{( \xi, \tau ) : 0 \le \tau \le 1,\, |\xi| \le 1 - \tau\} \subseteq [-1, 1] \times [0, 1]$ is disjoint from $[3/2, 5/2] \times [0, 1]$, so `wavePropagator 1 0 0 erratumSource₁ 0 1 = 0` (`wavePropagator_erratumSource₁_eq_zero`), whereas the printed formula gives `0 < printedDalembFormula 1 0 0 erratumSource₁ 0 1` (`printedDalembFormula_erratumSource₁_pos`). Consequently, `printedDalembFormula 1 0 0 erratumSource₁` is not a solution to the Cauchy problem (`not_isWaveCauchySolution_printedDalembFormula_erratumSource₁`).
- **Formalized statement**: Replacing $x + c(t + \tau)$ by $x + c(t - \tau)$ defines `wavePropagator`, which agrees with `TauCeti.PDE.dAlembert` plus `TauCeti.PDE.waveDuhamel` (`wavePropagator_eq_dAlembert_add_waveDuhamel`) and uniquely represents every $C^2$ solution of $\partial_{tt} u - c^2 \partial_{xx} u = f$ for $c > 0$ (`eq_wavePropagator_of_wave_pde`).

### 2. Missing Factor of $1/2$ in the Case 2 Variable-Speed Forcing Term (`\eqref{rhs_1dv}`, lines 522–524)

- **Source location**: `DeepPropNet6.tex`, Section 2 (`sec:cpod`), Case 2, `\eqref{wavespeed}`–`\eqref{rhs_1dv}` (lines 511–524).
- **Note**: With variable wave speed $c(x, t) = \sqrt{\cos(2n\pi(t + x)) + 1}$ and exact solution $u(x, t) = \sum_{m=1}^M c_m \cos(2m\pi(t + x))$, applying $\partial_{tt} - c^2(x, t)\partial_{xx}$ yields
  $$\partial_{tt} u - c^2(x, t)\partial_{xx} u = \sum_{m=1}^M c_m (2m\pi)^2 \cos(2n\pi(t + x)) \cos(2m\pi(t + x)).$$
  By the product-to-sum identity $\cos A \cos B = \frac{1}{2}(\cos(A + B) + \cos(A - B))$, expanding into $\cos$ and $\sin$ modes of $x$ and $t$ introduces an overall factor $\frac{1}{2}$ that is omitted in `\eqref{rhs_1dv}`. Thus `\eqref{rhs_1dv}` equals $2(\partial_{tt} u - c^2 \partial_{xx} u)$ rather than $\partial_{tt} u - c^2 \partial_{xx} u$.
- **Counterexample (`LossAndBenchmarks.lean`)**: For $M = 1$, $n = 1$, and $c_1 = 1$ at $(x, t) = (0, 0)$, the PDE operator evaluates to $4\pi^2$ while `case2PrintedRhs 1 1 (fun _ ↦ 1) 0 0 = 8\pi^2` (`case2PrintedRhs_ne_wave_pde_witness`).
- **Formalized statement**: Defining `case2ExactRhs M n c x t := (2 : ℝ)⁻¹ * case2PrintedRhs M n c x t`, theorem `case2ExactSol_wave_pde` proves $\partial_{tt} u - c^2(x, t) \partial_{xx} u = \mathrm{case2ExactRhs}\, M\, n\, c\, x\, t$ identically for all $M, n \in \mathbb{N}$, $c : \mathrm{Fin}\, M \to \mathbb{R}$, and $x, t \in \mathbb{R}$.

### Minor Notational Cleanups Handled Directly in Formalization

In addition to the two mathematical discrepancies above, the compiled source contains minor display/indexing typos that do not affect the theorem statements and are resolved cleanly in the definitions:
- `\eqref{basis}` (lines 393–395) prints upper index $N$ instead of $M$ (contrary to `\eqref{1dsol}`, line 416 $M \ge N$, and Algorithm 1 line 430, which also omits `\pi` in its final $\sin(2Mx)$ term); `CPODDeepONet` uses $2M + 1$ spatial modes with frequencies $2m\pi$.
- `\eqref{L_2_train}` (line 460) writes $u_{ik}$ in the numerator and $u_i$ in the denominator; `epochRelativeL2Error` uses the consistent per-batch reference `u k i`.
- `\eqref{branch_c}` (line 582) reuses $N$ for both the initial-condition channel count and sensor count; `VanillaDeepONet P K S` distinguishes basis dimension `P`, channel count `K`, and sensor count `S`.
- The unlabelled block relative $L^2$ error formula at lines 654–658 contains an undefined symbol $a_i z^i$ in the denominator and reuses summation index $i$ for both batch and block sums; `blockRelativeL2Error` formalizes the clean block-normalized relative $L^2$ error with distinct batch and block indices.

## Source & Attribution

- **Title**: *DeepPropNet -- A Recursive Deep Propagator Neural Network for Learning Evolution PDE Operators*
- **Author(s)**: Lizuo Liu, Wei Cai
- **Copyright**: Copyright © 2022 Lizuo Liu, Wei Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13429 (`arXiv:2202.13429v1`); arXiv math.NA (2022), `DeepPropNet6.tex` (dated February 27, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical PDE formulations, neural-operator architectures, algorithms, loss functionals, benchmark PDE identities, and recursive stability properties from the compiled LaTeX source `DeepPropNet6.tex` (sections 1–3 and 5, excluding `%`-commented draft blocks), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only — zero `sorry`, zero custom axioms).

Specifically:
- **Section 1 (Evolution PDE & Propagator)**: formalizes the 1D inhomogeneous wave Cauchy problem, the constant-speed d'Alembert–Duhamel propagator (`wavePropagator`), global/local representation and uniqueness via `TauCeti.PDE.dAlembert` and `TauCeti.PDE.waveDuhamel`, recursive time-block semigroup composition across uniform partitions, and a counterexample + repair for the printed upper limit in `\eqref{Dalemb}`.
- **Section 2 (Causality-DeepONet, CPOD-DeepONet & Benchmarks)**: formalizes `CausalityDeepONet` with causal invariance and piecewise continuity, the 1-periodic spatial Fourier POD basis, `CPODDeepONet` and Algorithm 1 (`Einsum('bxn,btn->bxt')`) equivalence, Fourier modal harmonic-oscillator decoupling for the 1D wave PDE, training/test MSE and relative $L^2$ loss functionals, the Case 1 constant-speed exact solution, and the Case 2 variable-speed exact solution with repaired right-hand side (`\eqref{rhs_1dv}`).
- **Section 3 (Recursive DeepPropNet)**: formalizes `VanillaDeepONet`, single-block `DeepPropNet` and Algorithm 3 equivalence, initial/forcing superposition and causality, recursive multi-block rollout (`Algorithm \ref{alg:DP}`), quantitative Lipschitz error accumulation bounds (`rolloutState_dist_le` and PDE grid error bridge `wave_recursive_vs_deepPropNet_grid_error_bound`), and concrete ReLU witnesses.
- **Section 5 (Unsupervised PDE Residual Loss)**: formalizes `pdeResidualLoss` (`\eqref{uloss}`), its nonnegativity, and its vanishing on exact wave solutions.

**Out of scope**: Section 4 and its referenced plot figures (`1dmode10.png`, `1dCxtmode10.png`, `1dCxtmode10_large.png`, `dp_1dCxtmode10.png`, `dp_1dCxtmode10_True.png`, `Loss_predInit.png`, `Loss_TrueInit.png`) report empirical stochastic gradient descent training runs and numerical error statistics; these experimental artifacts are neither bundled in the LaTeX source archive nor formalized deductively.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2202_13429`:

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2202_13429`](Papers/arxiv_2202_13429/) | Full paper | Top-level umbrella re-exporting all paper modules |
| [`WavePropagator`](Papers/arxiv_2202_13429/WavePropagator.lean) | Section 1 (`sec:evoop`) | 1D wave PDE, `wavePropagator`, time-block semigroup recovery, Note #1 |
| [`CausalityDeepONet`](Papers/arxiv_2202_13429/CausalityDeepONet.lean) | Section 2 (`sec:cpod`, part 1) | `CausalityDeepONet`, causal invariance, spatial Fourier basis, `CPODDeepONet`, Alg. 1, modal decoupling |
| [`LossAndBenchmarks`](Papers/arxiv_2202_13429/LossAndBenchmarks.lean) | Sections 2 (part 2), 3, 5 | MSE / relative $L^2$ / residual losses, Case 1 & Case 2 exact PDE solutions, Note #2 |
| [`DeepPropNet`](Papers/arxiv_2202_13429/DeepPropNet.lean) | Section 3 (`sec:dp`) | `VanillaDeepONet`, `DeepPropNet`, Alg. 2 & 3, recursive rollout stability bounds, ReLU witnesses |
