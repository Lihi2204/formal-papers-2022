# Maximum Principle for Time-Fractional Parabolic Equations with a Reaction Coefficient of Arbitrary Sign (`arXiv:2202.10220v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every definition, lemma, remark, theorem, and
section extension in Natalia Kopteva, *Maximum principle for time-fractional parabolic equations
with a reaction coefficient of arbitrary sign*, `arXiv:2202.10220v2` (2022), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Natalia Kopteva, *Maximum principle for time-fractional parabolic equations with a reaction coefficient of arbitrary sign*, `arXiv:2202.10220v2` (2022).

During the Lean 4 formalization of `arXiv:2202.10220v2`, the following statement adjustments, counterexample witnesses, and formalization scope choices were identified and documented under standard Lean axioms:

1. **Sign of the reaction term in Theorem 3.1 (`main.tex:547-563`, line 559)**:
   - **Compiled statement (`main.tex:548, 559`)**: Theorem 3.1 assumes $\inf_{\Omega \times (0, T)} c \ge -\lambda$ for some constant $\lambda \ge 0$ and states in line 559 that $(D_t^\alpha + \mathcal{L} - c) u \le 0$, understood in a weak sense, implies $\sup_\Omega u(\cdot, t) \le 0$ for all $t \in [0, T]$.
   - **Context and proof (`main.tex:304, 473, 537-540, 643-654`)**: Equation (1.1) (line 304), Theorem 2.3 (line 473), the weak-sense definition immediately preceding Theorem 3.1 (lines 537 and 540), and the proof of Theorem 3.1 itself (lines 643–654) all use $(D_t^\alpha + \mathcal{L} + c) u \le 0$ with $c \ge -\lambda$, deriving $\langle c(\cdot, t_0) u(\cdot, t_0), \chi \rangle \ge -\lambda \langle u(\cdot, t_0), \chi \rangle$ on the support of $\chi$ where $u(\cdot, t_0) \ge 0$ to obtain Equation (3.4) (line 660): $D_t^\alpha v(t_0) - \lambda v(t_0) \le e^{\mu t_0} \varepsilon C_{\mathcal{L}}$.
   - **Formalization and counterexample witness (`Papers/arxiv_2202_10220/WeakSolutions.lean`)**:
     - `weak_maximum_principle` proves Theorem 3.1 for $(D_t^\alpha + \mathcal{L} + c) u \le 0$ under the lower bound $c \ge -\lambda$.
     - `weak_maximum_principle_sub_reaction` proves the literal $(D_t^\alpha + \mathcal{L} - c) u \le 0$ statement under the additional upper-bound hypothesis $c \le \lambda'$ a.e. ($\lambda' \ge 0$), by applying `weak_maximum_principle` to $-c \ge -\lambda'$. (Note that `main.tex:525` only imposes $L_\infty(\Omega \times (0, T))$ regularity on the coefficients $a_{ij}, b_i$ of $\mathcal{L}$, not on $c$.)
     - `exists_counterexample_weak_sub_reaction_unbounded` exhibits a concrete positive function $v(t) = t$ on $[0, 1]$ with $v(0) = 0$ and reaction coefficient $c(t) \ge 0 \ge -\lambda$ ($\lambda = 0$) satisfying $D_t^\alpha v(t) - c(t) v(t) \le 0$ for all $t \in (0, 1]$ while $v(1) = 1 > 0$, showing that $+c$ (or an upper bound on $c$) is required when only $\inf c \ge -\lambda$ is assumed.

2. **Case split condition $\alpha_1 < 0$ vs. $\alpha_1 < 1$ in Section 4.2 (`main.tex:752-762`, line 760)**:
   - **Compiled statement (`main.tex:752, 760`)**: Section 4.2 specifies fractional orders $0 < \alpha_\ell < \dots < \alpha_2 < \alpha_1 \le 1$ (line 752), and then states in line 760: *"Hence, if $\alpha_1 < 0$, one immediately gets versions of Theorems 2.3 and 3.1, while if $\alpha_1 = 1$, one only gets Theorem 2.3 under the additional assumption that $u(x, \cdot) \in C^1(0, T]$ for any $x \in \Omega$."*
   - **Discrepancy and repair**: Under the standing condition $0 < \alpha_\ell < \dots < \alpha_1 \le 1$, the inequality $\alpha_1 < 0$ is unsatisfiable (`multiterm_alpha_lt_zero_vacuous` in `Papers/arxiv_2202_10220/Extensions.lean`); the intended complementary case to $\alpha_1 = 1$ within $0 < \alpha_1 \le 1$ is $\alpha_1 < 1$.
   - **Formalization (`Papers/arxiv_2202_10220/Extensions.lean`, `Papers/arxiv_2202_10220/BoundaryAndVariableOrder.lean`)**: `multiterm_strong_maximum_principle` and `multiterm_weak_maximum_principle` prove the constant-order multiterm extensions of Theorems 2.3 and 3.1 under $0 < \alpha_i < 1$, and `multiterm_strong_maximum_principle_with_first_order` proves the $\alpha_1 = 1$ extension of Theorem 2.3; the corresponding variable-order Section 4.3 extensions (`variableOrder_multiterm_strong_maximum_principle`, `variableOrder_multiterm_weak_maximum_principle`, and `variableOrder_multiterm_strong_maximum_principle_with_first_order`) additionally assume the uniform positive lower bound $0 < \alpha_{\min} \le \alpha_i(t)$ documented in Note 3.

3. **Uniform positive lower bound $0 < \alpha_{\min} \le \alpha_i(t)$ in Section 4.3 (`main.tex:752, 776-777, 791-793`)**:
   - **Compiled statement (`main.tex:776-777, 791-793`)**: Section 4.3 assumes pointwise $\alpha(t) \in (0, 1)$ and states *"all conclusions of §4.2 apply to a variable-order version of (4.1) with $\alpha_i = \alpha_i(t)$, $i = 1, \dots, \ell$,"* without imposing a uniform positive lower bound $\alpha_i(t) \ge \alpha_{\min} > 0$.
   - **Why $\alpha_{\min} > 0$ is required**: When $\lambda > C_q$ (for reaction lower bound $c \ge -\lambda$ and $\sum_{i=1}^\ell q_i(t) \ge C_q > 0$), the global exponential rescaling $e^{-\mu t}$ in Lemma 2.1 needs a single finite $\mu \ge 0$ satisfying $\sum_{i=1}^\ell q_i(t) \mu^{\alpha_i(t)} \ge \lambda$ uniformly on $(0, T]$, forcing $\mu \ge (C_q^{-1}\lambda)^{1/\alpha_i(t)}$ which diverges if $\inf_{t \in (0, T]} \alpha_i(t) = 0$. Therefore `variableOrder_multiterm_strong_maximum_principle` (`Extensions.lean`), `variableOrder_multiterm_strong_maximum_principle_with_first_order` (`BoundaryAndVariableOrder.lean`), and `variableOrder_multiterm_weak_maximum_principle` (`BoundaryAndVariableOrder.lean`) include `(hα_min : 0 < α_min)` and `(hα_low : ∀ t ∈ Ioc 0 T, ∀ i, α_min ≤ α i t)`. (By contrast, `variableOrderDriftCaputo_strong_maximum_principle` for $\partial_t u + q(t) D_t^{\alpha(t)} u$ genuinely requires no $\alpha_{\min} > 0$ because its $\partial_t u$ term yields $\mu = \lambda + 1$ uniformly.)
   - **Counterexample witness (`exists_counterexample_variableOrder_multiterm_no_lower_bound`)**: Exhibits $\Omega = (0, \pi) \subset \mathbb{R}$, $T = 1$, $\ell = 1$, $q_1 \equiv 1$, $a \equiv 1$, $b \equiv 0$, $c \equiv -5$ ($\lambda = 5$), the $C^\infty$ function $u(x, t) = t \sin x$, and $\alpha_1(t) = \frac{1}{10(1 - \ln t)} \in (0, 1/10] \subset (0, 1)$ (with $\inf_{t \in (0, 1]} \alpha_1(t) = 0$), satisfying every hypothesis of `variableOrder_multiterm_strong_maximum_principle` except `hα_min`/`hα_low` and $(D_t^{\alpha_1(t)} + \mathcal{L} + c) u \le 0$ on $\Omega \times (0, 1]$, yet $u(\pi/2, 1) = 1 > 0$.

4. **Abstract boundary trace/conormal flux in Section 4.1 and Caputo integrability guard (`Defs.lean`, `WeakTruncation.lean`, `Extensions.lean`, `BoundaryAndVariableOrder.lean`)**:
   - **Section 4.1 boundary trace and conormal flux (`main.tex:709-741`)**: Rather than proving the Sobolev trace theorem and Green's divergence identity on general Lipschitz domains, `robin_weak_maximum_principle` (`Extensions.lean`) and `mixed_weak_maximum_principle` (`BoundaryAndVariableOrder.lean`) quantify over an abstract boundary measure `mu_bdry`, an abstract trace map `tr : W1p mu Omega 2 → EuclideanSpace ℝ (Fin d) → ℝ` axiomatized by scalar homogeneity (`htr_smul`) and truncation compatibility (`htr_posPartAbove`), and an abstract conormal flux function `Bu : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` not algebraically coupled to `a` or `u`. In `hsub`, `- ∫ x, Bu t x * tr χ x ∂mu_bdry` and `+ ∫ x, (Bu t x + g x t * tr (u t) x) * tr χ x ∂mu_bdry` cancel identically under `hBu_int` and `hgu_int`, leaving the integrated-by-parts Robin contribution `+ ∫ x, g x t * tr (u t) x * tr χ x ∂mu_bdry`. Similarly, `periodic_weak_maximum_principle` (`BoundaryAndVariableOrder.lean`) axiomatizes a truncation-closed subspace `V_per`, instantiated concretely by `periodicTraceSubmodule` for arbitrary traces `trL, trR`.
   - **`IsCaputoAdmissible` Bochner-integrability guard (`Defs.lean:140-150`)**: `IsCaputoAdmissible α T v` couples the paper's $C[0, T]$ and local $W^{1,\infty}(\epsilon, t)$ assumptions with `RiemannLiouvilleIntegrable (1 - α) 0 (deriv v) t` for $t \in (0, T]$ as a Bochner-integral guard.

## Source & Attribution

- **Title**: *Maximum principle for time-fractional parabolic equations with a reaction coefficient of arbitrary sign*
- **Author(s)**: Natalia Kopteva
- **Copyright**: Copyright © 2022 Natalia Kopteva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10220 (`arXiv:2202.10220v2`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All results in this formalization are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved hypotheses,
built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Caputo fractional derivative (`MeasureTheory.caputoDeriv`)**: the Caputo time derivative
  $D_t^\alpha v(t) = \frac{1}{\Gamma(1 - \alpha)} \int_0^t (t - s)^{-\alpha} v'(s)\,ds$ of order
  $\alpha \in (0, 1)$ from Equation (1.3).
- **Strong spatial elliptic operator (`strongEllipticOp`)**: the divergence-form spatial operator
  $\mathcal{L}(t) u = -\sum_{i,j=1}^d \partial_{x_i}(a_{ij}(x, t)\partial_{x_j} u)
  + \sum_{i=1}^d b_i(x, t)\partial_{x_i} u$ on open domains
  $\Omega \subset \mathbb{R}^d = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ from
  Equation (1.2).
- **Sobolev spaces $H^1(\Omega)$ and $H^1_0(\Omega)$ (`TauCeti.W1p`, `TauCeti.W1p0`,
  `TauCeti.w1p0Submodule`)**: weak solutions, truncations $(w - M')^+$ (`TauCeti.W1p.posPartAbove`),
  and weak elliptic bilinear pairings (`TauCeti.PDE.energyFormH1`).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2202_10220/Defs.lean` | Caputo time derivative `caputoTimeDeriv` (Equation (1.3)), admissible regularity class `IsCaputoAdmissible` (including the `RiemannLiouvilleIntegrable` Bochner-integrability guard), exponential rescaling `expRescale` ($\hat v(t) = e^{-\mu t} v(t)$), Luchko--Kopteva fractional kernels `luchkoLambda`, `luchkoLambdaInfty` (Equation (2.6)), `luchkoOmega` (Equation (2.4)), `luchkoOmegaKernel`, `luchkoTildeLambdaInfty`, strong spatial elliptic operator `strongEllipticOp` (Equation (1.2)), and weak elliptic coefficient/boundary conditions `IsEllipticDriftBounded` (Equation (3.1)) and `IsWeakBoundaryNonpos`. |
| `Papers/arxiv_2202_10220/StrongSolutions.lean` | Section 2: Luchko integration-by-parts identity (Equation (2.2)), exponentially rescaled Caputo identities (Equations (2.3), (2.5), (2.6), (2.7)), Lemma 2.1, Remark 2.2, Theorem 2.3 weak maximum and comparison principles for strong solutions, and Remark 2.4 (Equation (2.8) and $\lim_{t \to 0^+} \widetilde\Lambda_\infty(t) = \Lambda_\infty$). |
| `Papers/arxiv_2202_10220/WeakTruncation.lean` | Section 3 & Section 4.1 spatial truncation theory: pointwise quadratic-drift lower bound, truncation identity on $(w - M')^+$, Equation (3.3), Lemma 3.2 (Equation (3.2)), normalized test-function properties, and the Section 4.1 Neumann/Robin boundary modification of Lemma 3.2 (abstract boundary measure `mu_bdry`, trace `tr`, and flux `Bu`). |
| `Papers/arxiv_2202_10220/WeakSolutions.lean` | Section 3: test-function projection regularity, Equation (3.4), perturbed fractional kernel inequality, and Theorem 3.1 weak maximum principle for weak solutions in $H^1(\Omega)$. |
| `Papers/arxiv_2202_10220/Extensions.lean` | Section 4: Neumann/Robin boundary weak maximum principle (`robin_weak_maximum_principle` over abstract `mu_bdry`, `tr`, `Bu`, Section 4.1), variable-coefficient multiterm time-fractional parabolic problems (Section 4.2, Equation (4.1)), and variable-order Lemma 2.1 and pure-fractional strong maximum principle under $0 < \alpha_{\min} \le \alpha_i(t) < 1$ (Section 4.3). |
| `Papers/arxiv_2202_10220/BoundaryAndVariableOrder.lean` | Sections 4.1 & 4.3: mixed Dirichlet--Robin (`mixed_weak_maximum_principle` over abstract `mu_bdry`, `tr`, `Bu`, `V_D`) and periodic (`periodic_weak_maximum_principle` over truncation-closed `V_per`) weak maximum principles (Section 4.1); variable-order drift-Caputo strong maximum principle ($\partial_t u + q(t) D_t^{\alpha(t)} u$, no $\alpha_{\min}$ required), variable-order multiterm first-order ($\alpha_1(t) = 1$) strong maximum principle and weak maximum principle under $0 < \alpha_{\min} \le \alpha_i(t)$ (Section 4.3); and non-vacuity and counterexample witnesses including `exists_counterexample_variableOrder_multiterm_no_lower_bound`. |
| `## Formalization Notes` | Documentation of statement adjustments, the Section 4.3 $\alpha_{\min} > 0$ requirement and counterexample, and Section 4.1/integrability-guard abstractions. |
