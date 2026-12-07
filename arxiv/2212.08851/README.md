# Green's Functions and Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet Boundary Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alberto Cabada, Nikolay D. Dimitrov, and Jagan Mohan Jonnalagadda**, *"Green's Functions and Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet Boundary Conditions"*, [`arXiv:2212.08851v1`](https://arxiv.org/abs/2212.08851) (submitted `2022-12-17`).

## Source & Attribution

- **Title**: *Green's Functions and Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet Boundary Conditions*
- **Author(s)**: Alberto Cabada, Nikolay D. Dimitrov, and Jagan Mohan Jonnalagadda
- **Copyright**: Copyright © 2022 Alberto Cabada, Nikolay D. Dimitrov, and Jagan Mohan Jonnalagadda (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2212.08851](https://arxiv.org/abs/2212.08851) (`arXiv:2212.08851v1`, `main.tex`); arXiv `math.CA` (2022)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source preprint and this derived formalization are provided "as is", without warranties or representations of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_08851.lean`, `Papers/arxiv_2212_08851/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, theorems, and proofs of `arXiv:2212.08851v1` into Lean 4. Minor statement repairs and compiling counterexamples are documented below under `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, remark, identity, existence theorem, corollary, and worked numerical example across Sections 1–4 of `arXiv:2212.08851v1` is formalized inside `namespace Papers.arxiv_2212_08851` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- **Discrete fractional calculus & fixed-point foundations**: Built on canonical `PaperLib` carriers and theorems in `PaperLib.Analysis.DiscreteFractional.{FactorialPower,RiemannLiouville,MittagLeffler,DeltaMittagLeffler,DeltaLaplace}` (falling/rising factorial powers, discrete ray sums and convolutions, Riemann–Liouville fractional sums/differences, the two-parameter discrete delta Mittag-Leffler function $e_{\alpha,\beta}(\lambda, t)$, and unit-step discrete Laplace transforms $R_{t_0}$) and `PaperLib.Analysis.FixedPoint.{KrasnoselskiiZabreiko,GranasDugundji}` (the Krasnosel'skii–Zabreiko fixed-point theorem and the Granas–Dugundji / Leray–Schauder nonlinear alternative), recalled 1-to-1 in [`Prelims.lean`](Papers/arxiv_2212_08851/Prelims.lean).
- **Section 2 (Linear implicit problem & Green's function)**: Derives the initial-value evaluations (Eqs. (9) and (13)), Laplace-domain representation (Eqs. (8)–(16)), shift identities and Mittag-Leffler transform formulas (Eqs. (17)–(22)), convolution inversion, the explicit IVP representation (Eq. (23)), Dirichlet boundary elimination (Eq. (24)), the Green's function equivalence `isLinearImplicitDirichletSol_iff_eq_sum_green`, and the necessary and sufficient unique solvability criterion $e_{\upsilon-\mu,\upsilon}(\alpha, b+2) \neq 0$ (Theorem 9).
- **Section 3 (Nonlinear existence theory)**: Establishes Theorems 11 and 13 (together with the a priori bound `‖y‖ ≤ L`) and Corollary 14 on the finite-dimensional sup-norm Banach space `ImplicitDirichletSpace υ b`, carrying the denominator condition $e_{\upsilon-\mu,\upsilon}(\alpha, b+2) \neq 0$ and the shifted non-triviality condition $f(t + \upsilon - 1, 0) \neq 0$ (see `## Formalization Notes` below).
- **Section 4 (Worked examples)**: Evaluates exact rational kernel values (`e_{1, 3/2}(1/2, 7) = 370345 / 1024`), verifies nonnegativity of `G(t, s)` on `[-1/2, 15/2]_{ℕ_{-1/2}} × [1/2, 13/2]_{ℕ_{1/2}}`, computes `d = 2370208 / 9820953` (`1/6 < d` and `0.241341 < d < 0.241342`) and `M₂ = 78289167 / 4740416`, proves nontrivial solutions for both Example 15 and Example 16, and verifies the explicit bound `‖y‖ ≤ 74395.4` for Example 16.

## Module Structure

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Prelims.lean`](Papers/arxiv_2212_08851/Prelims.lean) | Section 1 (Defs 1, 2, 7; Lemmas 3–6; Remark 8) & Section 3 (Theorems 10, 12) | `fallingFactorial`, `fractionalSum`, `fractionalDiff`, `fwdDiff_fallingFactorial`, `discreteLaplace_fallingFactorial`, `discreteLaplace_fractionalDiff`, `discreteConvolution`, `discreteLaplace_convolution`, `deltaMittagLeffler`, `summable_deltaMittagLeffler`, `not_summable_deltaMittagLeffler_of_one_lt_abs`, `krasnoselskiiZabreiko_fixedPoint`, `leraySchauder_nonlinearAlternative` |
| [`Defs.lean`](Papers/arxiv_2212_08851/Defs.lean) | Grids, BVPs, Section 2 Green's function display, and Section 3 Banach-space and operator definitions | `dirichletDomain`, `interiorGrid`, `IsLinearImplicitDirichletSol`, `IsNonlinearImplicitDirichletSol`, `implicitDirichletGreen`, `implicitDirichletBoundConst`, `ImplicitDirichletSpace`, `implicitDirichletOp`, `implicitDirichletLinearOp` |
| [`Laplace.lean`](Papers/arxiv_2212_08851/Laplace.lean) | Section 1 (Eq. (5)) & Section 2 (Eqs. (8)–(22)) | `deltaFracSum_at_zero_of_lt_two`, `deltaFracSum_shift_at_zero_of_lt_one`, `discreteLaplace_linearImplicit_eq`, `discreteLaplace_discreteDeltaML_one`, `discreteLaplace_discreteDeltaML_two`, `discreteLaplace_discreteDeltaML_three`, `discreteLaplace_linearImplicit_eq_rayConv`, `not_discreteLaplace_deltaRLDiff_neg_order`, `not_discreteDeltaML_three_step_eq` |
| [`InitialValue.lean`](Papers/arxiv_2212_08851/InitialValue.lean) | Section 2 (Eq. (23)) | `sum_sub_mul_discreteDeltaML_general`, `linearImplicit_ivp_eq` |
| [`LinearDirichlet.lean`](Papers/arxiv_2212_08851/LinearDirichlet.lean) | Section 2 (Eq. (24), Theorem 9, and Green's function equivalence) | `linearImplicit_boundary_B_eq`, `sum_interiorGrid_implicitDirichletGreen_mul_eq`, `isLinearImplicitDirichletSol_iff_eq_sum_green`, `isNonlinearImplicitDirichletSol_iff_isFixedPt`, `existsUnique_linearImplicitDirichletSol_iff`, `linearImplicitDirichletSol_split_minus_ne` |
| [`NonlinearDirichlet.lean`](Papers/arxiv_2212_08851/NonlinearDirichlet.lean) | Section 3 (Theorems 11, 13; Corollary 14) | `exists_nonlinearImplicitDirichletSol_of_tendsto_div`, `exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const`, `exists_nonlinearImplicitDirichletSol_of_bound_const`, `exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop` |
| [`KernelRecurrence.lean`](Papers/arxiv_2212_08851/KernelRecurrence.lean) | Section 3 recurrence & witnesses | `discreteDeltaML_succ_eq`, `exists_counterexample_implicitDirichlet_denom_zero`, `exists_counterexample_nontrivial_unshifted_f_zero` |
| [`Examples.lean`](Papers/arxiv_2212_08851/Examples.lean) | Section 4 (Examples 15 & 16) | `discreteDeltaML_example_denom_ne_zero`, `implicitDirichletGreen_example_nonneg`, `implicitDirichletBoundConst_example_eq`, `implicitDirichletBoundConst_example_bounds`, `example2_weightedRowSum_eq`, `exists_example1_nontrivial_sol`, `exists_example2_nontrivial_sol`, `exists_example2_nontrivial_sol_norm_le` |
| [`../arxiv_2212_08851.lean`](Papers/arxiv_2212_08851/) | Umbrella module | Re-exports all eight paper modules |

## Formalization Notes

All line citations below refer to the compiled LaTeX source `main.tex` of `arXiv:2212.08851v1` (`2022-12-17`). Each of the five printed statement discrepancies below is a repairable Case-1 issue: the Lean formalization commits a compiling standard-Lean-axioms counterexample witness under all standing hypotheses together with the sharp repaired statement and all downstream results.

1. **Fractional-sum order sign in Lemma 5, Eq. (5) (`main.tex:257`, `arXiv:2212.08851v1`)**:
   - The printed identity writes $\Delta_{\mu - m}^{-(\mu - m)} f$ inside the initial-condition sum for $m - 1 < \mu < m$, where $-(\mu - m) = m - \mu > 0$, whereas the Riemann–Liouville Laplace transform uses the fractional sum $\Delta_{\mu - m}^{-(m - \mu)} = \Delta_{\mu - m}^{\mu - m}$ (as applied directly in Eq. (13), `main.tex:337`).
   - **Witness**: `Papers.arxiv_2212_08851.not_discreteLaplace_deltaRLDiff_neg_order` (`Laplace.lean`) shows at $\mu = 3/2$, $m = 2$, $s = 1$, $f(t) = 1_{\{t = -1/2\}}(t)$ that both `deltaFracSum (μ - m) (μ - m) f` and `deltaRLDiff (μ - m) (-(μ - m)) f` give $-1/8 \neq 1/2$.
   - **Repaired statements**: `Papers.arxiv_2212_08851.discreteLaplace_fractionalDiff` (`Prelims.lean`) and `Papers.arxiv_2212_08851.discreteLaplace_deltaRLDiff_order_one_two` (`Laplace.lean`).

2. **Intermediate falling-power order and Gamma denominator in Eq. (22) (`main.tex:381`, `arXiv:2212.08851v1`)**:
   - Lines 7–8 of Eq. (22) print $(k+1)\upsilon - k\mu - 1$ and $\Gamma((k+1)\upsilon - k\mu)$ instead of $(k+1)(\upsilon - \mu) - 1$ and $\Gamma((k+1)(\upsilon - \mu))$ (which appear in lines 5–6 and match line 9, $R_{\upsilon - 2}[e_{\upsilon - \mu, \upsilon - \mu}(\alpha, t - \upsilon + 2)](s)$).
   - **Witness**: `Papers.arxiv_2212_08851.not_discreteDeltaML_three_step_eq` (`Laplace.lean`) evaluates the printed line-8 series at $\upsilon = 3/2$, $\mu = 1/2$, $\alpha = 0$, $t = -1/2$ to $2/\pi \neq 1 = e_{1, 1}(0, 0)$.
   - **Repaired statement**: `Papers.arxiv_2212_08851.discreteLaplace_discreteDeltaML_three` (`Laplace.lean`) proves the equality from line 1 to line 9 directly.

3. **Sign before the upper-triangular sum in the unnumbered split Green's sum display preceding Theorem 9 (`main.tex:429`, `arXiv:2212.08851v1`)**:
   - The unnumbered split Green's sum display preceding Theorem 9 prints `-` instead of `+` before $\sum_{s = t + 1}^{\upsilon + b} [\frac{e_{\upsilon-\mu,\upsilon}(\alpha, t - \upsilon + 1)}{e_{\upsilon-\mu,\upsilon}(\alpha, b + 2)} e_{\upsilon-\mu,\upsilon}(\alpha, \upsilon + b - s)] h(s)$ (the unnumbered Green's function display following Theorem 9 at `main.tex:442` uses `+`).
   - **Witness**: `Papers.arxiv_2212_08851.linearImplicitDirichletSol_split_minus_ne` (`LinearDirichlet.lean`) evaluates the Green's sum at $\upsilon = 3/2$, $\mu = 1/2$, $\alpha = 0$, $b = 0$, $h \equiv 1$, $t = 1/2$ to $4/3$, whereas using `-` on $I_2$ yields $4/15 \neq 4/3$.
   - **Repaired statements**: `Papers.arxiv_2212_08851.sum_interiorGrid_implicitDirichletGreen_mul_eq` and `Papers.arxiv_2212_08851.isLinearImplicitDirichletSol_iff_eq_sum_green` (`LinearDirichlet.lean`).

4. **Omitted denominator nonvanishing hypothesis in Section 3 (`main.tex:480–484, 539–546, 564–568`, `arXiv:2212.08851v1`)**:
   - Theorem 11, Theorem 13, and Corollary 14 assume $|\alpha| < 1$ without repeating the Section 2 unique-solvability condition $e_{\upsilon - \mu, \upsilon}(\alpha, b + 2) \neq 0$ (Theorem 9, `main.tex:434`). When $e_{\upsilon - \mu, \upsilon}(\alpha, b + 2) = 0$, the expressions defining $G(t, s)$ and $d$ have vanishing denominator, and Corollary 14 admits unsolvable problems satisfying every stated hypothesis.
   - **Witness**: `Papers.arxiv_2212_08851.exists_counterexample_implicitDirichlet_denom_zero` (`KernelRecurrence.lean`) constructs $\alpha \in [-9/10, 0]$ (so $|\alpha| < 1$) at $\upsilon = 19/10$, $\mu = 1/10$, $b = 2$ with $e_{9/5, 19/10}(\alpha, 4) = 0$ and $f(s, r) = 1_{\{s = \upsilon + 2\}}(s)$, $g \equiv 1$, $\psi \equiv 1$ satisfying every hypothesis of Corollary 14 while the nonlinear Dirichlet problem (Eqs. (25) and (2)) has no solution.
   - **Repaired statements**: `Papers.arxiv_2212_08851.exists_nonlinearImplicitDirichletSol_of_tendsto_div`, `Papers.arxiv_2212_08851.exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const`, `Papers.arxiv_2212_08851.exists_nonlinearImplicitDirichletSol_of_bound_const`, and `Papers.arxiv_2212_08851.exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop` (`NonlinearDirichlet.lean`) explicitly carry `(hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)`.

5. **Shifted argument in the Section 3 non-triviality clause (`main.tex:483, 545, 559, 567`, `arXiv:2212.08851v1`)**:
   - Theorems 11 and 13 and Corollary 14 state that $y \not\equiv 0$ when $f(t, 0) \neq 0$ for at least one $t \in I = \{0, \dots, b + 1\}$ (`main.tex:559` writes $f(t, 0) \not\equiv 0$ on $[\upsilon - 2, \upsilon + b + 1]_{\mathbb{N}_{\upsilon - 2}}$), whereas Eq. (25) (`main.tex:449–451`) evaluates $f$ exclusively at the shifted interior points $(t + \upsilon - 1, y(t + \upsilon - 1))$ for $t \in I$, which are disjoint from $I$ when $1 < \upsilon < 2$.
   - **Witness**: `Papers.arxiv_2212_08851.exists_counterexample_nontrivial_unshifted_f_zero` (`KernelRecurrence.lean`) shows at $\upsilon = 3/2$, $\mu = 1/2$, $\alpha = 0$, $b = 0$, $f(s, r) = 1_{\{s = 0\}}(s)$ that every standing hypothesis of Theorems 11 and 13 and Corollary 14 holds together with $f(0, 0) = 1 \neq 0$, yet every solution vanishes identically on `dirichletDomain υ b`.
   - **Repaired statements**: `Papers.arxiv_2212_08851.IsNonlinearImplicitDirichletSol.not_equiv_zero_of_exists_f_zero_ne_zero` (`Defs.lean`) and the four nonlinear existence theorems in `NonlinearDirichlet.lean` require `∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0`.

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2212_08851
```
