# Vectorized Adjoint Sensitivity Method for Graph Convolutional Neural Ordinary Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jack Cai, *Vectorized Adjoint Sensitivity Method for Graph Convolutional Neural Ordinary Differential Equations* (`arXiv:2209.06886v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Argument of `step` in Equation (30) (`main.tex`, lines 628–644)**:
   - *Source statement*: Equation (30) (and the preceding display at lines 628–630) writes
     $$-A \cdot \left(\frac{\partial L}{\partial H(t)} \odot \mathrm{step}(H(t))\right) \cdot W^T$$
     for the vectorized hidden-state adjoint of $f(H(t), A, W) = \mathrm{ReLU}(A H(t) W)$.
   - *Mathematical issue*: By the chain rule applied to $H \mapsto \mathrm{ReLU}(A H W)$, the outer activation $\mathrm{ReLU}$ is evaluated at the pre-activation $Z = A H W$, not at $H$. Whenever $\mathrm{sign}((A H W)_{ij}) \neq \mathrm{sign}(H_{ij})$, evaluating `step` at $H$ produces an incorrect Jacobian.
   - *Formalization note*: `vectorized_gcdeState_adjoint`, `vectorized_gcdeState_adjoint_symm`, `vectorized_gcdeStateRow_adjoint`, `gcde_adjoint_ode_vectorized`, and `gcde_adjoint_ode_vectorized_symm` in `VectorizedAdjoint.lean` prove the sharp amended formula using `stepMatrix (A * H * W)` (away from the non-differentiable kink `(A * H * W) i j = 0`). The un-repaired source formula is shown not to hold as stated by the compiling `2 × 2` counterexample `erratum_eq30_step_arg_counterexample` in `ExamplesAndErrata.lean` (with $A = I_2$, $W = -I_2$, $H_{ij} = 1$, and $\partial L / \partial H = I_2$, where all entries of both $H$ and $A H W$ are nonzero).

2. **Adjoint matrix and `step` argument in Equation (33) (`main.tex`, lines 824–837)**:
   - *Source statement*: Equation (33) writes
     $$\mathrm{vectorized}\!\left(-\frac{\partial L}{\partial \mathbf{w}}^T \frac{\partial \widehat{f}(\mathbf{h}(t), A, W)}{\partial \mathbf{w}}\right) = -(A H(t))^T \cdot \left(\frac{\partial L}{\partial W} \odot \mathrm{step}(H(t))\right).$$
   - *Mathematical issue*: Two substitutions from the preceding general case $g(B) = X B$ (Equation (31), where $X = A H(t)$ and the output is $Z = A H(t) W$) do not match the chain rule: (i) the outer adjoint multiplying $\frac{\partial \widehat{f}}{\partial \mathbf{w}}$ in Equation (23) (`main.tex:436–437`) is the hidden-state adjoint $\frac{\partial L}{\partial \mathbf{h}(t)}$ (rolled as $\frac{\partial L}{\partial H(t)}$), not $\frac{\partial L}{\partial W}$; and (ii) the derivative of $\mathrm{ReLU}(A H(t) W)$ contributes `step(A H(t) W)`, not `step(H(t))`.
   - *Formalization note*: `vectorized_gcdeParam_adjoint`, `vectorized_gcdeParamRow_adjoint`, and `gcde_adjoint_paramGrad_vectorized` in `VectorizedAdjoint.lean` prove the sharp amended formula using `-(A * H)ᵀ * (dLdH ⊙ stepMatrix (A * H * W))` (when all entries of $A H W$ are nonzero). The un-repaired source formula is shown not to hold as stated by the compiling `2 × 2` counterexample `erratum_eq33_counterexample` in `ExamplesAndErrata.lean`.

3. **Unrolling conventions in Equations (10)–(16), (17)–(21), (24)–(28), and (31)–(32)**:
   - *Formalization note*: The paper leaves row-major vs. column-major unrolling implicit depending on context (`main.tex:116`), unrolling $A$ column-major and $B, C$ row-major in Sections 2.1–2.2 and 2.5–2.6 (including at `main.tex:241`, where the prose writes "unroll $B$ by rows and $C$ by columns" while the displayed Jacobian $J_{\widehat{h}}$ at `main.tex:244–301`, Equation (18), indexes $C$ in row-major order), while taking row-major derivatives in Equations (4), (5), (22), and (23). `VectorizedAdjoint.lean` proves both the mixed convention matching the paper's matrix factorizations (`vectorized_fHat_pullback`, `vectorized_gHat_pullback`, `vectorized_gcdeState_adjoint`, `vectorized_gcdeParam_adjoint`) and the self-consistent row-major convention (`vectorized_fHatRow_pullback`, `vectorized_gHatRow_pullback`, `vectorized_gcdeStateRow_adjoint`, `vectorized_gcdeParamRow_adjoint`, `gcde_adjoint_ode_vectorized`, `gcde_adjoint_paramGrad_vectorized`).

4. **One-sided derivative convention for ReLU at $0$ (`main.tex`, lines 618–625)**:
   - *Formalization note*: Equation (29) defines $\mathrm{step}(0) = 0$. Since $\mathrm{ReLU}(x) = \max(0, x)$ is not classically differentiable at $x = 0$, all theorems differentiating $\mathrm{ReLU}(A H W)$ include the explicit open-locus non-vanishing hypothesis `∀ i j, (A * H * W) i j ≠ 0`.

## Source & Attribution

- **Title**: *Vectorized Adjoint Sensitivity Method for Graph Convolutional Neural Ordinary Differential Equations*
- **Author(s)**: Jack Cai
- **Copyright**: Copyright © 2022 Jack Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06886 (`arXiv:2209.06886v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, Jacobian computations, vectorized matrix pullback identities, and GCDE adjoint ODE / parameter-gradient derivations in Sections 1.1–1.5 and 2.1–2.6 of `arXiv:2209.06886v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Residual networks and continuous-time Neural ODEs** (Equations (1)–(5)): discrete residual step `resNetStep`, continuous-time trajectory predicate `IsNeuralODESolution`, integral equivalence `neuralODE_integral_form`, multivariable Jacobian `jacobian` via `fderiv ℝ`, backward adjoint trajectory `IsAdjointTrajectory`, and parameter gradient integral `adjointParamGrad`.
- **Unrolling/rolling conventions and Jacobian chain rule** (Equations (7)–(12)): row-major and column-major vectorizations (`unrollRow`, `rollRow`, `unrollCol`, `rollCol`) built on `Matrix.lexRowMatrixEquiv` and `Matrix.lexColMatrixEquiv`, plus the multivariable Jacobian chain rule `jacobian_comp`.
- **Matrix-multiplication Jacobians** (Equations (13)–(21)): explicit Jacobians `jacobian_gHat` for `g(A) = X A`, `jacobian_hHat` (using `Matrix.reindex` and Kronecker product `⊗ₖ` for $I_m \otimes Y^T$) for `h(B) = B Y`, and block multiplication `jacRightMulMat_mul_jacLeftMulMat` identifying $J_{\widehat{h} \circ \widehat{g}}$ with `jacBilinearMat X Y`.
- **Vectorized matrix pullbacks** (Equations (24)–(28), (31)–(32)): general vectorized adjoint formulas `vectorized_fHat_pullback` ($-X^T \frac{\partial L}{\partial C} Y^T$) and `vectorized_gHat_pullback` ($-X^T \frac{\partial L}{\partial B}$), together with their consistent row-major variants `vectorized_fHatRow_pullback` and `vectorized_gHatRow_pullback`.
- **GCDE adjoint ODE and parameter gradient** (Equations (6), (22)–(23), (29), and amended Equations (30), (33)): differentiability of elementwise `ReLU` away from zero pre-activations (`jacobian_relu_vec_of_ne_zero`), vectorized GCDE state adjoint `vectorized_gcdeState_adjoint_symm` and continuous ODE `gcde_adjoint_ode_vectorized_symm`, and vectorized filter-parameter adjoint `vectorized_gcdeParam_adjoint` and integral `gcde_adjoint_paramGrad_vectorized`.

Two mathematical discrepancies in Equations (30) and (33) of `arXiv:2209.06886v1` (evaluation of `step` at `H(t)` instead of `A * H(t) * W`, and pulling back `∂L/∂W` instead of `∂L/∂H(t)`) are documented and disproved by compiling `2 × 2` counterexamples in `## Formalization Notes` and `ExamplesAndErrata.lean`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers.arxiv_2209_06886.Defs` | Core definitions for Neural ODEs, Jacobians, row/column unrolling, and GCDE |
| `Papers.arxiv_2209_06886.CalculusAndJacobians` | Integral form, chain rule, matrix-product Jacobians, and ReLU derivative |
| `Papers.arxiv_2209_06886.VectorizedAdjoint` | Vectorized bilinear/left-multiplication pullbacks and repaired GCDE adjoint ODE/gradient |
| `Papers.arxiv_2209_06886.ExamplesAndErrata` | Non-degenerate `2 × 2` joint witnesses and compiling formalization notes counterexamples |
