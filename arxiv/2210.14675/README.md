# Comparison of Neural Closure Models for Discretised PDEs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, error bounds, spatial PDE discretizations,
convolutional neural network closure architectures, and pseudospectral Kuramoto-Sivashinsky
formulation from `arXiv:2210.14675v2`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Theorem 3.2 (`3-theory.tex:81-98`, , `arXiv:2210.14675v2`) —
   index range in condition `a)`**:
   - **Compiled statement**: Condition `a)` requires
     $\|\mathbf{u}_{\mathrm{ref}}(t_{i+1}) - G(\mathbf{u}_{\mathrm{ref}}(t_i); \vartheta)\|
     \leq \varepsilon$ for $i = 1, 2, \dots, N_t$, while the conclusion asserts
     $\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \varepsilon \frac{C^k - 1}{C - 1}$
     for all $k = 0, 1, 2, \dots$.
   - **Note**: The printed index range omits $i = 0$ (which is used in the paper's proof at
     $k = 1$ to bound $\|G(\mathbf{u}_{\mathrm{ref}}(t_0); \vartheta) -
     \mathbf{u}_{\mathrm{ref}}(t_1)\|$) and stops at $i = N_t$ (leaving steps $k > N_t + 1$
     unconstrained).
   - **Formal counterexample**: `Papers.arxiv_2210_14675.error_bound_discrete_literal_counterexample`
     (in `Papers/arxiv_2210_14675/ErrorBounds.lean`) constructs explicit sequences on
     `EuclideanSpace ℝ (Fin N_x)` ($N_x \ge 1$) for arbitrary $N_t \ge 1$, $C > 0$ with $C \neq 1$,
     and $\varepsilon > 0$ showing that (i) restricting `a)` to $1 \le i \le N_t$ allows the bound
     to fail at $k = 1$, and (ii) restricting `a)` to $0 \le i \le N_t$ allows the bound to fail at
     $k = N_t + 2$.
   - **Amended statements**: `Papers.arxiv_2210_14675.error_bound_discrete` proves the bound for
     all $k \in \mathbb{N}$ when `a)` holds for all $i \in \mathbb{N}$, and
     `Papers.arxiv_2210_14675.error_bound_discrete_of_le` proves the finite-horizon bound for all
     $k \le N_t$ when `a)` holds for all $i < N_t$.

## Source & Attribution

- **Title**: *Comparison of neural closure models for discretised PDEs*
- **Author(s)**: Hugo Melchers, Daan Crommelin, Barry Koren, Vlado Menkovski, Benjamin Sanderse
- **Copyright**: Copyright © 2022 Hugo Melchers, Daan Crommelin, Barry Koren, Vlado Menkovski, Benjamin Sanderse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14675 (`arXiv:2210.14675v2`); DOI: https://doi.org/10.1016/j.camwa.2023.04.030; arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical definitions, theorems, analytical bounds, differential and discrete
equations, spatial discretizations, convolutional neural network closure architectures,
conservation laws, symmetry properties, and evaluation metrics from Sections 2–4 and Appendices A–B
of `arXiv:2210.14675v2` are formalized under standard Lean axioms. The floating-point training runs
and empirical test-set tables reported in Section 4 (`Tables 2–3` and numerical plots) are
empirical computational experiments rather than mathematical theorems; their underlying loss
functionals, discrete and continuous dynamical models, spatial operators, convolutional
architectures, and structural invariants are formalized.

See `## Formalization Notes` for a minor index-range discrepancy in the printed
statement of Theorem 3.2 (`3-theory.tex:81-98` in `arXiv:2210.14675v2`), formalized with a
compiling counterexample and both the infinite-horizon and finite-horizon amended bounds.

## Section-to-Module Mapping

| Paper Section | Lean Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2 (`2-preliminaries.tex`, Eqs. (1)–(7b)) | `Papers/arxiv_2210_14675/Preliminaries.lean` | Neural closure models $\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}t} = f(\mathbf{u}) + \mathrm{NN}(\mathbf{u}; \vartheta)$, pure neural ODEs, periodic forward-difference operator $\Delta_{\mathrm{fwd}}$ (built on Mathlib's `fwdDiff 1`), momentum conservation $\sum_i (\Delta_{\mathrm{fwd}} \mathbf{v})_i = 0$, derivative-fitting MSE loss, discrete solver rollouts, trajectory-fitting MSE loss, RMSE, and the continuous-time interpolating adjoint ODE system (scalar and Hilbert-space vector-valued parameter gradient formulations, sensitivity conservation, and ODE-coupled multi-snapshot recovery). |
| Section 3 (`3-theory.tex`, Theorems 3.1–3.2, Eqs. (8a)–(8b)) | `Papers/arxiv_2210_14675/ErrorBounds.lean`, `Papers/arxiv_2210_14675/DiscretisedPDEs.lean` | Theorem 3.1 continuous-time derivative-fitting error bound $\|\mathbf{u}_{\mathrm{ref}}(t) - \mathbf{u}(t)\| \leq \frac{\varepsilon}{C}(e^{Ct} - 1)$ via Grönwall's inequality, additive closure Lipschitz bounds (including the stiff reverse-triangle lower bound $C_g \geq L_f - C_{\mathrm{NN}}$ and non-Lipschitzness of quadratic Burgers/KS operators), Theorem 3.2 discrete-time trajectory-fitting error bound $\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \varepsilon \frac{C^k - 1}{C - 1}$, tightness witnesses, counterexample to the literal $i \in \{1, \dots, N_t\}$ range, the $C = 1$ linear bound $\varepsilon k$, the contraction ($0 < C < 1$) Banach fixed-point convergence and reference-trajectory boundedness theorems, multi-step unrolled ($N_t > 1$) bounds, and the exponentially weighted trajectory MSE loss $\mathrm{Loss}_c$ ($c = 0$ MSE recovery and $c = 1$ Lyapunov growth cancellation). |
| Section 4 (`4-numerical-experiments.tex`, Eqs. (9)–(12), Fig. 4) | `Papers/arxiv_2210_14675/Preliminaries.lean`, `Papers/arxiv_2210_14675/ErrorBounds.lean`, `Papers/arxiv_2210_14675/PseudospectralKS.lean` | Perturbed adjoint stationary condition, norm-threshold gradient clipping, multi-segment trajectory splitting with boundary continuity, average trajectory energy $E_{\mathrm{avg}}$, valid prediction time (VPT) threshold $0.4 E_{\mathrm{avg}}$, VPT functional $\mathrm{VPT} \in \mathrm{WithTop}\,\mathbb{R}$, Lyapunov time $T_{\mathrm{Lyap}} = \lambda_{\max}^{-1}$, and VPT lower bounds from Theorems 3.1 and 3.2. |
| Appendix A (`6-appendix.tex`, Eqs. (13)–(17), Fig. 8) | `Papers/arxiv_2210_14675/DiscretisedPDEs.lean` | Random smooth Fourier initial conditions, real trigonometric equivalence, amplitude normalization to $\max_i |\mathbf{u}_i(0)| = 2$, chunk-averaging spatial downsampling $\Pi_M$, Jameson's finite-volume Burgers discretization (momentum conservation, shift equivariance, central flux skew-symmetry, non-commutation with spatial downsampling, and non-Lipschitzness), and Kuramoto-Sivashinsky spatial discretization (5-wide stencil factorization, equivalence of flux-difference and expanded forms, momentum conservation, shift equivariance, discrete energy balance, non-Lipschitzness, and Edson et al. Lyapunov spectrum). |
| Appendix B.1 (`6-appendix.tex`, Tables 4–5) | `Papers/arxiv_2210_14675/NeuralClosureModels.lean` | Two-channel quadratic feature lift, centered periodic 1D convolutional evaluation on `NeuralNetwork.Conv1DLayer`, Table 4 `SmallCNN` (57 parameters) and Table 5 `LargeCNN` (533 parameters) architectures, discrete momentum conservation, exact output invariance under the final convolutional layer's scalar bias parameter, periodic translation equivariance, coupled PDE closure conservation/equivariance, and Euclidean grid bridges. |
| Appendix B.2 & Section 4.2.3 (`6-appendix.tex`, Eq. (18); `4-numerical-experiments.tex`, Eq. (12)) | `Papers/arxiv_2210_14675/PseudospectralKS.lean` | Spectral wavenumber diagonal $\mathbf{\Lambda}$, linear symbol $\lambda^2 - \lambda^4$, pseudospectral Kuramoto-Sivashinsky ODEs without and with physical-space closure defined directly via Mathlib's `ZMod.dft`, unconditional spectral mean-mode conservation for `largeCNNClosure`, Hermitian conjugate symmetry, and non-degenerate intended-domain joint hypothesis witnesses on $\mathbb{R}^{64}$ and $\mathbb{R}^{128}$. |
