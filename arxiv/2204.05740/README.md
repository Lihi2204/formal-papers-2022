# Adaptive Cross Approximation for Tikhonov Regularization in General Form (`arXiv:2204.05740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Thomas Mach, Lothar Reichel, and Marc Van Barel**, *"Adaptive cross approximation for Tikhonov regularization in general form"*, `arXiv:2204.05740v1` (`2022-04-12`). All formalized declarations live strictly inside `namespace Papers.arxiv_2204_05740`, compile without `sorry`, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Thomas Mach, Lothar Reichel, and Marc Van Barel, *"Adaptive cross approximation for Tikhonov regularization in general form"*, `arXiv:2204.05740v1` (`2022-04-12`), <https://arxiv.org/abs/2204.05740>.

None.

## Source & Attribution

- **Title**: *Adaptive cross approximation for Tikhonov regularization in general form*
- **Authors**: Thomas Mach, Lothar Reichel, and Marc Van Barel
- **Copyright**: Copyright © 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2204.05740> (`arXiv:2204.05740v1`, `math.NA`, submitted 2022-04-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties or conditions of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2204_05740.lean` and `Papers/arxiv_2204_05740/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the `arXiv:2204.05740v1` LaTeX preprint by translating its mathematical definitions, operator identities, variational problems, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, matrix factorizations, variational characterizations, discrepancy solvability and zero-noise convergence results, stopping-criterion bounds, and discrete derivative regularization operators across Sections 1–4 of `arXiv:2204.05740v1`:

1. **Continuous Motivation and General-Form Tikhonov Regularization (Section 1)**:
   - First-kind Fredholm integral operators `(𝒜 x)(s) = ∫ κ(s, t) x(t) dν(t)` (`\eqref{inteq}`) and weak Galerkin electrostatic stiffness matrices for the Coulomb kernel `(4π ε₀ ‖x - y‖)⁻¹`, including symmetry under `SFinite` product integrability and a non-degenerate symmetry witness (Example 1.1, `\eqref{potential}`).
   - Rectangular general-form Euclidean Tikhonov minimization `min_{x ∈ ℝ^n} {‖A x - g‖² + μ ‖L x‖²}` (`\eqref{tikhonov}`), positive definiteness of `Aᵀ A + μ Lᵀ L` if and only if `ker(A) ∩ ker(L) = {0}` (`\eqref{nullcond}`), closed-form minimizer `x_μ = (Aᵀ A + μ Lᵀ L)⁻¹ Aᵀ g` (`\eqref{tiksol}`), and exact equivalence between unique global solvability and `ker(A) ∩ ker(L) = {0}`.
   - Morozov's discrepancy principle `‖A x_μ - g‖ = η δ` (`\eqref{exsys}`, `\eqref{discrp}`): continuity and monotonicity of `μ ↦ ‖A x_μ - g‖` on `(0, ∞)`, exact strict-monotonicity characterization, limits as `μ → 0⁺` and `μ → +∞`, necessary and sufficient bracket conditions for unique solvability `∃! μ > 0`, and asymptotic convergence `x_{μ(δ)}(g_δ) → x̂` as `δ → 0⁺` to the unique `L`-minimal-norm solution of `A x = ĝ` (specializing to `A⁺ ĝ` for `L = I`).

2. **Skeleton Decomposition and Adaptive Cross Approximation (Section 2)**:
   - Rectangular cross / skeleton approximation `M_k = A(:, ci) A(ri, ci)⁻¹ A(ri, :)`, exact row and column interpolation when the `k × k` core `A(ri, ci)` is nonsingular, rank equality `rank(M_k) = k`, exact recovery `M_k = A` when `rank(A) ≤ k`, and symmetry preservation `isSymm_crossApprox_self`.
   - Greedy maximum-magnitude pivot selection (`IsMaxAbsPivot`) and the iterative rank-one ACA recurrence (`w_t^{(r)}`, `δ_t`, `w_t^{(c)}`, `M_k`, `R_k = A - M_k`), sample-set remainder updates (`\eqref{set_pi}`, `\eqref{Rk}`), pivot row/column annihilation, core determinant identity `det A(ri, ci) = ∏_{ℓ < k} δ_ℓ`, and exact agreement `acaApprox A pivots k = crossApprox A ri ci` whenever the first `k` pivots are nonzero.

3. **Skinny QR Subspace Reduction, Modified Discrepancy Principle, and Stopping Criterion (Section 3)**:
   - Factor-matrix identity `M_k = W_k^{(c)} (W_k^{(r)})ᵀ` (`\eqref{Mk}`), skinny QR decomposition `M_k = Q_k^{(c)} R_k^{(c)} (R_k^{(r)})ᵀ (Q_k^{(r)})ᵀ` (`\eqref{QRfact}`, `\eqref{QRMk}`), null-space dimension bound `dim ker(M_k) ≥ n - k` with a non-uniqueness witness for `\eqref{tikhonov2}`, exact uniqueness criterion `ker(M_k Q_k^{(r)}) ∩ ker(L Q_k^{(r)}) = {0}` (`\eqref{nullcond2}`) for `\eqref{tikhonov3}` with sufficiency of nonsingular `R_k^{(c)}, R_k^{(r)}`, rectangular QR factorization and compression `L Q_k^{(r)} = Q_k^{(L)} R_k^{(L)}` (`\eqref{LQ}`) yielding the Pythagorean reduction to the `k × k` problem `\eqref{tikhonov4}`, and standard-form substitution `z = R_k^{(L)} y` (`\eqref{reduced}`) recovering `y_μ = (R_k^{(L)})⁻¹ z_μ` and `x̃_μ = Q_k^{(r)} y_μ`.
   - Modified discrepancy principle `\eqref{discr2}`: symmetry, idempotence, orthogonality, fixed-point property, and range identity `range(Q_k^{(c)} (Q_k^{(c)})ᵀ) = range(M_k)` when `R_k^{(c)}, R_k^{(r)}` are nonsingular, invariance `x_μ(M_k, L, Q_c Q_cᵀ g) = x_μ(M_k, L, g)`, compressed discrepancy norm equality, and unique solvability for `μ > 0` in the full-space formulation `\eqref{tikhonov2}`, the general-form subspace formulation `\eqref{tikhonov4}` (without requiring invertible `R_k^{(L)}`), and the standard-form reduced formulation `\eqref{reduced}`.
   - Stopping criterion (`\eqref{discrp2}`–`\eqref{Sk}`): spectral-norm perturbation inequality `‖A x - g‖ ≤ ‖A - M_k‖ ‖x‖ + ‖M_k x - g‖`, Frobenius comparison `‖A - M_k‖ ≤ ‖A - M_k‖_F`, remainder-based sampled estimator `S_k` with full-sample exactness `S_k(univ) = ‖A - M_k‖_F`, minimal stopping index `k*`, the residual bound `‖A x - g‖ ≤ (η₁ + η₂) δ`, and an end-to-end stopping witness using `acaTikhonovSol`.

4. **Finite-Difference and 2D Kronecker Regularization Operators (Section 4)**:
   - 1D regularization matrices `L_0 = I_n`, `L_1 ∈ ℝ^{(n-1)×n}` (`\eqref{L1}`), and `L_2 ∈ ℝ^{(n-2)×n}` (`\eqref{L2}`), operator factorization `-(L_1^{(n-1)} L_1^{(n)}) = L_2^{(n)}`, exact null-space characterizations (constants for `L_1`, affine-linear discretizations for `L_2`), ranks, and nullities.
   - 2D Kronecker vertical stacks `L_{0,⊗}`, `L_{1,⊗}` (`\eqref{Ltensor1}`), and `L_{2,⊗}` (`\eqref{Ltensor2}`), Gram identity `(L_⊗)ᵀ L_⊗ = I_n ⊗ (Lᵀ L) + (Lᵀ L) ⊗ I_n`, slice kernel theorem, and constant / bilinear 2D grid null-space characterizations, together with end-to-end `Fin 3 × Fin 3` pipeline and singular-`R_L` separation witnesses using `L_1`.

**Out of formal scope**: Hardware memory/runtime benchmarks in Example 1.1 (`H2Lib`) and the floating-point MATLAB numerical experiments and `.eps` error curves in Section 4 Experiments 1–6 (`Regularization Tools` and `IR Tools` benchmark matrices `gravity`, `baart`, `phillips`, and `EXdiffusion_rrgmres`).

## Module Layout

| File | Paper Sections | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_05740.lean` | Sections 1–4 | Top-level paper umbrella re-exporting all submodules |
| `Papers/arxiv_2204_05740/AdaptiveCrossApprox.lean` | Section 2, Section 3.1 (`\eqref{Mk}`) | Skeleton / cross approximation, greedy pivot selection, rank-one ACA recurrence, and core determinant formula |
| `Papers/arxiv_2204_05740/FredholmTikhonov.lean` | Section 1 (`\eqref{inteq}`–`\eqref{tiksol}`, `\eqref{potential}`) | Fredholm integral operators, Coulomb Galerkin stiffness matrices, and general-form Euclidean Tikhonov minimization |
| `Papers/arxiv_2204_05740/SkinnyQRReduction.lean` | Section 3.1 (`\eqref{QRfact}`–`\eqref{reduced}`), Section 3.2 (projector) | Skinny QR subspace compression, `\eqref{LQ}` regularization QR factorization, standard-form substitution, and range projector `Q_c Q_cᵀ` |
| `Papers/arxiv_2204_05740/StoppingCriterion.lean` | Section 3.3 (`\eqref{discrp2}`–`\eqref{Sk}`) | Spectral/Frobenius stopping bounds, sampled estimator `S_k`, minimal stopping step `k*`, and residual upper bounds |
| `Papers/arxiv_2204_05740/RegularizationMatrices.lean` | Section 4 (`\eqref{L1}`–`\eqref{Ltensor2}`) | 1D and 2D Kronecker finite-difference regularization matrices, null spaces, ranks, and Gram identities |
| `Papers/arxiv_2204_05740/DiscrepancyPrinciple.lean` | Section 1 (`\eqref{exsys}`–`\eqref{discrp}`) | Morozov discrepancy solvability and asymptotic `δ → 0⁺` convergence to the `L`-minimal-norm solution |
| `Papers/arxiv_2204_05740/ModifiedDiscrepancy.lean` | Section 3.2 (`\eqref{discr2}`) | Modified ACA discrepancy solvability for full-space, general-form subspace, and standard-form reduced solutions |
| `Papers/arxiv_2204_05740/Witnesses.lean` | Sections 1–4 | Positive and negative intended-domain non-vacuity and sharpness witnesses |
| `## Formalization Notes` | All | Formalization notes record (`None.`) |
