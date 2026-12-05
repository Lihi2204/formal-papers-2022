# Formalization of `arXiv:2204.03893v2`

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of
the mathematical formulations, multilinear identities, finite element matrix and third-order tensor
assembly algorithms, and nonlinear transient heat transfer linearization in Yannis Voet, *On the
fast assemblage of finite element matrices with application to nonlinear heat transfer problems*
(`arXiv:2204.03893v2`).

## Source & Attribution

- **Title**: *On the fast assemblage of finite element matrices with application to nonlinear heat transfer problems*
- **Author(s)**: Yannis Voet
- **Copyright**: Copyright © 2022 Yannis Voet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03893 (`arXiv:2204.03893v2`, `Publication_ArXiv.tex`; `arXiv:2204.03893` in `NOTICE`); DOI: https://doi.org/10.1016/j.amc.2022.127516; *Applied Mathematics and Computation* 436C (2023) 127516
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. empirical scope**: Sections 2–5 and Section 7 of `arXiv:2204.03893v2` are formalized in full, together with all mathematical definitions, polynomial quadrature exactness properties, matrix-free/tensor-free operator identities, and transient heat-transfer differential and boundary-flux equations from Section 6. The Section 2 strong-to-weak variational derivation (`strong_to_weak_rect2D`, `weakParabolicEq_rect2D_of_strong` in `GalerkinMethod.lean`) is formalized on axis-aligned two-dimensional rectangular domains `rect2D a₁ b₁ a₂ b₂` (covering the `(0, 1)^2` and `(0, 0.2)^2` problems in Section 6, rather than general curved/polyhedral Lipschitz domains in $\mathbb{R}^d$), whereas the weak variational problem, Galerkin equivalence, matrix/tensor assembly algorithms, and nonlinear Newton tangent identities hold over general measurable domains $\Omega \subset \mathbb{R}^d$. Empirical wall-clock execution timings comparing MATLAB, FreeFEM++, and MATLAB's PDE toolbox in Section 6 (Tables 1–5 and Figures 3–6, 8–9) are software performance benchmarks outside mathematical theorem scope.

## Module Structure (`namespace Papers.arxiv_2204_03893`)

| Module | Paper sections | Mathematical content |
| :--- | :--- | :--- |
| `Papers/arxiv_2204_03893/KhatriRaoVec.lean` | Sections 4, 5, 7 | Column-major matrix and 3-tensor vectorization (`vec3`, `vec3LinearEquiv`), Khatri–Rao and 3-way Khatri–Rao identities, two-pass diagonal scaling of Hadamard weight matrices, horizontal block-row congruence products, mode-1/mode-2 contractions, and symmetric `n * (n + 1) / 2` upper-triangular row elimination on `Matrix.UpperTriIdx` |
| `Papers/arxiv_2204_03893/GalerkinMethod.lean` | Section 2 | Euclidean `gradient` and `MeasureTheory.fderivDivergence`, pointwise Green identity, 2D rectangular divergence theorem and strong-to-weak parabolic variational derivation (`rect2D`), Galerkin expansion, global mass/conductivity/reaction/stiffness matrices and load vector, symmetry, positive semidefiniteness, and equivalence with `M *ᵥ uDot + K *ᵥ u = f` |
| `Papers/arxiv_2204_03893/ElementAssembly.lean` | Sections 3, 4, 6.1–6.2 | Global scatter-assembly and matrix-free action, mesh integral additivity and support reduction, affine reference-element pullbacks and basis Jacobian chain rule, polynomial quadrature exactness (degrees `2 * k` and `2 * (k - 1)`), Algorithm 1 (`classicalAssemblage`), Algorithm 2 (`alternativeAssemblage` with matrix-specific quadrature rules), equivalence of Algorithms 1 and 2, and exactness against global variational matrices |
| `Papers/arxiv_2204_03893/ElementExtensions.lean` | Section 7 | Multi-type mesh splitting, isoparametric quadrature-dependent Jacobians, anisotropic matrix-valued conductivity pullback and Kronecker decoupling, and symmetric local matrix recovery from `upperTriRows` |
| `Papers/arxiv_2204_03893/ElementExamples.lean` | Sections 3, 4, 6.1 | Concrete planar $\mathbb{P}_1$ (3-node) and $\mathbb{P}_2$ (6-node) Lagrange reference triangles, degree-2 exactness of the 3-point interior Gaussian rule, exact $\mathbb{P}_2$ local conductivity quadrature, end-to-end zero-error assembly on a 2-triangle Courant $\mathbb{P}_1$ mesh of `(0, 1)^2`, and concrete non-vacuity of `galerkin_variational_iff_mulVec_eq` |
| `Papers/arxiv_2204_03893/NonlinearNewton.lean` | Sections 5, 7 | State-dependent nonlinear FEM semi-discrete ODE, implicit Euler residual, `AdjointSensitivity.coordJacobian` and Newton–Raphson step, 3rd-order tangent tensors via Fréchet differentiation under the integral sign, rectangular domain regularity helpers, full/partial mode symmetries, concrete nonsymmetry witnesses on `(0, 1)^2`, and affine-coefficient constant-tensor theorems |
| `Papers/arxiv_2204_03893/HeatTransfer.lean` | Section 6.2 | Experiment 2 nonlinear transient heat transfer on `(0, 0.2)^2` with piecewise-linear thermal conductivity (`piecewiseLinearCond`, `exp2Conductivity_spec`), Stefan–Boltzmann radiation and convection boundary flux (`radiationConvectionFlux`, positive semidefiniteness of `-B(u)`), Newton Jacobian theorems directly for `exp2Conductivity` in `< 200` and `> 200` regimes, and concrete instantiation at `u = 0` |
| `Papers/arxiv_2204_03893/TensorAssembly.lean` | Subsections 5.1–5.2, Sections 6.2, 7 | Global 3-tensor scatter-assembly, tensor-free/matrix-free mode-2 contraction, local mass and conductivity tensor pullbacks and polynomial quadrature exactness, loop-free `Q_M Λ` and `Q_C (Λ ⊙ W)` tensor assembly, state-dependent coefficient evaluation `S(u)`, contracted mass tensor matrix assembly, and exact end-to-end Newton tangent assembly on `(0, 1)^2` |
