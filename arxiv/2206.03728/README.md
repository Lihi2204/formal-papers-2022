# Formalization of `arXiv:2206.03728v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Exactly solvable quadratic differential equation systems through generalized inversion*
**Authors**: Ádám Bácsi and Albert Tihamér Kocsis
**Publication**: *Qualitative Theory of Dynamical Systems* 22, 37 (2023)
**arXiv**: `arXiv:2206.03728v1`
**Compiled Source**: `quadratic.tex` (lines 1–549, strictly preceding `\end{document}`)

## Source & Attribution

- **Title**: *Exactly solvable quadratic differential equation systems through generalized inversion*
- **Author(s)**: Ádám Bácsi, Albert Tihamér Kocsis
- **Copyright**: Copyright © 2022 Ádám Bácsi, Albert Tihamér Kocsis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03728 (`arXiv:2206.03728v1`); DOI: https://doi.org/10.1007/s12346-023-00738-7; Qual. Theory Dyn. Syst. 22, 37 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every compiled equation, complex-to-real splitting remark, algorithmic criterion, analytical solution formula, invariance argument, worked example, and figure geometry from Sections 1–6 of `quadratic.tex` (lines 1–549, strictly preceding `\end{document}`) is formalized in full generality over arbitrary finite coordinate types (`[Fintype ι]`, `[DecidableEq ι]`) inside `namespace Papers.arxiv_2206_03728` and instantiated on the concrete `1D`, `2D`, and `3D` systems:

- **Complex-to-real reduction (`quadratic.tex:121`, footnote)**: [ComplexReduction.lean](Papers/arxiv_2206_03728/ComplexReduction.lean) formalizes the real-and-imaginary splitting of complex quadratic systems $\dot{z}_i = z^T A_i z + v_i^T z$ into equivalent real quadratic systems on $\iota \oplus \iota \to \mathbb{R}$ preserving coefficient-matrix symmetry and solution trajectories.
- **Phase portrait and null-cone geometry (`Fig. 1` and `Fig. 2`)**: [Examples.lean](Papers/arxiv_2206_03728/Examples.lean) formalizes the null-line factorization and invariance together with the exact classification of all 4 fixed points shown as green dots in `Fig. 1` (`phase_portrait.eps`), and the double-cone decomposition, apex intersection, distinguished directions $\bm{\ell}_1, \bm{\ell}_3$, and trajectories of `Fig. 2` (`cones.eps`).
- **Compiled-source discrepancies and repairs**: Four compiled-source discrepancies—concerning real-eigenvector dyad completeness when $V^T$ is non-diagonalizable over $\mathbb{R}$ (Step 1), higher-degree nullspace drift when $M$ is singular and $M w \neq 0$ (Step 4), a deleted submatrix typo in Section 4's unnumbered Step 2 proportionality table (`\tilde{B}^1 = [1]` instead of `[4]`), and zero-submatrix / `b \neq 0` deductions in Section 5's unnumbered Step 2 proportionality table—are proved via counterexamples satisfying all standing paper hypotheses and paired with sharp repaired theorems in [Errata.lean](Papers/arxiv_2206_03728/Errata.lean) and documented under [Formalization Notes](#formalization-notes).

## Source-to-Module Mapping

| Manuscript section & labels | Module | Key Lean declarations (`Papers.arxiv_2206_03728.*`) |
| :--- | :--- | :--- |
| Sec. 1, Eq. (1) (`L95–107`) | [`Examples.lean`](Papers/arxiv_2206_03728/Examples.lean) | `ex1d_hasDerivAt_inv`, `ex1d_isBTransformLinearizable`, `ex1d_qdeSol_closedForm`, `ex1d_shift_eliminates_const_iff`, `ex1d_shift_ode_of_root`, `ex1d_shift_negative_witness` |
| Sec. 2, Eqs. (3)–(15) & `ker B` (`L114–213, 255`) | [`Transform.lean`](Papers/arxiv_2206_03728/Transform.lean) | `quadForm`, `nonNullQuadric`, `bTransform`, `quadForm_eq_zero_of_mulVec_eq_zero`, `not_mem_nonNullQuadric_of_mulVec_eq_zero`, `qdeField`, `ldeField`, `invBTransformField`, `quadKernel`, `delRowCol`, `hasDerivAt_bTransform_lde_eq_qde`, `hasDerivAt_bTransform_qde_eq_lde`, `conditions_of_invBTransformField_eq_qdeField` |
| Sec. 2 footnote (`L121`) | [`ComplexReduction.lean`](Papers/arxiv_2206_03728/ComplexReduction.lean) | `splitComplexVec`, `splitComplexMatRe`, `splitComplexMatIm`, `splitComplexA`, `splitComplexV`, `isSymm_splitComplexA`, `complexQdeField`, `splitComplexVec_complexQdeField`, `hasDerivAt_complexQde_iff_realQde`, `complexQde_1d_split_witness` |
| Sec. 2, Eq. (12) & Sec. 3 Step 1 (`L187–190, 220–228`) | [`Eigenmatrix.lean`](Papers/arxiv_2206_03728/Eigenmatrix.lean) | `isEigenmatrix`, `isSymmEigenmatrix`, `isEigenmatrix_iff_kroneckerSum`, `symmEigenmatrixSubspace`, `symmDyad`, `isSymmEigenmatrix_iff_mem_span_symmDyad`, `linearIndependent_symmDyad_basis`, `finrank_symmEigenmatrixSubspace_eq_card`, `card_symmPair_fin`, `card_symmPair_le_of_linearIndependent` |
| Sec. 3 Steps 1–4 (`L214–253`) | [`Algorithm.lean`](Papers/arxiv_2206_03728/Algorithm.lean) | `passesPropCond`, `passesColCond`, `isBTransformLinearizable`, `exists_propCoeff_iff`, `not_bTransformSolvable_of_no_step2`, `not_bTransformTrajectorySolvable_of_no_step2`, `algorithm_sound_vectorField`, `algorithm_sound_trajectory`, `algorithm_complete_of_trajectory_map`, `algo_iff_solvable_by_bTransform`, `particularSol`, `ldeSol`, `hasDerivAt_ldeSol` |
| Sec. 3, Eqs. (17)–(18) & null invariance (`L248–267`) | [`ExactSolution.lean`](Papers/arxiv_2206_03728/ExactSolution.lean) | `qdeNum`, `qdeDenom`, `qdeSol`, `qdeDenomNull`, `qdeSolNull`, `exp_transpose_mul_mul_exp_eq`, `quadForm_qdeNum`, `qdeSol_eq_bTransform_ldeSol`, `hasDerivAt_qdeSol`, `hasDerivAt_qdeSolNull`, `qdeSolNull_of_mulVec_eq_zero`, `eqOn_qdeSol_of_hasDerivAt`, `quadForm_eq_exp_integral_of_qde`, `quadForm_eq_zero_of_qde_on_null`, `mem_nonNullQuadric_of_qde` |
| Sec. 4, Eq. (19) & `Fig. 1` (`L271–418`) | [`Examples.lean`](Papers/arxiv_2206_03728/Examples.lean) | `ex2d_symmEigenmatrix_classification`, `ex2d_step2_delRowCol_table`, `ex2d_step3_rhs_table`, `ex2d_classification`, `ex2d_lde_and_nullLines`, `ex2d_nullLines_invariant`, `ex2d_fixedPoints_iff`, `ex2d_fixedPoints_geometry`, `ex2d_trajectories` |
| Sec. 5, Eq. (23) & `Fig. 2` (`L420–533`) | [`Examples.lean`](Papers/arxiv_2206_03728/Examples.lean) | `ex3d_eigenmatrices`, `ex3d_symmEigenmatrix_classification`, `ex3d_step2_rejections`, `ex3d_passesPropCond_p4_iff`, `ex3d_passesColCond_p4_iff`, `ex3d_classification`, `ex3d_lde_and_particularSol`, `ex3d_nullCone_and_directions`, `ex3d_nullCone_geometry`, `ex3d_qdeSol_offCone_witness`, `ex3d_qdeSolNull_onCone_witness` |
| Compiled-source statement discrepancies (`L224–491`) | [`Errata.lean`](Papers/arxiv_2206_03728/Errata.lean) | `erratum1_rotation_not_in_real_dyad_span`, `erratum1_jordan3_not_in_dyad_span`, `erratum1_repaired_characterization`, `erratum2_singular_M_quadratic_particularSol`, `erratum2_repaired_particularSol`, `erratum3_table1_p11_delRowCol`, `erratum4_p11_fails_step2_at_first_index`, `erratum4_p12_fails_step2_at_first_two_indices`, `erratum4_p13_fails_step2_at_first_index`, `erratum4_p4_step2_requires_nonzero` |

All seven submodules are re-exported by [`Papers/arxiv_2206_03728.lean`](Papers/arxiv_2206_03728/).

## Formalization Design Highlights

- **Canonical finite-dimensional real and complex matrix infrastructure**: Quadratic forms $x^T B x$, non-null quadrics $\{x \mid x^T B x \neq 0\}$, coefficient matrices, complex real-imaginary block splitting (`Matrix.fromBlocks`), Kronecker-sum vectorizations (`Matrix.kroneckerSum`), deleted principal submatrices `delRowCol` via `finSuccAboveEquiv`, matrix exponentials (`NormedSpace.exp`), and interval integrals (`intervalIntegral`) are modeled directly over Mathlib, TauCeti, and PaperLib carriers.
- **Uniform direct ODE verification on and off the null quadric**: Rather than proving QDE satisfaction only off $\{x \mid x^T B x = 0\}$ via `bTransform B`, `ExactSolution.hasDerivAt_qdeSol` differentiates `qdeNum` and `qdeDenom` directly through `quadForm_qdeNum` and `exp_transpose_mul_mul_exp_eq`, covering both `x₀ ∈ nonNullQuadric B` (`qdeSol`), `quadForm B x₀ = 0` (`qdeSolNull`), and global linear flow inside `ker B` (`qdeSolNull_of_mulVec_eq_zero`).
- **Integrating-factor null hypersurface invariance**: Along any QDE solution on an order-connected domain $J$, `ExactSolution.hasDerivWithinAt_quadForm_of_qde` establishes $\dot{b}(t) = (\lambda - 2 w^T B x(t)) b(t)$ for $b(t) = x(t)^T B x(t)$, and `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` yields exact exponential persistence of both `b = 0` and `b ≠ 0`.
- **Uniqueness across the worked examples**: `ex2d_classification` and `ex3d_classification` prove that up to nonzero rescaling `(c • B, c⁻¹ • w)`, the Step 1–3 linearizable solutions found in Sections 4 and 5 are the unique nonzero $B$-transformations reducing each QDE to an LDE.

## Formalization Notes

Each note below records a compiled-source discrepancy in `quadratic.tex` (lines 1–549, `arXiv:2206.03728v1`) under the paper's standing assumptions (`\mathbf{A}_i` symmetric, `\mathbf{B}` symmetric and nonzero), together with a Lean counterexample and sharp repaired formulation in [`Errata.lean`](Papers/arxiv_2206_03728/Errata.lean) inside `namespace Papers.arxiv_2206_03728`. Because the general theory and worked examples in [`Eigenmatrix.lean`](Papers/arxiv_2206_03728/Eigenmatrix.lean), [`Algorithm.lean`](Papers/arxiv_2206_03728/Algorithm.lean), [`ExactSolution.lean`](Papers/arxiv_2206_03728/ExactSolution.lean), and [`Examples.lean`](Papers/arxiv_2206_03728/Examples.lean) use the repaired formulations directly, all main theorems of the manuscript hold unconditionally under standard Lean axioms.

1. **Section 3, Step 1 (`quadratic.tex:224–228, 233`, `arXiv:2206.03728v1`) — Real-eigenvector dyad completeness and `s_1 + s_n` subscript**:
   - **Compiled text**: Line 224 proposes computing all symmetric eigenmatrices from right eigenvectors $\mathbf{V}^T \mathbf{r}_j = s_j \mathbf{r}_j$ ($1 \le j \le N$) via symmetric dyads $\mathbf{P}_{jm} = (\mathbf{r}_j \circ \mathbf{r}_m^T + \mathbf{r}_m \circ \mathbf{r}_j^T)/2$ (also writing $s_1 + s_n$ instead of $s_1 + s_N$ at line 224 and stating the total number of symmetric eigenmatrices is $N(N+1)/2$), and line 233 states that if Step 2 cannot be satisfied for any eigenmatrix obtained this way then the QDE is not solvable by $B$-transformation.
   - **Mathematical discrepancy**: Over $\mathbb{R}$, symmetric dyads built from real right eigenvectors of $\mathbf{V}^T$ need not span $\ker((\mathbf{V}^T \oplus \mathbf{V}^T) - \lambda \mathbf{I}) \cap \mathrm{Sym}_n(\mathbb{R})$ when $\mathbf{V}^T$ has no real eigenvectors or when $\mathbf{V}^T$ is defective (where the symmetric eigenmatrix space can also have dimension strictly exceeding $N(N+1)/2$, and $s_n$ is undefined when $N < n$). Consequently, genuine $B$-transform-linearizable quadratic systems can have their transformation matrix $\mathbf{B}$ outside the span of real-eigenvector dyads.
   - **Counterexamples**:
     - `Papers.arxiv_2206_03728.erratum1_rotation_not_in_real_dyad_span`: For $\mathbf{V} = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$, $\mathbf{B} = \mathbf{I}_2$, $\mathbf{w} = (1, 0)^T$, $\lambda = 0$, and $\mathbf{A}_i = \mathrm{quadKernel}(\mathbf{B}, \mathbf{w}, i)$, every $\mathbf{A}_i$ is symmetric, $\mathbf{B}$ is symmetric and nonzero, `isBTransformLinearizable A v B w 0` holds, and `bTransform B` maps QDE trajectories to LDE trajectories via `algo_iff_solvable_by_bTransform`, even though $\mathbf{V}^T$ has no nonzero real eigenvectors and $\mathbf{B}$ lies outside the span of real-eigenvector dyads.
     - `Papers.arxiv_2206_03728.erratum1_jordan3_not_in_dyad_span`: For the $3 \times 3$ defective nilpotent Jordan block $\mathbf{V} = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{bmatrix}$, $\mathbf{V}^T$ has the nonzero real eigenvector $(0, 0, 1)^T$, yet $\mathbf{B} = \begin{bmatrix} 0 & 0 & 1 \\ 0 & -1 & 0 \\ 1 & 0 & 0 \end{bmatrix}$, $\mathbf{w} = (1, 0, 0)^T$, $\lambda = 0$, and $\mathbf{A}_i = \mathrm{quadKernel}(\mathbf{B}, \mathbf{w}, i)$ satisfy every standing hypothesis and `isBTransformLinearizable A v B w 0` while $\mathbf{B}$ lies outside the span of symmetric dyads of real eigenvectors of $\mathbf{V}^T$.
   - **Repaired statement (`Papers.arxiv_2206_03728.erratum1_repaired_characterization`)**: Characterizes symmetric eigenmatrices unconditionally via symmetry and the Kronecker-sum eigenvector equation `Matrix.kroneckerSum Vᵀ Vᵀ *ᵥ B.vec = lam • B.vec` (`Papers.arxiv_2206_03728.isSymmEigenmatrix_iff_kroneckerSum`), retains the dyadic span characterization `Papers.arxiv_2206_03728.isSymmEigenmatrix_iff_mem_span_symmDyad` under the explicit assumption that $\mathbf{V}^T$ admits a real eigenbasis, and establishes trajectory-level equivalence via `Papers.arxiv_2206_03728.algo_iff_solvable_by_bTransform`.

2. **Section 3, Step 4 (`quadratic.tex:247`, `arXiv:2206.03728v1`) — Singular `\mathbf{M}` particular solution in `\ker(\mathbf{M})`**:
   - **Compiled text**: Line 247 states that when $\mathbf{M}$ is not invertible, *"the function $\mathbf{y}_p(t)$ has linear time-dependence in the nullspace of $\mathbf{M}$."*
   - **Mathematical discrepancy**: Linear time-dependence $\mathbf{y}_p(t) = t \mathbf{w}$ holds when $\mathbf{M}\mathbf{w} = \mathbf{0}$, whereas for defective singular $\mathbf{M}$ with $\mathbf{M}\mathbf{w} \neq \mathbf{0}$ ($\mathbf{w} \notin \mathrm{range}(\mathbf{M})$), Jordan chains at eigenvalue $0$ generate quadratic or higher-degree polynomial time-dependence along $\ker(\mathbf{M})$.
   - **Counterexample (`Papers.arxiv_2206_03728.erratum2_singular_M_quadratic_particularSol`)**: Taking $\mathbf{M} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$, $\mathbf{B} = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$, $\mathbf{w} = (0, 1)^T$, $\lambda = 0$, and $\mathbf{A}_i = \mathrm{quadKernel}(\mathbf{B}, \mathbf{w}, i)$, all standing assumptions and `isBTransformLinearizable A v B w 0` hold, $\det(\mathbf{M}) = 0$, $(1, 0)^T \in \ker(\mathbf{M})$, $e^{t\mathbf{M}} = \begin{bmatrix} 1 & t \\ 0 & 1 \end{bmatrix}$, and $\mathbf{y}_p(t) = (t^2 / 2, t)^T$, whose coordinate along $(1, 0)^T \in \ker(\mathbf{M})$ is quadratic ($t^2 / 2$) rather than affine in $t$.
   - **Repaired statement (`Papers.arxiv_2206_03728.erratum2_repaired_particularSol`)**: Characterizes $\mathbf{y}_p(t) = \int_0^t e^{s\mathbf{M}} \mathbf{w}\,ds$ universally via `Papers.arxiv_2206_03728.hasDerivAt_particularSol` and `Papers.arxiv_2206_03728.particularSol_zero`, and proves linear time-dependence $\mathbf{y}_p(t) = t \mathbf{w}$ (`Papers.arxiv_2206_03728.particularSol_of_mulVec_eq_zero`) under the hypothesis $\mathbf{M}\mathbf{w} = \mathbf{0}$.

3. **Section 4, Step 2 proportionality table (`quadratic.tex:319`, `arXiv:2206.03728v1`) — Deleted submatrix `\tilde{\mathbf{B}}^1` for `\mathbf{P}_{11}`**:
   - **Compiled text**: In the unnumbered Step 2 proportionality table of Section 4, the row $\mathbf{B} = \mathbf{P}_{11} = \begin{bmatrix} 4 & -4 \\ -4 & 4 \end{bmatrix}$ prints $\tilde{\mathbf{B}}^1 = [1] \to w_1 = 0$.
   - **Mathematical discrepancy**: Deleting row $1$ and column $1$ from $\mathbf{P}_{11}$ yields $[4]$ rather than $[1]$ (the inferred coefficient $w_1 = 0$ from $\tilde{\mathbf{A}}_1^1 = [0] = w_1 [4]$ and the subsequent Step 3 rejection of $\mathbf{P}_{11}$ remain unchanged).
   - **Lean verification (`Papers.arxiv_2206_03728.erratum3_table1_p11_delRowCol`)**: Proves `delRowCol errata2dP11 0 ≠ (1 : ℝ) • 1` and `delRowCol errata2dP11 0 = (4 : ℝ) • 1`, alongside `passesPropCond errata2dA errata2dP11 ![0, 1 / 4]`.

4. **Section 5, Step 2 proportionality table (`quadratic.tex:469, 477–478, 486, 491`, `arXiv:2206.03728v1`) — Zero-submatrix deductions, omitted `\mathbf{P}_{13}`, and Step 2 condition `b \neq 0`**:
   - **Compiled text**:
     1. For $\mathbf{P}_{11}$ (`quadratic.tex:469`), Section 5's unnumbered Step 2 proportionality table records $\tilde{\mathbf{B}}^1 = \begin{bmatrix} 0 & 0 \\ 0 & 0 \end{bmatrix} \to w_1 = 0$ before rejecting at $i = 2$.
     2. For $\mathbf{P}_{12}$ (`quadratic.tex:477–478`), the table records $\tilde{\mathbf{B}}^1 = \mathbf{0} \to w_1 = 0$ and $\tilde{\mathbf{B}}^2 = \mathbf{0} \to w_2 = 0$ before rejecting at $i = 3$.
     3. In the degenerate $\lambda = 4$ subspace $\mathrm{span}\{\mathbf{P}_{22}, \mathbf{P}_{13}\}$, the table includes $\mathbf{P}_4 = \mathbf{P}_{22} + b\,\mathbf{P}_{13}$ while omitting the standalone basis generator $\mathbf{P}_{13}$.
     4. For $\mathbf{P}_4 = \mathbf{P}_{22} + b\,\mathbf{P}_{13}$, line 486 writes $w_2 = 2 / b$ and line 491 states *"Note that only $\mathbf{P}_4$ obeys the proportionality check but no restriction on $b$ has been obtained."*
   - **Mathematical discrepancy**:
     1. Since $\tilde{\mathbf{A}}_1^1 = \begin{bmatrix} 7 & 0 \\ 0 & 0 \end{bmatrix} \neq \mathbf{0}$ and $\tilde{\mathbf{A}}_2^2 = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix} \neq \mathbf{0}$, Eq. (14) cannot hold with zero submatrices $\tilde{\mathbf{B}}^i = \mathbf{0}$; both $\mathbf{P}_{11}$ and $\mathbf{P}_{12}$ (as well as $\mathbf{P}_{13}$) already fail Step 2 at $i = 1$ (and $\mathbf{P}_{12}$ also fails at $i = 2$).
     2. For $\mathbf{P}_4(b)$, substituting $b = 0$ ($\mathbf{P}_4(0) = \mathbf{P}_{22}$) gives $\tilde{\mathbf{B}}^2 = \mathbf{0} \neq w_2^{-1} \tilde{\mathbf{A}}_2^2$, so Step 2 already enforces $b \neq 0$.
   - **Lean verification**:
     - `Papers.arxiv_2206_03728.erratum4_p11_fails_step2_at_first_index`
     - `Papers.arxiv_2206_03728.erratum4_p12_fails_step2_at_first_two_indices`
     - `Papers.arxiv_2206_03728.erratum4_p13_fails_step2_at_first_index`
     - `Papers.arxiv_2206_03728.erratum4_p4_step2_requires_nonzero` (proving `(∃ w, passesPropCond errata3dA (errata3dP4 b) w) ↔ b ≠ 0` and `passesPropCond errata3dA (errata3dP4 b) w ↔ b ≠ 0 ∧ w = ![7, 2 / b, -1]`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2206_03728
```
