# On the Banded Toeplitz Structured Distance to Symmetric Positive Semidefiniteness (`arXiv:2204.05812`)

Lean 4 formalization of Silvia Noschese and Lothar Reichel, *"On the banded Toeplitz structured distance to symmetric positive semidefiniteness"*, `arXiv:2204.05812v1`, *The Electronic Journal of Linear Algebra* 38 (2022), pp. 260–273.

## Formalization Notes

### Zero-Diagonal Spectral Obstruction at `n = 2`

- **Source location**: `arXiv:2204.05812v1`, Section 4, Subsection 4.1.
- **Source statement**: For a real tridiagonal Toeplitz matrix $T_{(1)} = (n; 1; \sigma_1, 0, \tau_1)$ with vanishing main diagonal, the text states that Higham's closest symmetric positive semidefinite matrix to $T_{1,(1)}^*$ has the same $(n-1)/2$ (or $n/2$, if $n$ is even) positive eigenvalues as $T_{1,(1)}^*$ while the remaining eigenvalues vanish, and asserts: *"A matrix with such a spectrum cannot be a tridiagonal Toeplitz matrix; see, e.g., [NPR13]."*
- **Note**: Even under the paper's bandwidth condition $k \le \lfloor n/2 \rfloor$ (giving $n \ge 2$ for $k = 1$) and nondegeneracy $\sigma_1 + \tau_1 \neq 0$, this spectral obstruction does not hold at order $n = 2$.
  - For $n = 2$, $T_{1,(1)}^*$ has eigenvalues $\pm |\sigma_1 + \tau_1|/2$, so Higham's nearest symmetric positive semidefinite matrix $(T_{1,(1)}^*)_+$ has eigenvalues $|\sigma_1 + \tau_1|/2$ and $0$. Because $0$ occurs with multiplicity $1$ (rather than $\ge 2$ as when $n \ge 3$), the spectrum $\{|\sigma_1 + \tau_1|/2, 0\}$ is simple and is attained by a symmetric $2 \times 2$ tridiagonal Toeplitz matrix; explicitly,
    $$(2; 1; s, 0, s)_+ = (2; 1; s/2, |s|/2, s/2)$$
    for every $s \in \mathbb{R}$.
- **Lean counterexample (`n = 2`, nondegenerate `σ₁ + τ₁ ≠ 0`)**:
  - `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart_counterexample` (`Papers/arxiv_2204_05812/Tridiagonal.lean`) proves for $T = (2; 1; 1, 0, 1)$ (which satisfies $k = 1 \le \lfloor 2/2 \rfloor$ and $\sigma_1 + \tau_1 = 2 \neq 0$) that $T_{1,(1)}^* = T$ has $n/2 = 1$ positive eigenvalue ($+1$) and $1$ negative eigenvalue ($-1$), yet Higham's nearest PSD matrix $T_+ = (2; 1; 1/2, 1/2, 1/2)$ belongs to `Matrix.bandedToeplitzPsdSet 2 1` and its sorted spectrum matches `(isHermitian_tridiagToeplitz_symm 2 (1 / 2) (1 / 2)).eigenvalues₀`.
  - The general $2 \times 2$ identity is formalized in `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart`.
- **Amended statement (`3 ≤ n` and nondegenerate `σ₁ + τ₁ ≠ 0`)**:
  - `Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_obstruction` (`Papers/arxiv_2204_05812/Tridiagonal.lean`, backed by `Matrix.not_exists_tridiagToeplitz_eigenvalues₀_eq_posSemidefPart_zero_diag` in `PaperLib/Analysis/Toeplitz/Tridiagonal.lean`) proves that for all $n \ge 3$ with $\sigma_1 + \tau_1 \neq 0$, no symmetric tridiagonal Toeplitz matrix has the same sorted eigenvalues as $(T_{1,(1)}^*)_+$. Downstream numbered statements (Proposition 4.1, Corollary 4.2, Theorem 4.3) are unaffected.

## Source & Attribution

- **Title**: On the banded Toeplitz structured distance to symmetric positive semidefiniteness
- **Authors**: Silvia Noschese, Lothar Reichel
- **Copyright**: Copyright © 2022 Silvia Noschese and Lothar Reichel (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2204.05812](https://arxiv.org/abs/2204.05812) (`arXiv:2204.05812v1`), published in *The Electronic Journal of Linear Algebra* 38 (2022), pp. 260–273, DOI [10.13001/ela.2022.6571](https://doi.org/10.13001/ela.2022.6571)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2204_05812.lean`, `Papers/arxiv_2204_05812/*.lean`, and the supporting reusable Toeplitz and finite-difference modules in `PaperLib/Analysis/Toeplitz*` and `PaperLib/NumericalAnalysis/FiniteDifference/*`) and accompanying documentation (`README.md`) are an AI-generated work adapted from the source preprint/article, with mathematical statements and proofs translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, theorems, propositions, corollaries, remarks, and explicit numerical examples in Sections 1–5 of `arXiv:2204.05812v1` (Section 6 consists of three concluding prose sentences with no formal theorems, and commented-out draft text in the LaTeX source is excluded). The informal operation-count remarks (`O(k)` flops in Theorem 3.3 and `O(1)` flops in Theorem 4.4) describe the computational cost of evaluating the closed-form bounds, whose inequalities are formalized in full.
- **Boundary condition documented in `## Formalization Notes`**: The zero-diagonal spectral obstruction in Subsection 4.1 omits the `n = 2` case (as well as the trivial `σ₁ + τ₁ = 0` degeneracy). The amended theorem `Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_obstruction` proves the obstruction for all `3 ≤ n` with `σ₁ + τ₁ ≠ 0`, while `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart_counterexample` exhibits the explicit `n = 2` exception.

## Module Structure & Source Mapping

### Supporting General Theory

- `PaperLib.Analysis.Toeplitz` (`Basic`, `Normal`, `PosSemidef`, `Symbol`, `Tridiagonal`): Toeplitz and `(2k + 1)`-banded matrix predicates and constructors (`Matrix.IsToeplitz`, `Matrix.IsBanded`, `Matrix.bandedToeplitz`), Frobenius projections (`Matrix.toeplitzProj`, `Matrix.bandedToeplitzProj`), Noschese–Reichel normality classification and distance (`Matrix.bandedToeplitzNormalSet`, `Matrix.bandedToeplitzNormalDist`), Higham's PSD distance (`Matrix.psdDist`) and banded Toeplitz PSD cone (`Matrix.bandedToeplitzPsdSet`, `Matrix.bandedToeplitzPsdDist`, `Matrix.bandedToeplitzPsdProj`), trigonometric symbol criteria and Szegő equidistribution, and DST-I spectral theory for tridiagonal Toeplitz matrices.
- `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian` and `PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian`: DST-I and DCT-II diagonalizations, definiteness, and kernel characterizations of 1D finite-difference Laplacians.

### Paper Formalization (`Papers/arxiv_2204_05812/`)

- `Papers.arxiv_2204_05812` (`Papers/arxiv_2204_05812.lean`): Top-level umbrella module re-exporting all sections of the paper.
- `Papers.arxiv_2204_05812.Normality` (`Normality.lean`):
  - **Section 1**: Unstructured Frobenius PSD distance perturbation formula and attainment (Eq. (2)), spectral formula (Eq. (3)), symmetric polar factor and Higham's nearest PSD matrix optimality/uniqueness, explicit `3 × 3` witness whose polar factor and Higham PSD projection fail to be Toeplitz or tridiagonal; separately, Example 1 of an SPD matrix with indefinite Toeplitz projection.
  - **Section 2**: Characterization of normal `(2k + 1)`-banded Toeplitz matrices for `k ≤ ⌊n / 2⌋` (Theorem 2.1), projections and squared normality distance controlled by the correlation sum in Eq. (4), shift-invariance remark, and tridiagonal specialization (Corollary 2.2).
- `Papers.arxiv_2204_05812.BandedBounds` (`BandedBounds.lean`):
  - **Section 3**: Banded Toeplitz unstructured PSD distance (Eq. (5)), best symmetric/skew-symmetric Frobenius approximations, unique existence of `T_{(k)}^+`, Szegő equidistribution and symbol positivity / isolated-zeros definiteness (Proposition 3.1 and Remark 1), cheap diagonal shift `γ` (Eq. (6)), Bhatia spectral distance bound (Proposition 3.2, Eq. (7)), scalar diagonal remarks (Remark 2), general lower/upper bounds and nonpositive-spectrum collapse (Eq. (8)), Theorem 3.3, and Example 2 pentadiagonal crossover at `n = 100`.
- `Papers.arxiv_2204_05812.Tridiagonal` (`Tridiagonal.lean`):
  - **Section 4**: Complex characteristic polynomial and real symmetric eigenvalues of `T_{1,(1)}^*`; Subsection 4.1 (`δ = 0`) spectral symmetry, zero-diagonal spectral obstruction for `3 ≤ n` and `n = 2` witness, Proposition 4.1, Corollary 4.2 (Eq. (9)) and sharpness inequality (Eq. (10)), and Theorem 4.3 (Eq. (11)); Subsection 4.2 (`δ ≠ 0`) spectral-radius shift (Eq. (14)) and Theorem 4.4.
- `Papers.arxiv_2204_05812.TridiagonalExamples` (`TridiagonalExamples.lean`):
  - **Section 4 Worked Examples**: Example 3 (Eqs. (12)–(13)) on the downshift matrix (including its circulant Toeplitz normal distance `(n - 1) / n`, `δ_F^+ = √(3(n - 1) / 4)`, and shifted PSD matrix `T̃_{(1)}^+`), and Example 4 comparing the general banded and tridiagonal bounds at `n = 15` (`p ∈ [0.02, 0.05]`, `p = 0.03`).
- `Papers.arxiv_2204_05812.Preconditioning` (`Preconditioning.lean`):
  - **Section 5**: Scaled 1D finite-difference Neumann Laplacian (Eq. (16)), identification with `(n + 1)² • neumannLaplacian1D n`, positive definiteness of the tridiagonal Toeplitz preconditioner `(n; 1; -1, 2, -1)`, singularity (`det = 0`) and constant kernel of the Neumann matrix, consistency characterization `∑ j, b j = 0`, and unique zero-sum solution theorem.

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2204_05812
```
