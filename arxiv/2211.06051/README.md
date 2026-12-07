# Gradients of Quotients and Eigenvalue Problems (`arXiv:2211.06051`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marko Huhtanen and Olavi Nevanlinna, *"Gradients of Quotients and
Eigenvalue Problems"* (`arXiv:2211.06051`, BIT Numerical Mathematics, 2025).

All definitions, theorems, corollaries, algorithmic properties, examples, and errata
resolutions are formalized in `namespace Papers.arxiv_2211_06051` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℂ (Fin n)`, `Matrix (Fin n) (Fin n) ℂ`,
`TauCeti.conjWirtingerDeriv`, `OnePoint ℂ`, `ContinuousMap.circleDegree`, and
`Asymptotics.IsBigO`). Every theorem is proved with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Four localized mathematical discrepancies in the compiled source (`folded.tex`) were identified,
formally disproved by counterexamples, and sharply repaired; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Gradients of Quotients and Eigenvalue Problems*
- **Author(s)**: Marko Huhtanen, Olavi Nevanlinna
- **Copyright**: Copyright © 2025 Marko Huhtanen, Olavi Nevanlinna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06051 (`arXiv:2211.06051v1`); DOI: https://doi.org/10.1007/s10543-025-01064-x; BIT Numerical Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2211_06051.lean`](Papers/arxiv_2211_06051/) — Umbrella re-exporting all six
  modules below.
- [`Defs.lean`](Papers/arxiv_2211_06051/Defs.lean) — Complex inner product `cInner`, Wirtinger conjugate co-gradient
  `conjCoGrad` (built on `TauCeti.conjWirtingerDeriv`) with calculus rules (`conjCoGrad_div`,
  quadratic and linear form co-gradients), linear matrix pencil definitions (`IsNonsingularPencil`,
  `IsHermitianPencil`, `pencilSpectrum`, `rayleighQuotient`, `optimalQuotient`,
  `optimalQuotientSq`), homogeneous and gradient nonlinear eigenvalue problems (`IsHomogeneous`,
  `IsGradientEigenvalueProblem`, `finiteSpectrum`, `unitSphereSpectrum`, `extendedSpectrum`,
  `unitSphereExtendedSpectrum`), matrix $p$-Laplacian operators (`pLaplacianA`, `pLaplacianB`,
  `genPLaplacianA`), and Cauchy–Schwarz and nonlinear optimal quotients (`cauchySchwarzQuotient`,
  `nonlinearOptimalQuotient`).
- [`HermitianFolding.lean`](Papers/arxiv_2211_06051/HermitianFolding.lean) — Section 2: simultaneous diagonalization of
  nonsingular Hermitian pencils (`exists_unitary_invertible_diag_of_isHermitianPencil`), Rayleigh
  and squared optimal quotient co-gradients (`conjCoGrad_rayleighQuotient_hermitian`,
  `conjCoGrad_optimalQuotientSq`), generalized spectrum folding (Theorem 2.2:
  `folded_spectrum_forward`, `folded_spectrum_backward`, `folded_spectrum_iff`), Hermitian square
  roots of definite Hermitian pencils (Corollary 2.3: `exists_hermitian_square_root`), spectral
  distance bound (Theorem 2.4: `dist_pencilSpectrum_sq_le`, `dist_pencilSpectrum_sq_le_oq`),
  Algorithm 1 steepest-descent co-gradient and subspace monotonicity (`folded_shift_conjCoGrad`,
  `subspace_min_optimalQuotientSq_mono`), and Examples 1–3 (`example1_lanczos_subspace`,
  `example2_fem_saddle_point_hermitian`, `example3_quadratic_pencil_linearization`,
  `example3_quadratic_pencil_hermitian_iff`).
- [`HomogeneousGradient.lean`](Papers/arxiv_2211_06051/HomogeneousGradient.lean) — Section 3 (Part 1): scaling and
  unit-sphere reduction (`homogeneous_eigenvector_scale`, `homogeneous_unit_sphere_reduction`,
  `finiteSpectrum_eq_unitSphereSpectrum_of_eq_deg`), closedness and `OnePoint ℂ` compactness
  (Theorem 3.2: `isClosed_unitSphereSpectrum`, `isCompact_unitSphereExtendedSpectrum`,
  `isCompact_extendedSpectrum_of_eq_deg`, `isCompact_finiteSpectrum_of_eq_deg_of_B_ne_zero`, plus
  Erratum 1 counterexamples `erratum_thm3_1_not_closed_ne_deg` and
  `erratum_thm3_1_unbounded_eq_deg`), homogenization (`homogenize_eq_deg`), equal-degree gradient
  spectrum non-emptiness (Corollary 3.3: `cor3_2_gradient_nonempty_spectrum`), complex Euler
  homogeneous function theorem and quotient recovery (Theorem 3.4:
  `euler_identity_of_homogeneous_conjCoGrad`, `thm3_3_quotient_recovery`), real spectrum criterion
  and indefinite Hermitian complex-eigenvalue example (Corollary 3.5:
  `cor3_4_real_spectrum_and_containment`, `cor3_4_complex_eigenvalue_of_vanishing_g`), and
  Examples 4–7 (`example4_linear_system_homogenized`, `example5_hermitian_linear_system`,
  `example6_gross_pitaevskii`, `example7_r_linear_empty_spectrum`).
- [`PLaplacian.lean`](Papers/arxiv_2211_06051/PLaplacian.lean) — Section 3 (Part 2): differentiability and conjugate
  co-gradients of $\|z\|_p^p$ and $\|M z\|_p^p$, matrix $p$-Laplacian variational characterization
  and attainment of extreme eigenvalues (Theorem 3.6: `pLaplacian_isHomogeneous`,
  `pLaplacian_isGradientEigenvalueProblem`, `pLaplacian_quotient_eq`,
  `pLaplacian_eigenvalue_eq_quotient`, `pLaplacian_critical_iff`, `pLaplacian_max_min_eigenvalues`),
  dual-vector deflation dichotomy (`pLaplacian_deflation_dichotomy`,
  `pLaplacian_deflation_exists_extrema`), $\mathbb{C}$-multiplicative rescaling
  (`genPLaplacian_cMultiplicative`), and generalized $p$-Laplacian spectral properties (Theorem
  3.7: `genPLaplacian_real_nonneg_of_adjoint`, sharp $p \ge 2$ boundedness
  `genPLaplacian_bounded_of_two_le`, trial-quotient co-gradient
  `genPLaplacian_trial_quotient_conjCoGrad`, and Erratum 2 counterexample
  `erratum_thm3_6_unbounded_lt_two`).
- [`PLaplacianDimTwo.lean`](Papers/arxiv_2211_06051/PLaplacianDimTwo.lean) — Section 3 (Part 3): non-emptiness of the
  two-dimensional generalized matrix $p$-Laplacian spectrum for all $p \ge 2$ via topological
  circle degree (`genPLaplacian_dimTwo_nonempty_spectrum`, Corollary 3.8), unitary diagonal
  congruence (`cor3_7_diagonal_unitary_transform`, `cor3_7_diag_one_alpha_elimEq`), and Erratum 3
  singular-$M_2$ counterexamples (`erratum_cor3_7_domain_empty_lt_two`,
  `erratum_cor3_7_p_eq_two_singular_M₂`).
- [`CauchySchwarz.lean`](Papers/arxiv_2211_06051/CauchySchwarz.lean) — Section 4: Cauchy–Schwarz quotient bounds and
  attainment characterization (`cauchySchwarzQuotient_nonneg`, `cauchySchwarzQuotient_le_one`,
  `cauchySchwarzQuotient_eq_one_iff`), linear system attainment and Erratum 4 counterexample
  (Example 8: `example8_linear_system_cs_attains_one_iff`,
  `example8_isUnit_iff_forall_cs_attains_one`, `erratum_example8_singular_attains_one`), vanishing
  quotient for skew-symmetric antilinear operators (`example_paha_cs_zero_of_M_eq_zero`), linear
  Cauchy–Schwarz co-gradient and Hermitian reformulation Eq. (40) (Example 9:
  `example9_linear_cs_conjCoGrad`, `example9_eigenvector_satisfies_cs_gradient_eq`,
  `example9_standard_slor_eq`), optimal simultaneous direction derivation
  (`optimal_direction_max_and_quotient`), and $O(\epsilon)$ perturbation estimate for the nonlinear
  optimal quotient (Theorem 4.2: `nonlinearOptimalQuotient_eq_of_eigenvector`,
  `nonlinearOptimalQuotient_isBigO`, `nonlinearOptimalQuotient_isBigO_of_differentiableAt`).

## Verification

Build and check the full paper umbrella with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_06051
lake exe axioms --module Papers.arxiv_2211_06051
```

## Formalization Notes

Source: Marko Huhtanen and Olavi Nevanlinna, *"Gradients of Quotients and Eigenvalue Problems"*,
`arXiv:2211.06051v1`, BIT Numerical Mathematics (2025), DOI `10.1007/s10543-025-01064-x`,
compiled source `folded.tex`.

The following four mathematical discrepancies in the compiled source text were identified during
formalization. Each is accompanied by a formally verified counterexample and a sharp repaired
theorem in `namespace Papers.arxiv_2211_06051`.

---

### 1. Theorem 3.2 (`folded.tex:540-562`, `arXiv:2211.06051v1`)

### Discrepancies
1. **Scaling exponent in the proof (`folded.tex:549`)**: For a $(k, l)$-homogeneous problem
   $A(z, \bar{z}) = \lambda B(z, \bar{z})$, scaling an eigenvector $z \mapsto r z$ ($r > 0$) gives
   $r^k A(z) = \lambda r^l B(z)$, so $A(rz) = (r^{k-l} \lambda) B(rz)$. The proof writes $r^{l-k}$
   in place of $r^{k-l}$.
2. **Closedness in $\mathbb{C}$ when $k \neq l$ (`folded.tex:544`)**: The finite spectrum in
   $\mathbb{C}$ need not be closed when $k \neq l$. Take $n = 1$, $A(z) = \|z\| z$ ($k = 2$), and
   $B(z) = z$ ($l = 1$). Both $A$ and $B$ are continuous with no common nonzero zero, yet the
   finite spectrum is $(0, \infty) \subset \mathbb{C}$, which omits its limit point $0$.
3. **Boundedness in $\mathbb{C}$ when $k = l$ (`folded.tex:544,561`)**: When $k = l$ and $B$
   vanishes on some nonzero vector (so $\infty$ is an eigenvalue), the finite spectrum in
   $\mathbb{C}$ need not be bounded. Take $n = 2$, $A(z) = \|z\|^2 z$, and $B(z) = |z_1|^2 z$
   ($k = l = 3$). Both are continuous with $A(z) \neq 0$ for all $z \neq 0$, yet the finite
   spectrum contains $[1, \infty)$ via $z(t) = (t, \sqrt{1 - t^2})^T$ for $t \in (0, 1]$.

### Formalized Counterexamples and Repairs
- Scaling law: `Papers.arxiv_2211_06051.homogeneous_eigenvector_scale` (exponent $r^{k-l}$).
- Counterexamples: `Papers.arxiv_2211_06051.erratum_thm3_1_not_closed_ne_deg` ($k \neq l$
  non-closed finite spectrum) and `Papers.arxiv_2211_06051.erratum_thm3_1_unbounded_eq_deg`
  ($k = l$ unbounded finite spectrum).
- Sharp repairs: the unit-sphere finite spectrum is always closed in $\mathbb{C}$
  (`isClosed_unitSphereSpectrum`); the unit-sphere extended spectrum in $\mathbb{C} \cup \{\infty\}$
  (`OnePoint ℂ`) is compact (`isCompact_unitSphereExtendedSpectrum`); for $k = l$, the extended
  spectrum is compact in `OnePoint ℂ` (`isCompact_extendedSpectrum_of_eq_deg`), and the finite
  spectrum is compact in $\mathbb{C}$ whenever $B(z) \neq 0$ for all $z \neq 0$
  (`isCompact_finiteSpectrum_of_eq_deg_of_B_ne_zero`).

---

### 2. Theorem 3.7 (`folded.tex:885-892`, `arXiv:2211.06051v1`)

### Discrepancy
Theorem 3.7 claims that for $M_3 = M_1^* = M$ and $1 < p < \infty$, all eigenvalues of the
generalized matrix $p$-Laplacian problem $M^*(|M_2 z|^{p-2} \circ M z) = \lambda |z|^{p-2} \circ z$
are bounded, real, and non-negative. While reality and non-negativity hold for all $1 < p < \infty$,
boundedness fails for every $1 < p < 2$. With $n = 2$, $M = I$, and
$M_2 = \bigl[\begin{smallmatrix} 1 & -1 \\ 1 & -1 \end{smallmatrix}\bigr]$, the vectors
$z(\theta) = (1, e^{i\theta})^T$ ($0 < \theta < \pi$) have all entries of $z(\theta)$ and
$M_2 z(\theta)$ nonzero and satisfy the eigenvalue equation with
$\lambda(\theta) = |1 - e^{i\theta}|^{p-2} = (2 \sin(\theta/2))^{p-2} \to +\infty$ as
$\theta \to 0^+$.

### Formalized Counterexample and Repairs
- Counterexample: `Papers.arxiv_2211_06051.erratum_thm3_6_unbounded_lt_two`.
- Sharp repairs: every finite eigenvalue is real and non-negative for all $1 < p < \infty$
  (`genPLaplacian_real_nonneg_of_adjoint`); the finite spectrum is bounded for all $p \ge 2$
  (`genPLaplacian_bounded_of_two_le`); and the trial quotient conjugate co-gradient formula
  Eq. (30) holds for all $1 < p < \infty$ whenever every entry of $M_2 z$ is nonzero
  (`genPLaplacian_trial_quotient_conjCoGrad`).

---

### 3. Corollary 3.8 (`folded.tex:959-1033`, `arXiv:2211.06051v1`)

### Discrepancies
1. **Singular $M_2$ for $1 < p < 2$ (`folded.tex:963-966`)**: The proof states that if $M_2$ is
   singular, any nonzero $z \in \ker M_2$ is an eigenvector with $\lambda = 0$. For $1 < p < 2$,
   the exponent $p - 2$ is negative and $t^{p-2} \to +\infty$ as $t \to 0^+$. Taking $n = 2$,
   $M = \bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr]$ (invertible), and
   $M_2 = \bigl[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr]$ (singular), every
   $z \in \mathbb{C}^2$ satisfies $(M_2 z)_2 = 0$, so the natural domain
   $\{z \neq 0 : \forall i,\, (M_2 z)_i \neq 0\}$ of $|M_2 z|^{p-2}$ is empty.
2. **Singular $M_2$ at $p = 2$ (`folded.tex:963-966`)**: At $p = 2$, $|M_2 z|^{p-2} = |M_2 z|^0 = 1$
   entrywise, so $M_2$ drops out of the operator completely. With $M = I$ and $M_2 = 0$, the
   problem reduces to $z = \lambda z$, whose spectrum is $\{1\}$ and does not contain $0$.
3. **Unitary diagonal phase factor in the proof (`folded.tex:996-1032`)**: Under the diagonal
   unitary congruence $D_1 = \mathrm{diag}(1, \alpha)$ ($|\alpha| = 1$) and $D_2 = I$, the
   constant term of the scalar elimination equation Eq. (34) transforms by the factor
   $\alpha$, not $\overline{\alpha}$ as written in Eqs. (35)–(38). Consequently,
   the entire elimination polynomial scales uniformly by $\alpha$, so varying $\alpha$ cannot
   rotate the constant term independently of the higher-order terms to enforce cancellation.

### Formalized Counterexamples and Repairs
- Discrepancy theorems: `Papers.arxiv_2211_06051.erratum_cor3_7_domain_empty_lt_two`,
  `Papers.arxiv_2211_06051.erratum_cor3_7_p_eq_two_singular_M₂`, and
  `Papers.arxiv_2211_06051.cor3_7_diag_one_alpha_elimEq` (together with the exact congruence
  identity `cor3_7_diagonal_unitary_transform`).
- Sharp repair: `Papers.arxiv_2211_06051.genPLaplacian_dimTwo_nonempty_spectrum` proves that
  for all $p \ge 2$ and arbitrary matrices $M, M_2 \in \mathbb{C}^{2 \times 2}$, the finite
  spectrum of $M^*(|M_2 z|^{p-2} \circ M z) = \lambda |z|^{p-2} \circ z$ is non-empty, using a
  topological degree (winding number) argument on small and large circles in $\mathbb{C}$ when
  $M, M_2$ are invertible and $p > 2$, a Hermitian spectral argument for $p = 2$, and explicit
  nullspace eigenvectors for singular $M$ or $M_2$ when $p > 2$.

---

### 4. Example 8 (`folded.tex:1080-1083`, `arXiv:2211.06051v1`)

### Discrepancy
Example 8 states that for the linear system $M z = b$, the matrix $M$ is invertible if and only if
the Cauchy–Schwarz quotient of $M z = \lambda b$ attains $1$. For a single fixed nonzero vector
$b$, attainment of $1$ does not imply invertibility of $M$: taking
$M = \bigl[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr]$ and $b = (1, 0)^T$, the
matrix $M$ is singular while $z = b$ gives $M z = b \neq 0$ and Cauchy–Schwarz quotient $1$.

### Formalized Counterexample and Repairs
- Counterexample: `Papers.arxiv_2211_06051.erratum_example8_singular_attains_one`.
- Sharp repairs: for a fixed $b \neq 0$, the Cauchy–Schwarz quotient attains $1$ at some $z$ with
  $M z \neq 0$ if and only if $M z = b$ has a solution
  (`example8_linear_system_cs_attains_one_iff`); and $M$ is invertible if and only if this
  attainment holds for every $b \neq 0$ (`example8_isUnit_iff_forall_cs_attains_one`).
