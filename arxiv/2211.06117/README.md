# Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces

This directory contains a Lean 4 formalization of the mathematical models, upper bounds, closed-form
global optimization algorithms, and multi-antenna extensions in:

> Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
> *"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces"*,
> `arXiv:2211.06117v1` (2022), https://arxiv.org/abs/2211.06117.

In `arXiv:2211.06117v1`, four intermediate statements—Proposition 1, Proposition 2, the
unconstrained Cayley reactance surjectivity claim (Section III-A, `main.tex:313`), and the sign in
Appendix A's outer-product factorization—do not hold literally as printed. Each is refuted by a
public zero-`sorry` counterexample theorem under standard Lean axioms and paired with sharp
repaired theorems in `Errata.lean` and `QuadraticForm.lean` (see `## Refuted Key Results` and
`## Formalization Notes` below); Algorithm 1 and all received-power upper bounds hold
unconditionally for every channel realization without relying on the unguarded claims.

## Source & Attribution

- **Title**: *Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces*
- **Author(s)**: Matteo Nerini, Shanpu Shen, Bruno Clerckx
- **Copyright**: Copyright © 2022 Matteo Nerini, Shanpu Shen, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06117 (`arXiv:2211.06117v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2211_06117`, exported by the umbrella module
`Papers/arxiv_2211_06117.lean`, and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external `megatheorem` axioms and zero open-conjecture
hypotheses:

- **Formalized mathematical content**: All sound definitions, feasibility characterizations,
  analytical upper bounds, closed-form constructions (Algorithm 1), alternating optimization
  recurrences and convergence properties (Algorithm 2), and multi-antenna reductions across
  Sections II–VI, the analytical received-power upper bounds in Section VII-A, and Appendices A–B
  of `arXiv:2211.06117v1`, using canonical `Mathlib`, `TauCeti` (`TauCeti.unitaryTorus`,
  `Matrix.cayley`, L2 operator norms, and Weyl eigenvalue inequalities), and `PaperLib`
  (`Matrix.complexSymmetricUnitarySet` and the real-orthogonal Takagi and Cayley characterizations in
  `PaperLib/Analysis/Matrix/TakagiFactorization/RealOrthogonal.lean`) carriers, together with
  joint non-vacuity witnesses on explicit non-degenerate complex realizations in `NonVacuity.lean`.
- **Omitted empirical material**: Numerical Monte Carlo simulation curves (path-loss/Rician fading
  realizations) and empirical flop-count plots in Section VII are numerical illustrations rather
  than mathematical theorems and are not formalized.

## Refuted Key Results

- **Proposition 1 (`main.tex:405-408`, `arXiv:2211.06117v1`)**: Claims that for any
  ($\mathbb{C}$-)linearly independent $\mathbf{h}_{RI} \in \mathbb{C}^{1 \times N_I}$ and
  $\mathbf{h}_{IT} \in \mathbb{C}^{N_I \times 1}$ with $N_I \in \{2, 3\}$, the real symmetric
  difference matrix $\mathbf{A} = \mathbf{A}_{RI} - \mathbf{A}_{IT}$ has full rank
  $r(\mathbf{A}) = N_I$. Refuted for all $N_I \ge 2$ (and specifically $N_I = 2, 3$) on unit-norm,
  all-nonzero, $\mathbb{C}$-linearly independent complex channels by
  `Papers.arxiv_2211_06117.risDiffMatrix_star_right`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_fin_two`, and
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_lt_fin_three`.
  Downstream results not formalized (depend on refuted Proposition 1): None — Algorithm 1 and all
  received-power upper bounds hold unconditionally for every channel realization via Weyl's
  inequalities and unit-coordinate fallback when `δ₀ - δ₂ = 0`.
- **Proposition 2 (`main.tex:473-477`, `arXiv:2211.06117v1`)**: Claims that for any
  ($\mathbb{C}$-)linearly independent $\mathbf{h}_{RI} \in \mathbb{C}^{1 \times N_I}$ and
  $\mathbf{h}_{IT} \in \mathbb{C}^{N_I \times 1}$ with $N_I \ge 4$, $\mathbf{A}$ has rank
  $r(\mathbf{A}) = 4$ with two positive and two negative eigenvalues. Refuted for all $N_I \ge 4$ on
  unit-norm, all-nonzero, $\mathbb{C}$-linearly independent channels (achieving `rank = 0` on
  complex-conjugate channels and `rank ≤ 2` on real channels) by
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_le_two_fin_four`, and
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_le_two_of_four_le`.
  Downstream results not formalized (depend on refuted Proposition 2): None — Algorithm 1 and all
  received-power upper bounds hold unconditionally for every channel realization via Weyl's
  inequalities (`risEigenvalues_nonpos_of_two_le`, `risEigenvalues_nonneg_of_add_two_lt`,
  `risEigenvalues_eq_zero_of_middle`), while sharp rank `4` and `(2, 2)` eigenvalue inertia are
  proved in `QuadraticForm.lean` under $\mathbb{R}$-linear independence of the four real/imaginary
  component vectors.
- **Cayley reactance surjectivity (`main.tex:313`, `arXiv:2211.06117v1`)**: Claims equivalence
  between the blockwise complex symmetric unitary constraints and the finite real symmetric Cayley
  transform (which excludes $+1$ as an eigenvalue of $\boldsymbol{\Theta}$). Refuted by
  `Papers.arxiv_2211_06117.one_not_mem_range_reactanceScattering`,
  `Papers.arxiv_2211_06117.signedDiag_not_mem_range_reactanceScattering`, and
  `Papers.arxiv_2211_06117.one_not_mem_range_reactanceScattering_blockDiagonal`.
  Downstream results not formalized (depend on refuted Cayley surjectivity): None — the
  orthogonal spectral decomposition $\boldsymbol{\Theta} = \mathbf{V}\mathbf{D}\mathbf{V}^T$ holds
  unconditionally for all complex symmetric unitary matrices via
  `Papers.arxiv_2211_06117.exists_orthogonalPhaseScattering_eq`.
- **Appendix A outer-product factorization sign (`main.tex:1138-1141`, `arXiv:2211.06117v1`)**:
  Claims $\mathbf{A} = \mathbf{B}\mathbf{B}^H$, whereas $\mathbf{B}\mathbf{B}^H = \mathbf{A}_{RI} + \mathbf{A}_{IT} \ne \mathbf{A}$ whenever $\mathbf{h}_{IT} \ne \mathbf{0}$.
  Refuted by `Papers.arxiv_2211_06117.appendixA_factor_eq_add_ne_sub`.
  Downstream results not formalized (depend on refuted Appendix A factorization sign): None.

## Formalization Notes

### 1. Cayley Reactance Parameterization Boundary at Eigenvalue `+1` and Unconditional Orthogonal Spectral Decomposition

- **Source location (`arXiv:2211.06117v1`)**: `main.tex:313` (Section III-A, lines 313–326,
  comparing the blockwise complex symmetric unitary constraints with the reactance-network Cayley
  transform and group-connected reactance constraints, and deriving the orthogonal spectral
  decomposition $\boldsymbol{\Theta} = \mathbf{V}\mathbf{D}\mathbf{V}^T$).
- **Mathematical note**: Line 313 states that the blockwise complex symmetric unitary constraints
  $\boldsymbol{\Theta}_g = \boldsymbol{\Theta}_g^T$, $\boldsymbol{\Theta}_g^H \boldsymbol{\Theta}_g = \mathbf{I}$
  are equivalent to the purely reactive Cayley parameterization
  $\boldsymbol{\Theta} = (j\mathbf{X}_I + Z_0\mathbf{I})^{-1}(j\mathbf{X}_I - Z_0\mathbf{I})$
  (with $Z_0 = 50\,\Omega \neq 0$) for a finite real symmetric reactance matrix
  $\mathbf{X}_I = \mathbf{X}_I^T$, and lines 314–326 deduce the orthogonal spectral factorization
  $\boldsymbol{\Theta} = \mathbf{V}\mathbf{D}\mathbf{V}^T$ by diagonalizing $\mathbf{X}_I$. Because
  $$(\mathbf{I} - \boldsymbol{\Theta})(j\mathbf{X}_I + Z_0\mathbf{I}) = 2 Z_0 \mathbf{I},$$
  every matrix in the image of the Cayley transform for finite $\mathbf{X}_I$ and $Z_0 \neq 0$ has
  $\det(\mathbf{I} - \boldsymbol{\Theta}) \neq 0$ (physically, reflection coefficient $+1$ corresponds
  to an open-circuit limit $\lambda_{n_I} \to \pm\infty$). Consequently, complex symmetric unitary
  matrices having $+1$ as an eigenvalue—such as $\boldsymbol{\Theta} = \mathbf{I}$ or
  $\boldsymbol{\Theta} = \mathrm{diag}(1, -1)$—satisfy the blockwise complex symmetric unitary
  constraints but do not arise from any finite real symmetric matrix $\mathbf{X}_I$.
- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2211_06117.one_not_mem_range_reactanceScattering` (`Errata.lean`): for any
    nonempty finite port set and $Z_0 \neq 0$, `1 : Matrix n n ℂ` satisfies
    `IsFullyConnectedScattering` yet never equals `reactanceScattering Z0 XI` for any symmetric `XI`.
  - `Papers.arxiv_2211_06117.signedDiag_not_mem_range_reactanceScattering` (`Errata.lean`): on
    `Fin 2`, `diagonal ![1, -1]` satisfies `IsFullyConnectedScattering` yet lies outside the range
    of `reactanceScattering Z0` for every $Z_0 \neq 0$.
  - `Papers.arxiv_2211_06117.one_not_mem_range_reactanceScattering_blockDiagonal` (`Errata.lean`):
    for any nonempty group-connected partition and $Z_0 \neq 0$, `1 : Matrix (m × g) (m × g) ℂ`
    satisfies `IsGroupConnectedScattering` yet never equals `reactanceScattering Z0 (blockDiagonal X)`
    for any symmetric blocks `X k`.
- **Sharp repaired statements**:
  - `Papers.arxiv_2211_06117.mem_range_reactanceScattering_iff` (`Errata.lean`, derived from
    `Matrix.mem_range_neg_cayley_ofReal_isSymm_iff` in
    `PaperLib/Analysis/Matrix/TakagiFactorization/RealOrthogonal.lean`): for $Z_0 \neq 0$,
    $\boldsymbol{\Theta}$ lies in the image of `reactanceScattering Z0` on real symmetric matrices
    if and only if `IsFullyConnectedScattering Θ ∧ IsUnit (1 - Θ).det`.
  - `Papers.arxiv_2211_06117.mem_range_reactanceScattering_blockDiagonal_iff` (`Errata.lean`): for
    $Z_0 \neq 0$, $\boldsymbol{\Theta}$ arises from block-diagonal real symmetric reactances
    `blockDiagonal X` if and only if `IsGroupConnectedScattering Θ ∧ IsUnit (1 - Θ).det`.
  - `Papers.arxiv_2211_06117.exists_orthogonalPhaseScattering_eq` (`Errata.lean`, derived from
    `Matrix.exists_orthogonal_diagonal_exp_of_mem_complexSymmetricUnitarySet` in
    `PaperLib/Analysis/Matrix/TakagiFactorization/RealOrthogonal.lean`): **every** complex
    symmetric unitary matrix $\boldsymbol{\Theta}$ (including those with $+1$ eigenvalues) admits
    the factorization $\boldsymbol{\Theta} = \mathbf{V}\mathbf{D}\mathbf{V}^T$
    (`orthogonalPhaseScattering V d`) for some $\mathbf{V} \in \mathrm{O}(n, \mathbb{R})$ and
    $d : n \to \mathbb{R}$, proved directly by simultaneous orthogonal diagonalization of the
    commuting real symmetric matrices $\mathrm{Re}(\boldsymbol{\Theta})$ and
    $\mathrm{Im}(\boldsymbol{\Theta})$.

### 2. Complex vs. Real Linear Independence in Propositions 1 and 2

- **Source location (`arXiv:2211.06117v1`)**: `main.tex:405-408` (Proposition 1), `main.tex:473-477`
  (Proposition 2), and Appendix A (`main.tex:1137-1144`).
- **Mathematical note**: Propositions 1 and 2 assume only ($\mathbb{C}$-)linear independence of
  $\mathbf{h}_{RI} \in \mathbb{C}^{1 \times N_I}$ and $\mathbf{h}_{IT} \in \mathbb{C}^{N_I \times 1}$.
  Because
  $$\mathbf{A} = \mathrm{Re}(\hat{\mathbf{h}}_{RI})^T\mathrm{Re}(\hat{\mathbf{h}}_{RI})
    + \mathrm{Im}(\hat{\mathbf{h}}_{RI})^T\mathrm{Im}(\hat{\mathbf{h}}_{RI})
    - \mathrm{Re}(\hat{\mathbf{h}}_{IT})\mathrm{Re}(\hat{\mathbf{h}}_{IT})^T
    - \mathrm{Im}(\hat{\mathbf{h}}_{IT})\mathrm{Im}(\hat{\mathbf{h}}_{IT})^T$$
  depends on the four real component vectors in $\mathbb{R}^{N_I}$, $\mathbb{C}$-linear independence
  of $\mathbf{h}_{RI}$ and $\mathbf{h}_{IT}$ does not prevent $\mathbb{R}$-linear dependencies
  or complete cancellation between $\mathbf{A}_{RI}$ and $\mathbf{A}_{IT}$, even when both vectors
  have unit norm and all entries nonzero:
  - For any $N_I \geq 2$: whenever $\mathbf{h}_{IT} = \mathbf{h}_{RI}^*$ (`risDiffMatrix_star_right`),
    $\mathbf{A}_{RI} = \mathbf{A}_{IT}$ and hence $\mathbf{A} = \mathbf{0}$ identically
    ($r(\mathbf{A}) = 0 < \min(4, N_I)$); taking $\mathbf{h}_{RI} = \frac{1}{\sqrt{N_I}}[1, j, \dots, j]$
    and $\mathbf{h}_{IT} = \mathbf{h}_{RI}^*$ produces $\mathbb{C}$-linearly independent unit
    vectors with all entries nonzero.
  - For $N_I = 3$: $\mathbf{h}_{RI} = \tfrac{1}{\sqrt{3}}[1, 1, 1]$ and
    $\mathbf{h}_{IT} = \tfrac{1}{\sqrt{6}}[1, 1, -2]^T$ are $\mathbb{C}$-linearly independent unit
    vectors with all entries nonzero, yet $\mathrm{Im}(\mathbf{h}_{RI}) = \mathrm{Im}(\mathbf{h}_{IT}) = \mathbf{0}$,
    so $r(\mathbf{A}) \leq 2 < 3$.
  - For any $N_I \geq 4$: taking $\mathbf{h}_{RI} = \tfrac{1}{\sqrt{N_I}}[1, 1, \dots, 1]$ and
    $\mathbf{h}_{IT} = \tfrac{1}{\sqrt{N_I}}[1, -1, \dots, -1]^T$ (or for $N_I = 4$,
    $\mathbf{h}_{RI} = \tfrac{1}{2}[1, 1, 1, 1]$ and $\mathbf{h}_{IT} = \tfrac{1}{2}[1, 1, -1, -1]^T$)
    gives $\mathbb{C}$-linearly independent unit vectors with all entries nonzero, yet
    $r(\mathbf{A}) \leq 2 < 4$ (at most one positive and one negative eigenvalue).
- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2211_06117.risDiffMatrix_star_right` (`Errata.lean`)
  - `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le` (`Errata.lean`, all $N_I \geq 2$)
  - `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_fin_two` (`Errata.lean`)
  - `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_lt_fin_three` (`Errata.lean`)
  - `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_le_two_fin_four` (`Errata.lean`)
  - `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_le_two_of_four_le` (`Errata.lean`, all $N_I \geq 4$)
- **Sharp repaired statements**:
  - For equal-norm channels with $N_I = 2$, $\mathbf{A}$ has full rank $2$ if and only if
    $\mathbf{A} \neq \mathbf{0}$ (`rank_risDiffMatrix_eq_two_iff_ne_zero` in `QuadraticForm.lean`),
    and for $N_I = 3$, $\det(\mathbf{A}) \neq 0$ implies $\mathbf{A}$ has full rank $3$
    (`rank_risDiffMatrix_eq_of_det_ne_zero` in `QuadraticForm.lean`).
  - Under $\mathbb{R}$-linear independence of the four real/imaginary component vectors
    $\{\mathrm{Re}(\mathbf{h}_{RI}), \mathrm{Im}(\mathbf{h}_{RI}), \mathrm{Re}(\mathbf{h}_{IT}), \mathrm{Im}(\mathbf{h}_{IT})\}$
    (for $N_I \geq 4$), $\mathbf{A}$ has exact rank $4$ (`rank_risDiffMatrix_eq_four_of_linearIndependent`),
    two strictly positive and two strictly negative eigenvalues
    (`risEigenvalues_two_pos_two_neg_of_linearIndependent`), and strictly positive determinant when
    $N_I = 4$ (`det_risDiffMatrix_pos_of_linearIndependent` in `QuadraticForm.lean`).
  - For general channels, `rank_risDiffMatrix_le_min`, `trace_risDiffMatrix_eq_zero`, and Weyl's
    inequalities (`risEigenvalues_nonpos_of_two_le`, `risEigenvalues_nonneg_of_add_two_lt`,
    `risEigenvalues_eq_zero_of_middle`) hold everywhere and suffice to prove that Algorithm 1
    achieves the global upper bound for **every** channel pair (`sisoReceivedPower_fullyConnectedOptimalScattering`
    in `AlgorithmOne.lean`, handling $\delta_1 - \delta_{N_I-1} = 0$ or $\delta_2 - \delta_{N_I} = 0$
    cleanly by unit-coordinate fallback when the corresponding pair vanishes).

### 3. Sign in the Appendix A Outer-Product Factorization

- **Source location (`arXiv:2211.06117v1`)**: `main.tex:1138-1141` (Appendix A).
- **Mathematical note**: Appendix A writes
  $$\mathbf{A} = \frac{1}{2}\mathbf{R}_{RI} + \frac{1}{2}\mathbf{R}_{RI}^T - \frac{1}{2}\mathbf{R}_{IT} - \frac{1}{2}\mathbf{R}_{IT}^T = \mathbf{B}\mathbf{B}^H$$
  with $\mathbf{B} = \frac{1}{\sqrt{2}}[\hat{\mathbf{h}}_{RI}^H, \hat{\mathbf{h}}_{RI}^T, j\hat{\mathbf{h}}_{IT}, j\hat{\mathbf{h}}_{IT}^*]$.
  Because $(j\hat{\mathbf{h}}_{IT})(j\hat{\mathbf{h}}_{IT})^H = j(-j)\hat{\mathbf{h}}_{IT}\hat{\mathbf{h}}_{IT}^H = +\hat{\mathbf{h}}_{IT}\hat{\mathbf{h}}_{IT}^H$
  and $\mathbf{B}\mathbf{B}^H$ is always positive semidefinite, $\mathbf{B}\mathbf{B}^H$ equals the
  sum $\mathbf{A}_{RI} + \mathbf{A}_{IT}$ rather than the indefinite difference
  $\mathbf{A}_{RI} - \mathbf{A}_{IT}$ whenever $\hat{\mathbf{h}}_{IT} \neq \mathbf{0}$.
- **Counterexample & sharp repaired identity**:
  - `Papers.arxiv_2211_06117.appendixA_factor_eq_add_ne_sub` (`Errata.lean`): proves
    `appendixAB hRI hIT * (appendixAB hRI hIT)ᴴ = (risSymmRI hRI + risSymmIT hIT).map Complex.ofReal`
    and shows this is unequal to `(risDiffMatrix hRI hIT).map Complex.ofReal` whenever `hIT ≠ 0`.
  - `Papers.arxiv_2211_06117.appendixA_signed_factor_eq_risDiffMatrix` (`Errata.lean`) (and the
    real $J$-signature factorization $\mathbf{A} = \mathbf{R}^T \mathrm{diag}(1, 1, -1, -1) \mathbf{R}$
    used in `rank_risDiffMatrix_eq_four_of_linearIndependent`): splitting $\mathbf{B} = [\mathbf{B}_1, \mathbf{B}_2]$
    yields the exact identity $\mathbf{A} = \mathbf{B}_1\mathbf{B}_1^H - \mathbf{B}_2\mathbf{B}_2^H$.

## Section-to-Module Mapping

| Source section (`arXiv:2211.06117v1`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| §II, §III intro (system model, Cayley transform, architectures) | `Papers/arxiv_2211_06117/Architectures.lean` | SISO channel and received power (`sisoChannel`, `sisoReceivedPower`, `normalizedReceivedPower`), block-diagonal grouping via `Matrix.blockDiagonal`, single/group/fully-connected scattering predicates (`IsSingleConnectedScattering` via `TauCeti.unitaryTorus`, `IsGroupConnectedScattering`, `IsFullyConnectedScattering` as `Matrix.complexSymmetricUnitarySet`), passive reciprocal Cayley transform (`impedanceScattering`, `reactanceScattering`, `reactanceScattering_eq_neg_cayley`), symmetry/unitarity, and nonzero-channel normalization identities |
| §III SC, §III-A (single-connected and unitary decomposition) | `Papers/arxiv_2211_06117/SingleConnectedAndUnitary.lean` | Closed-form single-connected optimal phases and scattering (`singleConnectedOptimalScattering`), orthogonal phase congruence `V D Vᵀ` (`orthogonalPhaseScattering`, `orthogonalAlignedScattering_one`), unitary Cauchy–Schwarz bound (`norm_dotProduct_mulVec_le_of_mem_unitaryGroup`), `ℂ`-linear-dependence optimality (`normalizedReceivedPower_orthogonalAligned_one_of_dep`), and necessary and sufficient rotated-channel magnitude matching (`exists_normalizedReceivedPower_orthogonalPhaseScattering_eq_one_iff`) |
| §III-A, Appendices A–B (quadratic form, rank, and Weyl bounds) | `Papers/arxiv_2211_06117/QuadraticForm.lean` | Channel outer-product and symmetrized matrices (`risCorrRI`, `risCorrIT`, `risSymmRI`, `risSymmIT`, `risDiffMatrix`), quadratic form equivalence (`norm_dotProduct_eq_iff_dotProduct_mulVec_risDiffMatrix_eq_zero`), PSD/rank-`≤ 2`/rank-`≤ 4`/trace-zero lemmas, sharp `N_I = 2, 3` rank conditions (`rank_risDiffMatrix_eq_two_iff_ne_zero`, `rank_risDiffMatrix_eq_of_det_ne_zero`), Weyl eigenvalue bounds (`risEigenvalues_weyl_upper`, `risEigenvalues_weyl_lower`), and sharp rank-`4`, `(2, 2)` inertia, and positive determinant under `ℝ`-linear independence (`rank_risDiffMatrix_eq_four_of_linearIndependent`, `risEigenvalues_two_pos_two_neg_of_linearIndependent`, `det_risDiffMatrix_pos_of_linearIndependent`) |
| §III-A (Algorithm 1 and SISO fully-connected global optimality) | `Papers/arxiv_2211_06117/AlgorithmOne.lean` | Closed-form orthogonal matrices `T` for `N_I = 2`, `N_I = 3`, and `N_I ≥ 4` (`alg1MatrixT2`, `alg1MatrixT3`, `alg1MatrixTGe4`, `alg1MatrixT`), algebraic verification of the `N_I = 3` and `N_I ≥ 4` quadratic equations (`alg1_eqK_solution`, `alg1_eqA1A2_solution`), Algorithm 1 scattering construction (`alg1Scattering`, `fullyConnectedOptimalScattering`), feasibility (`isFullyConnectedScattering_fullyConnectedOptimalScattering`), and global optimality achieving the fully-connected bound (`sisoReceivedPower_le_fullyConnectedBound`, `sisoReceivedPower_fullyConnectedOptimalScattering`) |
| §III-B, §IV, §VII-A (group-connected and transmissive BD-RIS) | `Papers/arxiv_2211_06117/SisoOptimization.lean` | Group-connected closed-form optimization (`groupConnectedOptimalScattering`), group upper bound and tightness (`sisoReceivedPower_le_groupConnectedBound`, `sisoReceivedPower_groupConnectedOptimalScattering`), single ≤ group ≤ fully-connected bound hierarchy, cell-wise transmissive BD-RIS sector sparsity (`IsTransmissiveChannelRI`, `IsTransmissiveChannelIT`), zero single-connected transmission (`transmissiveSingleConnected_quadForm_eq_zero`), and global transmissive optimality (`sisoReceivedPower_transmissiveOptimalScattering`) |
| §V (SU-MIMO, MISO, and Algorithm 2) | `Papers/arxiv_2211_06117/SingleUserMimo.lean` | SU-MIMO channel and single-stream received power (`mimoChannel`, `mimoReceivedPower`), spectral-norm reduction via dominant singular vectors (`mimoReceivedPower_le_opNorm_sq`, `mimoReceivedPower_dominantBeamformers`), tight global optimization without direct link (`mimoNoDirectOptimalScattering`, `mimoNoDirectOptimalScattering_mulVec`, `mimoNoDirectReceivedPower_optimal`, `l2_opNorm_mimoNoDirectOptimal`) and MISO specialization (`l2_opNorm_unit_row`, `misoNoDirectReceivedPower_le_upperBound`, `misoNoDirectOptimalScattering_power`), Algorithm 2 alternating iteration (`alg2StateSeq`, `alg2PowerSeq`), direct/reflected initialization bounds (`alg2DirectThetaUpdate_power`, `alg2ReflInitPower_eq`), monotonicity, boundedness, convergence (`tendsto_alg2PowerSeq`), and fractional/additive `ε`-stopping (`exists_alg2_fractional_eps_termination`, `exists_alg2_eps_termination`) |
| §VI (MU-MISO weighted sum power maximization) | `Papers/arxiv_2211_06117/MultiUserMiso.lean` | Multi-user MISO per-user power and weighted sum power (`muMisoWeightedSumPower`), Gram matrix identity (`muMisoWeightedSumPower_eq_sum_gramQuadForm`), single-stream and aligned-precoding stacked spectral-norm reductions (`muMisoWeightedSumPower_le_opNorm_sq`, `muMisoWeightedSumPower_singleStream_eq_opNorm_sq`, `muMisoWeightedSumPower_aligned_eq_opNorm_sq`, `l2_opNorm_muMisoGramMatrix`), tight closed-form optimization without direct links (`muMisoNoDirectWeightedSumPower_optimal`), and Algorithm 2 reduction (`muMisoEqSingleStream_le`, `muMisoEqSingleStream_attained`, `tendsto_muMisoAlg2PowerSeq`, `exists_muMisoAlg2_fractional_eps_termination`) |
| Statement counterexamples & sharp repairs | `Papers/arxiv_2211_06117/Errata.lean` | Cayley `+1`-eigenvalue counterexamples and exact image for fully-connected and block-diagonal BD-RIS (`one_not_mem_range_reactanceScattering`, `mem_range_reactanceScattering_iff`, `one_not_mem_range_reactanceScattering_blockDiagonal`, `mem_range_reactanceScattering_blockDiagonal_iff`), complex symmetric unitary Takagi/orthogonal phase decomposition (`exists_orthogonalPhaseScattering_eq`), `ℂ`-linear independence rank counterexamples (`risDiffMatrix_star_right`, general `N ≥ 2` and `N ≥ 4` theorems plus `N_I = 2, 3, 4` witnesses), and Appendix A factorization sign analysis (`appendixA_factor_eq_add_ne_sub`, `appendixA_signed_factor_eq_risDiffMatrix`) |
| Joint non-vacuity witnesses | `Papers/arxiv_2211_06117/NonVacuity.lean` | Non-degenerate complex channel and matrix realizations jointly satisfying hypotheses across SISO `N_I = 2, 3, 4` (`nonvacuity_siso_fin_two`, `nonvacuity_siso_fin_three`, `nonvacuity_siso_fin_four`), group-connected hierarchy (`nonvacuity_groupConnected_strict_hierarchy`), transmissive BD-RIS (`nonvacuity_transmissive`), SU-MIMO Algorithm 2 (`nonvacuity_suMimo_alg2`), and MU-MISO Algorithm 2 (`nonvacuity_muMiso_alg2`) |
