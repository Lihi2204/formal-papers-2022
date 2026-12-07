# Dynamic Mode Decomposition as an Analysis Tool for Time-Dependent Partial Differential Equations (`arXiv:2203.04728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, Exact Dynamic Mode
Decomposition (DMD) spectral and Hankel-stacking theory, partial differential equation benchmarks,
and modal ordering diagnostics in Miha Rot, Martin Horvat, and Gregor Kosec, *"Dynamic mode
decomposition as an analysis tool for time-dependent partial differential equations"*
(`arXiv:2203.04728v1`).

## Formalization Notes

The notes below record four mathematical statement discrepancies identified while formalizing
Miha Rot, Martin Horvat, and Gregor Kosec, *"Dynamic mode decomposition as an analysis tool for
time-dependent partial differential equations"*, `arXiv:2203.04728v1`
(`conference_dmd.tex`). Each item cites the exact compiled source
location in `arXiv:2203.04728v1`, explains the mathematical discrepancy, points to the compiling
Lean 4 counterexample on genuine carriers satisfying the paper's standing assumptions, and records
the sharp amended theorem.

Routine domain hypotheses required for well-defined real and complex expressions (such as positive
sampling interval $\Delta t > 0$ in Eq. `(2)`, nonzero eigenvalue $\lambda \neq 0$ in Eq. `(9)`,
positive snapshot count $N > 0$ in Eq. `(12)`, biorthogonal left-right eigenvector normalization
$Z^\dagger W_{\mathrm{eig}} = I_r$ in Eq. `(13)`, and positive shear rate $\dot{\gamma} > 0$ when
evaluating negative real powers for $n < 1$) are standard mathematical conventions and are made
explicit directly in theorem signatures rather than listed as formalization notes.

---

### 1. Real Eigenvalues at Negative Sign and Finite-Window Non-Zero Sample Averages

* **Compiled source location (`arXiv:2203.04728v1`)**: `conference_dmd.tex`, Section II.A,
  lines 169–172 (*"Real eigenvalues represent modes with frequency 0. At least one such background
  mode with frequency 0 and eigenvalue magnitude of 1 is present whenever the decomposed data has
  non-zero average"*), echoed in Section III.C, lines 412–414 (*"due to the non-oscillatory
  background mode that is always present in the decomposition of data with non-zero average"*).
* **Mathematical note**:
  1. Under the frequency definition $\nu_i = \frac{\arg(\lambda_i)}{2\pi \Delta t}$
     (Eq. `(2)`, lines 158–160, $\Delta t > 0$), a nonzero real eigenvalue has
     $\nu_i = 0$ if and only if $\lambda_i > 0$. A negative real eigenvalue $\lambda_i < 0$ (such
     as period-2 alternation $\lambda = -1$) satisfies $\arg(\lambda_i) = \pi$ and therefore has
     the Nyquist frequency $\nu_i = \frac{1}{2\Delta t} \neq 0$.
  2. Over a finite non-periodic sampling window, a real, full-rank, uniformly sampled exact linear
     system $v_{j+1} = A v_j$ can have a non-zero sample average (both on
     $V_0^{N-1}$ and across all $N + 1$ snapshots, as well as a non-zero spatial coordinate sum)
     without possessing $\lambda = 1$ or any zero-frequency / unit-modulus mode in the spectrum of
     $A$ or $\widetilde{A}$: for instance, a quarter-period orthogonal $90^\circ$ rotation on
     $\mathbb{R}^2$ has purely imaginary eigenvalues $\pm i$, and a positive decaying diagonal
     system has eigenvalues strictly inside the open unit disk $|\lambda| < 1$.
* **Lean counterexamples**:
  * `Papers.arxiv_2203_04728.dmdFrequency_neg_one` (`Papers/arxiv_2203_04728/ExactDMD.lean`): proves
    `dmdFrequency (-1 : ℂ) dt = 1 / (2 * dt)` for `dt ≠ 0`, which is strictly positive for
    `0 < dt`.
  * `Papers.arxiv_2203_04728.exists_orthogonal_rotation_nonzero_mean_no_zero_freq`
    (`Papers/arxiv_2203_04728/ExactDMD.lean`): constructs the orthogonal $2 \times 2$ real rotation
    $A = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ and trajectory $v_k = A^k e_1$, satisfying
    `IsLinearTrajectory A v`, full-rank identity snapshot window `snapshotWindow v 0 2 = 1`, and
    non-zero 2-snapshot and 3-snapshot sample means, while every complex eigenvalue of
    $\widetilde{A} = A$ is $\pm i$ (so no eigenvalue has zero frequency or equals $1$).
  * `Papers.arxiv_2203_04728.exists_positive_decaying_nonzero_mean_all_norm_lt_one`
    (`Papers/arxiv_2203_04728/ExactDMD.lean`): constructs a full-rank real linear trajectory on
    $\mathbb{R}^2$ with strictly positive sample mean whose DMD eigenvalues all satisfy
    $|\lambda| < 1$.
* **Sharp amended statements**:
  * `Papers.arxiv_2203_04728.dmdFrequency_eq_zero_iff`: for `0 < dt` and `lam ≠ 0`,
    `dmdFrequency lam dt = 0 ↔ lam.im = 0 ∧ 0 < lam.re`.
  * `Papers.arxiv_2203_04728.IsLinearTrajectory.mulVec_snapshotMean_sub`,
    `Papers.arxiv_2203_04728.IsLinearTrajectory.mulVec_snapshotMean_of_periodic`, and
    `Papers.arxiv_2203_04728.IsLinearTrajectory.reducedDMDMatrix_mulVec_snapshotMean_of_periodic`: prove
    the exact telescoping identity $A \bar{v}_N - \bar{v}_N = \frac{1}{N}(v_N - v_0)$ for the
    sample mean $\bar{v}_N = \frac{1}{N}\sum_{j=0}^{N-1} v_j$, establishing that whenever the
    window is periodic or stationary ($v_N = v_0$) and $\bar{v}_N \neq 0$, $\bar{v}_N$ is an exact
    $\lambda = 1$ eigenvector of $A$ (with $|\lambda| = 1$ and $\nu = 0$) and $U^\dagger \bar{v}_N
    \neq 0$ is an exact $\lambda = 1$ eigenvector of $\widetilde{A}$.

---

### 2. Hankel Time-Shift Augmentation Rank on Standing Waves

* **Compiled source location (`arXiv:2203.04728v1`)**: `conference_dmd.tex`, Section II.B,
  lines 195–205, Eq. `(4)` (*"Rank deficiency issues usually appear when dealing with
  standing waves [Tu2014, Kutz2016] that cause a linear dependency between snapshots in columns of
  $\boldsymbol{V}_i^N$ and can be solved by stacking subsequent snapshots ... ensuring
  $\mathrm{rank}(\boldsymbol{V}_i^N) \ge m$ at the cost of effectively larger system"*).
* **Mathematical note**: Stacking with $m$ time shifts produces $(m + 1)$ block rows, which raises
  the rank of a single real standing wave $v_k(x) = \cos(k\theta)\,u(x)$ ($\sin\theta \neq 0$,
  $u \neq 0$) from $1$ to $2$ so its complex-conjugate eigenpair $e^{\pm i\theta}$ can be resolved,
  but does not force $\mathrm{rank}(V_{\mathrm{stacked}}) \ge m$ when fewer than $m$ independent
  exponential frequencies are active. In particular, a single standing wave has stacked rank at most
  $2$ for every $m$ (for example $\mathrm{rank} = 2 < 10$ at Section III.C's stacking depth
  $m = 10$). More generally, a superposition of $d$ distinct nonzero exponential modes sharing a
  single nonzero spatial profile $u_0 \neq 0$ achieves exact stacked rank $d$ whenever
  $d \le m + 1$ and $d \le \mathrm{numCols}$, so $\mathrm{rank} \ge m$ holds when $d \ge m$.
* **Lean counterexamples**:
  * `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_cos_le_two` and
    `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_cos_eq_two`
    (`Papers/arxiv_2203_04728/ExactDMD.lean`): prove that for any standing wave
    $v_k(x) = \cos(k\theta)\,u(x)$, `(stackedSnapshotMatrix v i m numCols).rank ≤ 2` for all $m$,
    and for $u \neq 0$, $\theta = \pi / 2$, $m \ge 1$, and $\mathrm{numCols} \ge 2$, the stacked
    matrix has exact rank $2$ (strictly less than $m$ for every $m \ge 3$).
* **Sharp amended statements**:
  * `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_sum_pow_eq`
    (`Papers/arxiv_2203_04728/ExactDMD.lean`): proves via Vandermonde nonsingularity that a
    superposition of $d$ pairwise distinct exponential modes $v_k(x) = \sum_{q=1}^d c_q \lambda_q^k
    u_0(x)$ ($c_q \neq 0$, $u_0 \neq 0$) with $d \le m + 1$ and $d \le \mathrm{numCols}$ has exact
    stacked rank $d$ even when all modes share the same spatial profile $u_0$.
  * `Papers.arxiv_2203_04728.rank_stackedSnapshotMatrix_sampledMembraneModalTrajectory_eq_two`
    (`Papers/arxiv_2203_04728/ModalBenchmarks.lean`): specializes this rank recovery directly to
    sampled 2D damped/undamped membrane modes (`rank = 2` vs. unstacked `rank ≤ 1`).

---

### 3. Column-Space Consistency in Exact DMD Eigenvector Recovery and Tu Amplitude Reconstruction

* **Compiled source location (`arXiv:2203.04728v1`)**: `conference_dmd.tex`, Section II.B,
  lines 252–259 (*"The eigenvalues are the same for both $\widetilde{\boldsymbol{A}}$ and
  $\boldsymbol{A}$ while the eigenvectors $\boldsymbol{\varphi}$ for the latter still need to be
  transformed from their projected representation $\boldsymbol{\varphi} = \frac{1}{\lambda}
  \boldsymbol{V}_1^N \boldsymbol{W} \boldsymbol{S}^{-1} \boldsymbol{w}$"*) and Section II.C,
  lines 274–298 (*"$\boldsymbol{V}_0^{N-1} = \boldsymbol{\Phi}\boldsymbol{B}$ ... expressing the
  matrix as $\boldsymbol{B} = \boldsymbol{Z}^\dagger \boldsymbol{S} \boldsymbol{W}^\dagger$"*).
* **Mathematical note**: For any compact SVD $V_0^{N-1} = U S W^\dagger$, the reduced matrix
  $\widetilde{A} = U^\dagger V_1^N W S^{-1}$ and the empirical Exact DMD operator
  $A_{\mathrm{DMD}} = V_1^N W S^{-1} U^\dagger = V_1^N (V_0^{N-1})^+$ always share the exact same
  nonzero eigenvalues, with $\varphi = \lambda^{-1} V_1^N W S^{-1} w$ giving an exact eigenvector of
  $A_{\mathrm{DMD}}$, and $B = Z^\dagger S W^\dagger$ always satisfies both the projected-mode
  identity $(U W_{\mathrm{eig}}) B = V_0^{N-1}$ and the POD-projected Exact-DMD identity
  $U^\dagger (\Phi B) = U^\dagger V_0^{N-1}$. However, in the paper's tall-matrix setting
  $r \le N < M$ where $V_1^N = A V_0^{N-1}$ for an $M \times M$ operator $A$, $\widetilde{A}$
  captures at most $r$ eigenvalues, and if the shifted columns leave the POD subspace
  ($\mathrm{col}(V_1^N) \not\subseteq \mathrm{col}(U)$, i.e., $(U U^\dagger) V_1^N \neq V_1^N$),
  then nonzero eigenvalues of $\widetilde{A}$ need not belong to $\mathrm{spectrum}(A)$, $\varphi$
  need not satisfy $A \varphi = \lambda \varphi$, and $\Phi B = V_1^N W S^{-1} \widetilde{A}^{-1}
  S W^\dagger$ need not equal $V_0^{N-1}$ (cf. Tu et al., 2014, Theorem 1).
* **Lean counterexample**:
  * `Papers.arxiv_2203_04728.exists_tall_compactSVD_inconsistent_not_eigenpair_and_ne`
    (`Papers/arxiv_2203_04728/ExactDMD.lean`): constructs a tall full-column-rank $3 \times 2$ real
    linear trajectory $V_1 = A V_0$ with compact SVD $V_0 = U S W^\dagger$, invertible
    $\widetilde{A}$, and biorthogonal eigenvectors $(Z, W_{\mathrm{eig}})$ where $(U U^\dagger) V_1
    \neq V_1$, such that $\lambda_0 \neq 0$ is not an eigenvalue of $A$, $A \varphi_0 \neq \lambda_0
    \varphi_0$, and $\Phi B \neq V_0$.
* **Sharp amended statements**:
  * Unconditional Exact DMD operator & POD-projection identities:
    `Papers.arxiv_2203_04728.exactDMDOperator_mulVec_exactDMDMode`,
    `Papers.arxiv_2203_04728.exists_mulVec_reducedDMDMatrix_iff_exists_mulVec_exactDMDOperator`,
    `Papers.arxiv_2203_04728.mul_tuAmplitudeMatrix_eq`, and
    `Papers.arxiv_2203_04728.conjTranspose_mul_exactDMDModeMatrix_mul_tuAmplitudeMatrix`.
  * Exact recovery under column-space consistency `(U * Uᴴ) * V₁ = V₁`:
    `Papers.arxiv_2203_04728.mulVec_exactDMDMode_of_consistent` ($A \varphi = \lambda \varphi$) and
    `Papers.arxiv_2203_04728.exactDMDModeMatrix_mul_tuAmplitudeMatrix_of_consistent` ($\Phi B = V_0$).

---

### 4. Frobenius-Norm Exponent in the Ostwald–de Waele Power-Law Viscosity Formula

* **Compiled source location (`arXiv:2203.04728v1`)**: `conference_dmd.tex`, Section IV,
  lines 468–470 and lines 481–484:
  $$\eta = \eta_0 \left(\frac{1}{2}\lVert \nabla \boldsymbol{v} + (\nabla \boldsymbol{v})^\top \rVert\right)^{\frac{n-1}{2}}.$$
* **Mathematical note**: In the Ostwald–de Waele power-law rheology model (cf. Kosec and Šarler,
  2013, and Rot and Kosec, 2022, `arXiv:2202.08095`), the scalar shear rate derived from the second
  invariant of the symmetric strain-rate tensor is
  $\dot{\gamma} = \sqrt{\frac{1}{2}\lVert \nabla \boldsymbol{v} + (\nabla \boldsymbol{v})^\top \rVert_F^2}
  = \frac{1}{\sqrt{2}}\lVert \nabla \boldsymbol{v} + (\nabla \boldsymbol{v})^\top \rVert_F$, giving
  apparent viscosity
  $$\eta = \eta_0 \dot{\gamma}^{n-1} = \eta_0 \left(\frac{1}{2}\lVert \nabla \boldsymbol{v} + (\nabla \boldsymbol{v})^\top \rVert_F^2\right)^{\frac{n-1}{2}}.$$
  In Eq. `(20)`, the square on $\lVert \nabla \boldsymbol{v} + (\nabla \boldsymbol{v})^\top \rVert$
  inside the parentheses is omitted while keeping the outer exponent $\frac{n-1}{2}$. At the
  Newtonian index $n = 1$, both formulas evaluate identically to $\eta_0$; however, for $n \neq 1$
  on planar Couette shear $\boldsymbol{v}(x, y) = (\dot{\gamma} y, 0)$ ($\dot{\gamma} > 0$), the
  unsquared expression evaluates at $\dot{\gamma} = 1$ to $\eta_0 (\sqrt{2}/2)^{(n-1)/2} \neq \eta_0$
  and scales with shear rate as $\dot{\gamma}^{(n-1)/2}$ (shear stress $\propto \dot{\gamma}^{(n+1)/2}$)
  rather than $\dot{\gamma}^{n-1}$ (shear stress $\propto \dot{\gamma}^n$). Accordingly,
  `Papers.arxiv_2203_04728.IsNonNewtonianBoussinesqSolutionOn` uses the repaired physically standard
  squared-Frobenius-norm `powerLawViscosity`.
* **Lean counterexamples**:
  * `Papers.arxiv_2203_04728.literalPaperViscosity_couetteShear_one_ne`,
    `Papers.arxiv_2203_04728.literalPaperViscosity_ne_powerLawViscosity_couetteShear_one`, and
    `Papers.arxiv_2203_04728.literalPaperViscosity_ne_powerLawViscosity_three_fifths`
    (`Papers/arxiv_2203_04728/NonNewtonianConvection.lean`): prove on divergence-free unit planar
    Couette shear `couetteShear 1` that for every $\eta_0 > 0$ and $n \neq 1$ (and specifically at
    the Figure 7b benchmark index $n = 3/5$), `literalPaperViscosity` differs from $\eta_0$ and from
    `powerLawViscosity`, and scales by $c^{(n-1)/2}$ (`literalPaperViscosity_couetteShear_scale`).
* **Sharp amended statements**:
  * `Papers.arxiv_2203_04728.powerLawViscosity_eq_shearRate_rpow`,
    `Papers.arxiv_2203_04728.powerLawViscosity_couetteShear`,
    `Papers.arxiv_2203_04728.powerLawViscosity_couetteShear_mul_shear`, and
    `Papers.arxiv_2203_04728.powerLawViscosity_couetteShear_scale`
    (`Papers/arxiv_2203_04728/NonNewtonianConvection.lean`): establish $\eta = \eta_0
    \dot{\gamma}^{n-1}$, exact shear stress $\eta \dot{\gamma} = \eta_0 \dot{\gamma}^n$, and exact
    $c^{n-1}$ scaling on planar Couette shear alongside Newtonian agreement at $n = 1$
    (`powerLawViscosity_one`, `literalPaperViscosity_one`).

## Source & Attribution

* **Title**: *Dynamic mode decomposition as an analysis tool for time-dependent partial differential equations*
* **Authors**: Miha Rot, Martin Horvat, and Gregor Kosec
* **Copyright**: Copyright © 2022 Miha Rot, Martin Horvat, and Gregor Kosec (retained under CC BY 4.0)
* **Source**: https://arxiv.org/abs/2203.04728 — formalized from `arXiv:2203.04728v1` (submitted
  2022-03-09; published in *2022 7th International Conference on Smart and Sustainable Technologies
  (SpliTech)*, DOI: https://doi.org/10.23919/SpliTech55088.2022.9854243)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2203_04728/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:2203.04728v1`, translating the paper's mathematical definitions, operator and matrix
  equations, partial differential equation models, and modal decomposition properties into
  machine-checked Lean 4 statements and proofs. No endorsement by, or affiliation with, the
  original authors or copyright holders is implied.

## Mathematical Scope

* **Formalized content**: The source paper is an applied numerical analysis and scientific computing
  contribution without formal theorem-proof environments. This formalization covers all mathematical
  objects, algorithmic equations, analytical PDE models, separation-of-variables solutions, and
  modal analysis properties across Sections I–IV of `conference_dmd.tex`:
  1. Spatial Proper Orthogonal Decomposition (POD) snapshot-permutation invariance contrasted with
     DMD temporal ordering sensitivity, linearity of the discrete Koopman operator on nonlinear
     state spaces, Exact DMD (`Tu et al., 2014`) via compact/truncated singular value
     factorizations, cyclic frequency extraction $\nu_i = \frac{\arg(\lambda_i)}{2\pi \Delta t}$ and
     Nyquist sampling-interval invariance, Euclidean growth/decay/neutral mode characterizations,
     conjugate eigenpair symmetry for real matrices, Hankel time-delay snapshot stacking and
     Vandermonde rank recovery, mode-power ranking $P_i = \frac{1}{N}\sum_{j=0}^{N-1} |B_{ij}|$, and
     Tu's biorthogonal left-eigenvector amplitude formula $B = Z^\dagger S W^\dagger$.
  2. The two-dimensional damped wave equation $\partial_t^2 h = c^2 \Delta h - \gamma \partial_t h$
     on $\Omega = [0, 1]^2 \subset \mathbb{R}^2$ with homogeneous Dirichlet boundary condition
     $h|_{\partial\Omega} = 0$, the off-center Gaussian impact profile at $(0.3, 0.4)$ ($\sigma =
     0.1$), exact Dirichlet Laplacian eigenfunctions $\sin(m\pi x)\sin(n\pi y)$ and $L^2([0, 1]^2)$
     orthogonality, invariance of spatial eigenmodes under damping, exact undamped and underdamped
     modal solutions, analytical proof of sub-percent (`< 1%`) relative frequency shift across all
     quantization indices $m, n \ge 1$ at $c = 1, \gamma = 1$, spectral degeneracy, modal energy
     dissipation, and spatial-detail loss under the height-sum observable.
  3. The coupled two-dimensional incompressible Ostwald–de Waele power-law non-Newtonian Boussinesq
     natural convection PDE system, orthogonal invariance of the symmetric strain-rate Frobenius
     norm, Newtonian reduction at $n = 1$ (including reduction to classical Navier–Stokes in the
     isothermal limit), strict shear-thinning ($n < 1$) and shear-thickening ($n > 1$) rheology on
     planar Couette shear, smooth non-degenerate steady and oscillatory shear-thinning ($n = 3/5$)
     and Newtonian ($n = 1$) Couette–Boussinesq solutions of
     `IsNonNewtonianBoussinesqSolutionOn`, differentially heated square-cavity boundary conditions,
     Rayleigh number, and the wall Nusselt number observable ($\mathrm{Nu} = 1$ for pure
     conduction).
  4. End-to-end Exact DMD recovery connecting Section II directly to sampled 2D damped/undamped
     membrane modes ($c = 1, \Delta t = 0.01, m = 10$), mode-power removal of low-strength spurious
     modes shifting frequency indices, and Exact DMD / Hankel-stacking recovery on stationary
     ($m = 0$, rank $1$, $\nu = 0$, `stationary_boussinesq_couette_shearThinning_and_newtonian`)
     vs. oscillatory ($m = 5$, rank $3$) non-Newtonian Boussinesq regimes—both on an abstract
     background-plus-conjugate-oscillatory signal
     (`rank_stackedSnapshotMatrix_boussinesq_benchmark_eq_three`) and directly on time-dependent
     oscillatory Couette–Boussinesq PDE solutions
     (`oscillatory_boussinesq_couette_shearThinning_and_newtonian`). Because closed-form oscillatory
     solutions for the differentially heated no-slip cavity are not available analytically, the
     PDE-coupled witnesses use exact Couette–Boussinesq solutions on $[0, 1]^2$.
* **Out-of-scope empirical plots**: Floating-point meshless RBF-FD simulations generated with the
  external C++ Medusa library (including the duck-shaped point-cloud discretization and graphical
  heatmaps in Figures 1–7) are empirical numerical illustrations rather than formal mathematical
  claims.

## Section-to-Module Mapping

| Source section (`conference_dmd.tex`) | Lean module | Principal mathematical contents |
|:--- |:--- |:--- |
| Section I & Section II (Eqs. `(1)`–`(13)`) | `Papers/arxiv_2203_04728/ExactDMD.lean` | POD permutation invariance vs. DMD ordering sensitivity, Koopman linearity, Exact DMD spectral correspondence, Hankel stacking & Vandermonde rank, mode power $P_i$, and Tu amplitudes $B = Z^\dagger S W^\dagger$ |
| Section III (Eqs. `(14)`–`(16)`) | `Papers/arxiv_2203_04728/VibratingMembrane.lean` | 2D damped wave equation on $[0, 1]^2$, Gaussian impact, Dirichlet Laplacian eigenmodes & $L^2$ orthogonality, damped/undamped modal PDE solutions, `< 1%` damping shift at $\gamma = 1$, degeneracy, energy decay, and height-sum observable |
| Section I (Nusselt) & Section IV (Eqs. `(17)`–`(20)`) | `Papers/arxiv_2203_04728/NonNewtonianConvection.lean` | Symmetric strain-rate tensor, Ostwald–de Waele power-law viscosity, planar Couette rheology, coupled non-Newtonian Boussinesq PDE system, Navier–Stokes limit, $n = 3/5$ and $n = 1$ steady and oscillatory solutions, cavity BCs, Rayleigh & Nusselt numbers |
| Sections II–IV synthesis | `Papers/arxiv_2203_04728/ModalBenchmarks.lean` | End-to-end Exact DMD frequency & Hankel-rank recovery on sampled 2D membrane modes, mode-power spurious-mode filtering, and stationary vs. oscillatory Boussinesq convection DMD regimes |
