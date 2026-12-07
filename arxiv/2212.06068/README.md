# Solving the Wide-Band Inverse Scattering Problem via Equivariant Neural Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Borong Zhang, Leonardo Zepeda-Núñez, and Qin Li, *Solving the wide-band
inverse scattering problem via equivariant neural networks* (`arXiv:2212.06068v3`, published in
*Journal of Computational and Applied Mathematics*, Volume 451, 1 December 2024, 116050).

## Formalization Notes

Source: Borong Zhang, Leonardo Zepeda-Núñez, and Qin Li, *Solving the wide-band inverse scattering
problem via equivariant neural networks*, `arXiv:2212.06068v3` (published in *Journal of
Computational and Applied Mathematics*, Vol. 451, 116050, 2024; compiled LaTeX source
`revision_clean.tex`).

All declarations below are verified under standard Lean axioms inside
`namespace Papers.arxiv_2212_06068` (and `namespace Matrix` for general butterfly matrix primitives
in `PaperLib.NumericalAnalysis.LinearAlgebra.ButterflyFactorization`).

### 1. Euclidean Disk vs. Unit Square Inclusion (Section 2.2)

- **Compiled source (`revision_clean.tex`, Section 2.2)**: Sets the physical domain to
  $\Omega = [-0.5, 0.5]^2 \subset \mathbb{R}^2$ and notes *"In particular, we note
  $\Omega \subset B_{1/2}(0)$"* before defining the polar grid $\rho_i = \frac{i}{2 n_\rho}$ in
  Eq. (14).
- **Note**: Under the Euclidean norm on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`),
  the disk of radius $1/2$ is inscribed inside $[-0.5, 0.5]^2$ rather than containing it; the corner
  point $(1/2, 1/2) \in [-0.5, 0.5]^2$ has Euclidean norm $\sqrt{2}/2 > 1/2$.
- **Counterexample and adjusted formulation (`Papers/arxiv_2212_06068/ContinuousScattering.lean`)**:
  - Counterexample: `Papers.arxiv_2212_06068.physicalDomainSquare_not_subset_closedBall` proves
    `¬ (physicalDomainSquare ⊆ Metric.closedBall 0 (1 / 2))` using `(1/2, 1/2)`.
  - Repaired inclusions: `Papers.arxiv_2212_06068.closedBall_half_subset_physicalDomainSquare` and
    `Papers.arxiv_2212_06068.physicalDomainSquare_subset_closedBall_sqrt_two` establish
    $\overline{B}_{1/2}(0) \subseteq [-0.5, 0.5]^2 \subseteq \overline{B}_{\sqrt{2}/2}(0)$.

### 2. Unmixed Second-Order Taylor Separability Bound (Section 2.5, Eq. (26))

- **Compiled source (`revision_clean.tex`, Section 2.5, Eqs. (25)–(26))**: Approximates a general
  phase $\phi(\rho, t)$ on $|\rho - \rho_0| < d_\rho$, $|t - t_0| < d_t$ by the unmixed quadratic
  sum $\psi(\rho) + \xi(t)$ with
  $\psi(\rho) = \phi(\rho_0, t_0) + \partial_\rho \phi(\rho_0, t_0)(\rho - \rho_0) + (\rho - \rho_0)^T \partial_\rho^2 \phi(\rho_0, t_0)(\rho - \rho_0)$
  and
  $\xi(t) = \partial_t \phi(\rho_0, t_0)(t - t_0) + (t - t_0)^T \partial_t^2 \phi(\rho_0, t_0)(t - t_0)$
  (also omitting the $1/2$ Taylor factorial), stating that the remainder is $\mathcal{O}(d_\rho d_t)$
  so that $e^{i\omega\phi(\rho, t)} = e^{i\omega\psi(\rho)} e^{i\omega\xi(t)}(1 + \mathcal{O}(\omega d_\rho d_t))$
  whenever $d_\rho d_t < \omega^{-1}$.
- **Note**: On complementary low-rank blocks where $d_\rho d_t$ is small because
  $d_\rho \to 0^+$ at fixed $d_t > 0$, pure higher-order $t$-terms $(t - t_0)^k$ ($k \ge 3$) do not
  scale with $d_\rho$. Even for the paper's Helmholtz phase $\phi(\rho, t) = -\rho \cos t$ at
  $(\rho_0, t_0) = (1, 0)$ (where the mixed second partial $\partial_{\rho t}^2 \phi(1, 0) = \sin 0 = 0$
  vanishes), no constant $C$ can bound $|\phi(\rho, t) - (\psi(\rho) + \xi(t))| \le C d_\rho d_t$
  across all $d_\rho, d_t > 0$, under either coefficient $1$ or $1/2$ on the quadratic term.
- **Counterexample and adjusted formulation (`Papers/arxiv_2212_06068/ButterflyCompression.lean` and `PaperLib/NumericalAnalysis/LinearAlgebra/ButterflyFactorization.lean`)**:
  - Counterexample: `Papers.arxiv_2212_06068.not_exists_quadTaylor_separable_bound` disproves the
    uniform $C d_\rho d_t$ bound for `helmholtzPhase ρ t = -ρ * Real.cos t` at $(\rho_0, t_0) = (1, 0)$
    for both quadratic scalings (`t ^ 2` and `t ^ 2 / 2`).
  - Repaired separable expansions: Using the anchored exact phase slices
    $\psi(\rho) = \phi(\rho, t_0)$ and $\xi(t) = \phi(\rho_0, t) - \phi(\rho_0, t_0)$ isolates the
    mixed integral remainder $\int_{\rho_0}^\rho \int_{t_0}^t \partial_{\rho t}^2 \phi(u, v)\,dv\,du$,
    giving the sharp rank-$1$ bound
    $\|e^{i\omega\phi(\rho, t)} - e^{i\omega\psi(\rho)} e^{i\omega\xi(t)}\| \le |\omega| d_\rho d_t$
    (`Matrix.abs_phaseRemainder_le`, `Matrix.norm_cexp_sub_separable_le`,
    `Papers.arxiv_2212_06068.norm_helmholtzKernel_sub_separable_le`,
    `Papers.arxiv_2212_06068.norm_helmholtzKernel_sub_separable_lt_one`), complemented by the
    rank-$r$ partial Taylor expansion (`Papers.arxiv_2212_06068.norm_helmholtzKernel_sub_taylorApprox_le`).

### 3. Multi-Frequency Tikhonov First-Variation Minimizer (Section 3, Eqs. (32)–(33))

- **Compiled source (`revision_clean.tex`, Section 3, Eqs. (32)–(33))**: Considers the
  multi-frequency regularized objective
  $\sum_{\omega \in \bar{\Omega}} \|\Lambda^\omega - F^\omega[\eta]\|^2 + \epsilon \|\eta\|^2$
  and states that computing its first variation gives
  $\eta^* = \sum_{\omega \in \bar{\Omega}} ((F^\omega)^* F^\omega + \epsilon I)^{-1} (F^\omega)^* \Lambda^\omega$.
- **Note**: For $|\bar{\Omega}| \ge 2$ frequencies and $\epsilon > 0$, vanishing of
  the first variation yields the coupled normal equation
  $\big(\sum_{\omega \in \bar{\Omega}} (F^\omega)^* F^\omega + \epsilon I\big)\eta^* = \sum_{\omega \in \bar{\Omega}} (F^\omega)^* \Lambda^\omega$,
  whose inverse does not decompose into the sum of individual single-frequency Tikhonov operators.
- **Counterexample and adjusted formulation (`Papers/arxiv_2212_06068/ContinuousScattering.lean`)**:
  - Counterexample: `Papers.arxiv_2212_06068.multiFreq_sum_tikhonovOp_not_isMinOn` proves on a
    concrete two-frequency Hilbert-space instance with $\epsilon = 1 > 0$ that the decoupled sum
    $\sum_\omega ((F^\omega)^* F^\omega + \epsilon I)^{-1}(F^\omega)^* \Lambda^\omega$ does not
    minimize `multiFreqTikhonovObj`.
  - Repaired characterization: `Papers.arxiv_2212_06068.isMinOn_multiFreqTikhonovObj_iff_normalEq`
    and `Papers.arxiv_2212_06068.existsUnique_isMinOn_multiFreqTikhonovObj` prove the exact coupled
    normal equation and unique global minimizer for arbitrary finite index sets $\bar{\Omega}$, and
    `Papers.arxiv_2212_06068.isMinOn_multiFreqTikhonovObj_sum_tikhonovOp_of_unique` confirms that
    the sum formula agrees when $|\bar{\Omega}| = 1$.

### 4. Real Four-Channel Expansion vs. Complex Back-Projection (Section 3.1, Eq. (37))

- **Compiled source (`revision_clean.tex`, Section 3.1, Eq. (37))**: Splits
  $K^\omega = C^\omega - i S^\omega$ and $\Lambda^\omega = \Lambda^\omega_R + i \Lambda^\omega_I \in \mathbb{C}^{n_{\mathrm{sc}} \times n_{\mathrm{sc}}}$
  (Section 2.2, Eq. (13)) and equates the discrete back-projection
  $\alpha^\omega(\theta_j, \cdot) = ((F^\omega)^* \Lambda^\omega)(\theta_j, \cdot)$ with the real
  four-term sum
  $\mathrm{ones}(1, n_{\mathrm{sc}}) \cdot [\mathsf{C}^\omega \odot (\mathsf{\Lambda}^\omega_{\theta_j, R} \mathsf{C}^\omega) + \mathsf{S}^\omega \odot (\mathsf{\Lambda}^\omega_{\theta_j, R} \mathsf{S}^\omega) + \mathsf{C}^\omega \odot (\mathsf{\Lambda}^\omega_{\theta_j, I} \mathsf{S}^\omega) - \mathsf{S}^\omega \odot (\mathsf{\Lambda}^\omega_{\theta_j, I} \mathsf{C}^\omega)]$.
- **Note**: The four-term right-hand side is real-valued and equals the real part
  $\mathrm{Re}(((F^\omega)^* \Lambda^\omega)(\theta_j, \cdot))$; for general non-Hermitian complex
  matrices $\mathsf{\Lambda}^\omega \in \mathbb{C}^{n_{\mathrm{sc}} \times n_{\mathrm{sc}}}$, the
  imaginary part of Implementation I/II in Eq. (34) is non-zero.
- **Counterexample and adjusted formulation (`Papers/arxiv_2212_06068/Defs.lean`, `ContinuousScattering.lean`, and `UncompressedNetwork.lean`)**:
  - Counterexample: `Papers.arxiv_2212_06068.figFour_nonHermitian_im_ne_zero` constructs an
    explicit $4 \times 4$ complex data matrix evaluated against `helmholtzKernel` at $\omega = 5/2$
    for which the imaginary part of `implOne` is $16 \ne 0$.
  - Amended identities: `Papers.arxiv_2212_06068.re_implOne_eq_fourTerm` proves unconditional
    equality for the real part across all complex matrices, `bornForwardOp_real_conj_swap` proves
    continuous Born reciprocity $\Lambda^\omega(s, r) = \overline{\Lambda^\omega(r, s)}$ for real
    scatterers $\eta$, and `im_implOne_eq_zero_of_isHermitian` / `implOne_eq_fourTerm_of_isHermitian`
    establish exact complex equality whenever $\mathsf{\Lambda}^\omega$ is Hermitian.

### 5. Minor Notational and Indexing Adjustments

- **Complex type of $\mathsf{K}^\omega$ (Section 3.1)**: Before Eq. (34), the source writes
  $\mathsf{K}^\omega \in \mathbb{R}^{n_{\mathrm{sc}} \times n_\rho}$ for the entries
  $\mathsf{K}^\omega_{mn} = e^{-i\omega\rho_n\cos(t_m)}$. Since the exponential kernel is
  complex-valued, `helmholtzKernel` in `Papers/arxiv_2212_06068/Defs.lean` is typed as
  `Matrix (Fin n_sc) (Fin n_rho) ℂ`.
- **Algorithm 3 output type (Section 3.1)**: Algorithm 3 lists its output as
  $(\mathsf{F}^\omega)^* \mathsf{\Lambda}^\omega \in \mathbb{C}^{n_\eta \times n_\rho}$, whereas
  the loop computes $n_{\mathrm{sc}}$ real-valued rows from real weights $\mathsf{C}, \mathsf{S},
  \mathsf{O}^1, \dots, \mathsf{O}^4$ and the split real/imaginary data parts. In
  `Papers/arxiv_2212_06068/Defs.lean` and `UncompressedNetwork.lean`, the uncompressed
  back-scattering operator outputs a real matrix in $\mathbb{R}^{n_{\mathrm{sc}} \times n_\rho}$.
- **Output dimension $n_\eta \times n_\eta$ in Algorithms 1, 2, and 4 (Sections 3 and 3.2)**:
  Consistent with Section 2.2 ($\eta \in \mathbb{R}^{n_\eta \times n_\eta}$ on the Cartesian grid),
  the formalization in `UncompressedNetwork.lean` and `CompressedNetwork.lean` types the
  reconstructed media output as $n_\eta \times n_\eta$ rather than $n_\eta \times n_\rho$ as written
  in the algorithm output headers.
- **Algorithm 4 transfer loop bound (Section 3.2)**: Algorithm 4 writes `range(L/2, L + 1, +1)` for
  the upward transfer loop before `V_layer`. Consistent with the two-sided butterfly factorization
  in Section 3.2, transfer levels run over $\ell = L/2, \dots, L - 1$ (`hLayerChain` over
  `t ∈ {0, ..., k - 1}` with $k = L/2$), followed by `vLayer` at level $L$ in
  `Papers/arxiv_2212_06068/ButterflyCompression.lean`.

## Source & Attribution

- **Title**: *Solving the Wide-band Inverse Scattering Problem via Equivariant Neural Networks*
- **Author(s)**: Borong Zhang, Leonardo Zepeda-Núñez, Qin Li
- **Copyright**: Copyright © 2022 Borong Zhang, Leonardo Zepeda-Núñez, Qin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06068 (`arXiv:2212.06068`, formalized from `arXiv:2212.06068v3`, `revision_clean.tex`); DOI: https://doi.org/10.1016/j.cam.2024.116050; Journal of Computational and Applied Mathematics, Volume 451, 1 December 2024, 116050
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized definitions, propositions, theorems, and counterexamples are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems,
or unproved conjecture hypotheses. Every paper-specific declaration resides inside
`namespace Papers.arxiv_2212_06068` and builds on shared `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`EuclideanSpace ℝ (Fin 2)`, `Δ`, `MeasureTheory.convolution`,
`ContinuousLinearMap.tikhonovOp` / `tikhonovNormalEquiv` in
`PaperLib.Analysis.InnerProductSpace.OperatorTikhonov`, `Matrix.truncatedSVD` in
`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, and multilevel butterfly factorizations
`Matrix.ButterflyFactors` in
`PaperLib.NumericalAnalysis.LinearAlgebra.ButterflyFactorization`).

Section 4's analytical optimization loss (`empiricalMSELoss`), guarded relative RMSE evaluation
metric (`relativeRMSE`), discrete $90^\circ$-rotational invariance (`empiricalMSELoss_rotate90_iter`,
`relativeRMSE_rotate90_iter`), and concrete `Fin 64` (Figure 3) / `Fin 80` (Section 3.2, Section
4.5, Table 4) network benchmarks are formalized in `CompressedNetwork.lean` and
`UncompressedNetwork.lean`; empirical Matlab/TensorFlow/PyTorch training error percentages and
visual phantom reconstruction plots in Section 4 (`Tables 2–5` and `Figures 6–8`) are numerical
experiment reports rather than mathematical theorems. Minor compiled-source statement discrepancies
and their verified counterexamples and repairs are documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2212_06068.lean`](Papers/arxiv_2212_06068/) — Top-level umbrella re-exporting all
  five paper modules.
- [`Papers/arxiv_2212_06068/Defs.lean`](Papers/arxiv_2212_06068/Defs.lean) — Discrete polar and Cartesian sampling grids
  (Eq. (14)), algebraic equivalence of Implementation I (Hadamard column reduction) and
  Implementation II (sandwich diagonal extraction) (Eq. (34)), oscillatory Helmholtz kernel Euler
  decomposition (Eqs. (20) and (36)), Hermitian four-channel real back-scattering identity
  (Eq. (37)), cyclic shift equivariance (Eq. (35)), and Algorithm 3 uncompressed back-scattering
  weights with coordinate parameter bijections and FLOP counts.
- [`Papers/arxiv_2212_06068/ContinuousScattering.lean`](Papers/arxiv_2212_06068/ContinuousScattering.lean) — Continuous 2D
  Helmholtz and scattered-wave PDEs (Eqs. (1) and (3)), 2D Sommerfeld radiation condition, physical
  square vs. Euclidean ball geometry, linearized Born forward operator $F^\omega$ and Fubini
  $L^2$-adjoint $(F^\omega)^*$ (Eqs. (7), (18), and (19)), continuous rotational equivariance
  (Eq. (22)), convolution kernel $p^\omega$ and translational equivariance of $(F^\omega)^* F^\omega$
  and $((F^\omega)^* F^\omega + \varepsilon I)^{-1}$, and single- and multi-frequency Tikhonov
  filtered back-projection (Eq. (10)).
- [`Papers/arxiv_2212_06068/UncompressedNetwork.lean`](Papers/arxiv_2212_06068/UncompressedNetwork.lean) — Periodic 2D
  convolutional layers and arbitrary-depth stacks (`ConvLayer2D`, `ConvNet2D`) with exact 2D
  translational equivariance, polar-to-Cartesian stencil interpolation (`PolarToCartesianInterp`,
  `nearestPolarInterp`), single-frequency (`UncompressedInverseNet`, Algorithm 1) and wide-band
  multi-frequency (`WideBandUncompressedNet`, Algorithm 2 & Figure 4) architectures, Table 1
  uncompressed parameter and inference FLOP `Asymptotics.IsBigO` bounds, and `Fin 4` (Figure 5) /
  `Fin 80` witnesses.
- [`Papers/arxiv_2212_06068/ButterflyCompression.lean`](Papers/arxiv_2212_06068/ButterflyCompression.lean) — Complementary
  low-rank oscillatory Helmholtz kernel error bounds (Eq. (26)), middle-level truncated SVD
  compression (Eq. (27) and Appendix A), two-sided butterfly sandwich layers $U_{\mathrm{layer}},
  G_{\mathrm{layer}}, M_{\mathrm{layer}}, H_{\mathrm{layer}}, V_{\mathrm{layer}}$ (Section 3.2),
  and nonlinear `SwitchResNet` compressed back-scattering (`CompressedBackScatterNet`, Algorithm 4)
  with cyclic rotational equivariance and exact real parameter count.
- [`Papers/arxiv_2212_06068/CompressedNetwork.lean`](Papers/arxiv_2212_06068/CompressedNetwork.lean) — End-to-end
  `CompressedInverseNet` and `WideBandCompressedNet`, Table 1 compressed parameter
  $\mathcal{O}(r^2 n_{\mathrm{sc}} (\log n_{\mathrm{sc}})^2)$ and inference FLOP
  $\mathcal{O}(r^2 n_{\mathrm{sc}}^3 (\log n_{\mathrm{sc}})^2)$ bounds, sub-linear input-dimension
  `Asymptotics.IsLittleO` scaling, Section 4.1/4.4 MSE and guarded relative RMSE $90^\circ$
  rotational invariance, and `Fin 64` (Figure 3) / `Fin 80` (Section 3.2, 4.5, Table 4) benchmarks.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/ButterflyFactorization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/ButterflyFactorization.lean) —
  Paper-independent multilevel butterfly matrix factorizations (`Matrix.ButterflyFactors`),
  middle-level block low-rank bounds, anchored oscillatory kernel cross-difference bounds, and
  asymptotic parameter/FLOP bounds.
