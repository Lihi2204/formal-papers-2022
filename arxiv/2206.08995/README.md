# Space-time POD and the Hankel matrix (`arXiv:2206.08995v1`)

Lean 4 formalization of the mathematical definitions, derivations, variational optimality
theorems, asymptotic time-window limits, and block-Hankel / block-Toeplitz correlation results of
Peter Frame and Aaron Towne, *Space-time POD and the Hankel matrix* (`arXiv:2206.08995v1`).

## Formalization Notes

The notes below record three minor typographical discrepancies in the compiled equations of
Peter Frame and Aaron Towne, *Space-time POD and the Hankel matrix* (`arXiv:2206.08995v1`,
`main.tex`), together with the standard formulations proved in
`namespace Papers.arxiv_2206_08995` and their accompanying Lean 4 counterexamples.

---

### 1. Unsquared Norm in the Rayleigh Energy Functionals (`main.tex` Eqs. 3.1a, 3.3, 4.1a, 4.3, 5.1a, 5.3a)

- **Compiled location**: `main.tex`, Section 3.1 lines 252 and 265, Section 4.1 lines 330 and 342, and Section 5.1 lines 395 and 409.
- **Statement in `arXiv:2206.08995v1`**: The POD energy functional is written with an unsquared
  norm $\frac{1}{\|\boldsymbol{\phi}\|}$ in the denominator, e.g.,
  $$\lambda[\boldsymbol{\phi}(\mathbf{x})] = \frac{1}{\|\boldsymbol{\phi}(\mathbf{x})\|} \mathbb{E}\big[\|\langle \boldsymbol{q}(\mathbf{x}), \boldsymbol{\phi}(\mathbf{x})\rangle\|^2\big], \qquad \boldsymbol{\phi}_1(\mathbf{x}) = \operatorname*{arg\,max} \lambda[\boldsymbol{\phi}(\mathbf{x})],$$
  while line 258 notes that the magnitude is retained so $\boldsymbol{\phi}$ need not have unit
  norm, line 279 states $\lambda[\boldsymbol{\phi}_k] = \lambda_k$, and Section 8.5 line 809
  (Eq. 8.2) uses the squared normalization $c_k^2 = (\langle \phi, \phi_k\rangle / \|\phi\|)^2$.
- **Mathematical note**: Because the numerator is homogeneous of degree $2$ in $\boldsymbol{\phi}$,
  dividing by $\|\boldsymbol{\phi}\|$ rather than $\|\boldsymbol{\phi}\|^2$ makes the functional
  positively homogeneous of degree $1$ ($\lambda_{\mathrm{lit}}[c\boldsymbol{\phi}] = |c|\,\lambda_{\mathrm{lit}}[\boldsymbol{\phi}]$).
  Consequently, on any flow with positive variance along some mode, the unsquared functional is
  unbounded above over nonzero modes (so no global maximizer exists) and evaluates to
  $\|\boldsymbol{\phi}_k\|\,\lambda_k \neq \lambda_k$ when $\|\boldsymbol{\phi}_k\| \neq 1$.
- **Counterexamples & amended formulation**:
  - Counterexamples on continuous modes over $[0, 1]$ with Lebesgue measure and uniform weight:
    `Papers.arxiv_2206_08995.literalUnsquaredPODEnergy_smul`,
    `Papers.arxiv_2206_08995.literalUnsquaredPODEnergy_unbounded_unitInterval`, and
    `Papers.arxiv_2206_08995.literalUnsquaredPODEnergy_ne_eigenvalue_unitInterval` in
    `Papers/arxiv_2206_08995/ContinuousPOD.lean`.
  - Unit-norm coincidence (`\|\boldsymbol{\phi}\|_W^2 = 1`):
    `Papers.arxiv_2206_08995.literalUnsquaredPODEnergy_eq_contPODEnergy_of_normSq_eq_one`.
  - Repaired scale-invariant Rayleigh quotients dividing by $\|\boldsymbol{\phi}\|_W^2$:
    `Papers.arxiv_2206_08995.discretePODEnergy` and `Papers.arxiv_2206_08995.contPODEnergy`
    (`Papers/arxiv_2206_08995/Defs.lean`).

---

### 2. Second-Factor Index Order and Conjugation in $(\mathbf{H}\mathbf{H}^*)_{ij}$ (`main.tex` Eq. 6.8)

- **Compiled location**: `main.tex`, Section 6.2 line 582 (Eq. 6.8).
- **Statement in `arXiv:2206.08995v1`**: The entrywise expansion of $\mathbf{H}\mathbf{H}^*$ is
  written as
  $$\mathbf{C}_{ij} = (\mathbf{H}\mathbf{H}^*)_{ij} = \sum_{k=1}^{m} \mathbf{H}_{ik}\mathbf{H}_{kj}.$$
- **Mathematical note**: For an $(Nd) \times m$ block Hankel matrix $\mathbf{H}$, the $(k, j)$
  entry of $\mathbf{H}^*$ is $\overline{\mathbf{H}_{jk}}$, so
  $(\mathbf{H}\mathbf{H}^*)_{ij} = \sum_{k=1}^{m} \mathbf{H}_{ik}\overline{\mathbf{H}_{jk}}$.
  Even when $Nd = m$ (so $\mathbf{H}_{kj}$ is a valid entry) and $\mathbf{H}$ is real-valued, a
  block Hankel matrix with spatial dimension $N \ge 2$ need not be symmetric, so the matrix-square
  sum $\sum_{k=1}^{m} \mathbf{H}_{ik}\mathbf{H}_{kj}$ differs from $(\mathbf{H}\mathbf{H}^T)_{ij}$.
- **Counterexample & amended formulation**:
  - Counterexample on a nonzero $4 \times 4$ real block Hankel matrix ($N = 2$, $d = 2$, $m = 4$):
    `Papers.arxiv_2206_08995.errata_hankel_mul_conjTranspose_counterexample` in
    `Papers/arxiv_2206_08995/HankelModesAndLimits.lean`.
  - Repaired entrywise expansions:
    `Papers.arxiv_2206_08995.blockHankel_mul_conjTranspose_apply` and
    `Papers.arxiv_2206_08995.sampleCorrelation_blockHankel_apply`.

---

### 3. Block Indexing and Lag-Pair Count in the Ergodic Toeplitz Correlation (`main.tex` Eqs. 7.1, 7.4, 7.5)

- **Compiled location**: `main.tex`, Section 7 lines 656–664 (Eq. 7.1), lines 674–682
  (, Eq. 7.4), and line 688 (, Eq. 7.5).
- **Statement in `arXiv:2206.08995v1`**: For a time series $\mathbf{q}_1, \dots, \mathbf{q}_{m+d-1}$
  of total length $m + d - 1$ and an $(Nd) \times (Nd)$ correlation matrix ($d \times d$ spatial
  blocks of size $N \times N$, line 655), Eqs. (7.1) and (7.4) label the block rows and columns
  from $0$ through $d$, lower-triangular blocks are written with transpose $^T$ rather than
  conjugate transpose $^*$, and Eq. (7.5) defines the lag-$i$ spatial block by
  $$\mathbf{C}_i = \frac{1}{m + d - i} \sum_{k=1}^{m + d - i} \mathbf{q}_k \mathbf{q}_{k+i}^*.$$
- **Mathematical note**: In a sequence of length $m + d - 1$, the final summand $k = m + d - i$ in
  Eq. (7.5) accesses $\mathbf{q}_{m+d}^*$, one step past $\mathbf{q}_{m+d-1}$. For $0$-based block
  indices $0, 1, \dots, d - 1$ (giving $d$ blocks and total dimension $Nd \times Nd$), the number
  of in-range ordered pairs $(k, k + i)$ separated by $i$ steps in $\{1, \dots, m + d - 1\}$ is
  $m + d - 1 - i$ (yielding $m + d - 1$ snapshots at lag $i = 0$ and $m$ pairs at maximum block lag
  $i = d - 1$). Over $\mathbb{C}$, Hermitian symmetry also places $\mathbf{C}_i^*$ in the lower
  block triangle (which coincides with $\mathbf{C}_i^T$ over $\mathbb{R}$).
- **Counterexample & amended formulation**:
  - Lag-pair cardinality and constant-trajectory bias check showing that dividing the
    $m + d - 1 - i$ available lag-$i$ products of a nonzero constant sequence by $m + d - i$ fails
    to recover the exact outer product $\mathbf{v}\mathbf{v}^*$:
    `Papers.arxiv_2206_08995.card_valid_lag_pairs_eq` and
    `Papers.arxiv_2206_08995.toeplitzLagBlock_const` in
    `Papers/arxiv_2206_08995/ErgodicToeplitz.lean`.
  - Repaired $d \times d$ Hermitian block-Toeplitz correlation with $m + d - 1 - i$ lag-$i$ pairs:
    `Papers.arxiv_2206_08995.toeplitzLagBlock`,
    `Papers.arxiv_2206_08995.ergodicToeplitzCorrelation`,
    `Papers.arxiv_2206_08995.isBlockToeplitz_ergodicToeplitzCorrelation`, and
    `Papers.arxiv_2206_08995.isHermitian_ergodicToeplitzCorrelation`.

## Source & Attribution

- **Title**: *Space-time POD and the Hankel matrix*
- **Author(s)**: Peter Frame, Aaron Towne
- **Copyright**: Copyright © 2022 Peter Frame, Aaron Towne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08995 (`arXiv:2206.08995`, formalized version `arXiv:2206.08995v1`, submitted 2022-06-17); arXiv `math.DS` (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live inside `namespace Papers.arxiv_2206_08995` and are verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
megatheorems and zero open-conjecture hypotheses.

- **Sections 2–7 (Full analytical and matrix-theoretic framework)**: Every mathematical
  definition, integral operator identity, discrete SVD–POD equivalence, variational Rayleigh and
  projection-error optimality statement, continuous and discrete short-time and long-time limit,
  spaced-column subsampling identity, ergodic block-Toeplitz correlation construction,
  `O((d - 1) / m)` Hankel-to-Toeplitz entrywise convergence bound, and leading-order complexity
  scaling ratio in Sections 2–7 is formalized and proved.
- **Section 8 (Numerical experiments on 2D lid-driven cavity flow)**: The mathematical formulas
  introduced in Section 8 — the integrated mode spectral energy norm (Eq. 8.1), the
  rank-truncated `min(m, N d)` POD energy expansion (Eq. 8.2), and the multi-mode cumulative
  energy functional together with its Ky Fan eigenvalue-sum upper bound and attainment (Eq. 8.3)
  — are formalized and proved. The empirical Crank–Nicolson / Adams–Bashforth Navier–Stokes flow
  visualizations at `Re = 22,000` and Monte Carlo sample histograms/medians (Figures 4–10 and
  Table 1) are numerical illustrations and are not modeled as theorems.

See `## Formalization Notes` for three minor typographical discrepancies noted in the compiled
preprint equations together with their amended formulations and counterexamples.

## Module Map

| Module | Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2206_08995/Defs.lean` | 2–7, 8.5 | Discrete & continuous `W`-weighted inner products, Rayleigh energy functionals, sample correlation, block Hankel, spaced-column, constant-in-time block, and ergodic block-Toeplitz carriers, correlation integral operators, angular Fourier transforms, and cross-spectral densities |
| `Papers/arxiv_2206_08995/ContinuousPOD.lean` | 3.1, 5.1 | Continuous space-only and space-time POD, Fubini Rayleigh–kernel identity, compact self-adjoint `HilbertBasis` spectral expansion, 1st and inductive `(k + 1)`-st mode optimality, spatiotemporal product-measure equivalence, and Rayleigh-denominator counterexamples |
| `Papers/arxiv_2206_08995/SpectralAndLimits.lean` | 4.1–4.2, 5.2–5.3, 8.4 | Wide-sense stationarity, cross-spectral density symmetry, finite-window Bartlett identity and `L → ∞` Wiener–Khinchin theorem, discrete DFT block SPOD, long-time stationary ST-POD convolution reduction and pure-frequency harmonic mode equivalence, mode spectral energy, and short-time `[0, T]` reduction and `T → 0⁺` limit |
| `Papers/arxiv_2206_08995/DiscreteSVDAndOptimality.lean` | 3.2, 5.4, 6.0, 8.5 | Weighted SVD-to-POD eigendecomposition and full-SVD existence, uniform-weight left singular vector equivalence (`σᵢ(Q)² = m λᵢ`), single-mode and Ky Fan `k`-mode Rayleigh optimality, rank-truncated `min(m, N)` sum, and mean-square `W`-projection reconstruction-error minimization |
| `Papers/arxiv_2206_08995/HankelModesAndLimits.lean` | 2, 6.0–6.2 | Scalar and block Hankel skew-diagonal constancy, Hankel and spaced-column SVD–POD equivalences, uniform-weight `ℓ²` reconstruction optimality, correlation window-lag truncation, discrete short-time rank and eigenvalue-multiplicity correspondence, and discrete block-circulant DFT reduction to SPOD |
| `Papers/arxiv_2206_08995/ErgodicToeplitz.lean` | 6.2, 7, 8.5 | Symmetric block-Toeplitz ergodic correlation (`Matrix.blockToeplitz`), finite-sample non-Toeplitzness of `H Hᴴ`, lag-pair counts and constant-series unbiasedness, `O((d - 1) / m)` Hankel-to-Toeplitz difference bound, spaced-column and Toeplitz-vs-Hankel complexity scaling ratios, and joint intended-domain non-vacuity |
| `Papers/arxiv_2206_08995.lean` | All | Top-level umbrella re-exporting all modules |
