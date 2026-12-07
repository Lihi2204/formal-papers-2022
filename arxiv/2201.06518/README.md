# Structured Model Order Reduction for Vibro-Acoustic Problems (`arXiv:2201.06518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, structure-preserving projection and rational
interpolation theorems, AAA barycentric Taylor–Neumann expansions, companion descriptor Lyapunov
theory, second-order balanced truncation formulas, and reduced-order evaluation metrics presented in
Quirin Aumann and Steffen W. R. Werner, *Structured model order reduction for vibro-acoustic
problems using interpolation and balancing methods* (`arXiv:2201.06518v1`).

## Formalization Notes

Source: Quirin Aumann and Steffen W. R. Werner, *Structured model order reduction for
vibro-acoustic problems using interpolation and balancing methods*, `arXiv:2201.06518v1`
(submitted 2022-01-17; published in *Journal of Sound and Vibration*, 543:117363, 2023).

All items below concern typographical formula conventions in compiled display equations or
propositions of `arXiv:2201.06518v1`. Each discrepancy is accompanied by a compiling
finite-dimensional counterexample satisfying all standing and local hypotheses of the source claim,
together with the corresponding amended statement proved under standard Lean axioms inside
`namespace Papers.arxiv_2201_06518`.

---

### 1. Proposition 1(b)–(c): Conjugate Transpose Inside Complex Differentiation (`sections/mor.tex`, lines 224–239)

- **Compiled statement in `arXiv:2201.06518v1`**: Under the Hermitian Petrov–Galerkin projection
  (Equation (15): $\widehat{\mathcal{G}}(s) = \mathcal{G}(s) V$,
  $\widehat{\mathcal{K}}(s) = W^{\mathsf{H}} \mathcal{K}(s) V$,
  $\widehat{\mathcal{F}}(s) = W^{\mathsf{H}} \mathcal{F}(s)$), Proposition 1(b) states that if
  $\mathcal{G}$, $\mathcal{K}^{-1}$, $\mathcal{F}$, and $\widehat{\mathcal{K}}^{-1}$ are complex
  analytic at $\sigma \in \mathbb{C}$ and
  $$\mathrm{span}\!\left(\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}
    \bigl(\mathcal{K}^{-\mathsf{H}} \mathcal{G}^{\mathsf{H}}\bigr)(\sigma)\right)
    \subseteq \mathrm{span}(W) \qquad (i = 0, \dots, \theta),$$
  then $\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}} H(\sigma) =
  \frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}} \widehat{H}(\sigma)$ for $i = 0, \dots, \theta$ (and up to
  $k + \theta + 1$ in Part (c)). This adapts Theorem 1 of Beattie and Gugercin (2009), which uses
  the bilinear transpose $W^{\mathsf{T}}$ and the holomorphic dual
  $s \mapsto \mathcal{K}(s)^{-\mathsf{T}} \mathcal{G}(s)^{\mathsf{T}}$, by replacing
  $(\cdot)^{\mathsf{T}}$ with the conjugate transpose $(\cdot)^{\mathsf{H}}$ inside
  $\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}$.
- **Why the literal inner-$(\cdot)^{\mathsf{H}}$ expression disagrees**: Because entrywise complex
  conjugation is anti-holomorphic, the map
  $s \mapsto \mathcal{K}(s)^{-\mathsf{H}} \mathcal{G}(s)^{\mathsf{H}}$ is in general not
  complex-differentiable at $\sigma$ even when $\mathcal{G}$, $\mathcal{K}^{-1}$, $\mathcal{F}$,
  and $\widehat{\mathcal{K}}^{-1}$ are complex-analytic at $\sigma$.
- **Counterexample**: `Papers.arxiv_2201_06518.not_differentiableAt_literal_conjTranspose_dual_caseA_fin_two`
  (`Papers/arxiv_2201_06518/StructuredInterpolation.lean`) constructs a regular two-degree-of-freedom
  Rayleigh-damped Case A system on `Fin 2` ($M = I_2$, $K = \mathrm{diag}(1, 4)$, $d_1 = 1$,
  $d_2 = 0$, $F = [1, 1]^{\mathsf{T}}$, $G = [1, 1]$) at $\sigma = 0$ with
  $W = \mathcal{K}(0)^{-\mathsf{H}} G^{\mathsf{H}} = [1, 1/4]^{\mathsf{T}}$ and
  $V = [1, 0]^{\mathsf{T}}$, verifying local complex analyticity of $G$, $F$,
  $\mathcal{K}^{-1}$, and $\widehat{\mathcal{K}}^{-1}$ at $0$ and proving the genuine failure of
  Proposition 1(b)'s literal inner-Hermitian formula: the map
  $s \mapsto \mathcal{K}(s)^{-\mathsf{H}} G^{\mathsf{H}}$ is not complex-differentiable at $0$
  (`¬ DifferentiableAt ℂ ... 0`). The theorem also records an auxiliary `hspan` conjunct at $i = 1$
  together with $H'(0) = -17/16 \neq -5/4 = \widehat{H}'(0)$; that extra `hspan` conjunct at
  $i = 1$ relies on Lean's totalization convention that `deriv` returns `0` at points of
  non-differentiability (`deriv_zero_of_not_differentiableAt`), whereas the core mathematical
  obstruction is non-differentiability itself.
- **Formalization**: Taking the conjugate transpose outside the complex derivative,
  $\bigl(\frac{\mathrm{d}^{i}}{\mathrm{d}s^{i}}(\mathcal{G}(s)\mathcal{K}(s)^{-1})\big|_{s=\sigma}
  \bigr)^{\mathsf{H}}$, or equivalently differentiating the para-Hermitian dual
  $z \mapsto \mathcal{K}(\bar{z})^{-\mathsf{H}} \mathcal{G}(\bar{z})^{\mathsf{H}}$ at
  $\bar{\sigma}$ (`left_subspace_hermitian_iff_paraHermitian_dual`), preserves complex analyticity
  and yields both Part (b) and Part (c) (`Matrix.structuredTransfer_iteratedDeriv_eq_of_left`,
  `Matrix.structuredTransfer_iteratedDeriv_eq_of_two_sided`,
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_left`,
  `structuredTransfer_iteratedDeriv_eq_of_paraHermitian_two_sided`,
  `vibroTransfer_iteratedDeriv_eq_of_left`, and `vibroTransfer_iteratedDeriv_eq_of_two_sided`).

---

### 2. Equation (16): Expansion Center Powers $s_0^\ell$ vs. Increment Powers $s^\ell$ (`sections/mor.tex`, lines 317–322)

- **Compiled statement in `arXiv:2201.06518v1`**: Equation (16) writes the shifted power-series
  expansions of $\mathcal{K}$, $\mathcal{F}$, and $\mathcal{G}$ around an expansion point $s_0$ as
  $$\mathcal{K}(s + s_0) = \sum_{\ell = 0}^{\infty} s_0^{\ell} \mathcal{K}_{\ell}, \qquad
    \mathcal{F}(s + s_0) = \sum_{\ell = 0}^{\infty} s_0^{\ell} \mathcal{F}_{\ell}, \qquad
    \mathcal{G}(s + s_0) = \sum_{\ell = 0}^{\infty} s_0^{\ell} \mathcal{G}_{\ell}.$$
- **Why the literal $s_0^\ell$ series disagrees**: The right-hand sides use powers $s_0^\ell$ of
  the fixed shift $s_0$ rather than powers $s^\ell$ of the frequency increment $s$, making each
  series independent of $s$ (summing to $\mathcal{K}(2 s_0)$ when $s_0$ lies in the convergence
  disk rather than $\mathcal{K}(s + s_0)$).
- **Counterexample**: `Papers.arxiv_2201_06518.not_hasSum_literal_seriesexp_s0_pow_fin_two`
  (`Papers/arxiv_2201_06518/BarycentricSeries.lean`) exhibits a regular two-degree-of-freedom
  Case C system with injective AAA support points ($s_0 = 1/8$, $s = 1/16$) for which both
  $\|s \widetilde{D}\| < 1$ and $\|s_0 \widetilde{D}\| < 1$ hold, the series
  $\sum_{\ell=0}^\infty s_0^\ell \mathcal{K}_\ell$ is summable in operator norm, yet it does not
  sum to $\mathcal{K}(s + s_0)$.
- **Formalization**: Replacing $s_0^\ell$ by $s^\ell$ yields exact operator-norm convergence
  $\sum_{\ell=0}^\infty s^\ell \mathcal{K}_\ell = \mathcal{K}(s + s_0)$ (and analogously for
  $\mathcal{F}$ and $\mathcal{G}$) whenever $\|s \widetilde{D}_i\| < 1$ for each barycentric term
  (`hasSum_aaaCaseCDynStiff_shifted` and `hasSum_aaaAffineMat_shifted`).

---

### 3. Table 1 Row 8 and Equation (18): Missing Transposes on $T_{\mathrm{v}}$ and $S = W_{\mathrm{p}} V_{\mathrm{v}}$ (`sections/mor.tex`, lines 507, 593)

- **Compiled statement in `arXiv:2201.06518v1`**: In the second-order structure-recovery balanced
  truncation method (`so`, last row of Table 1 and Equation (18)), the coupling matrix is written as
  $S = W_{\mathrm{p}} V_{\mathrm{v}}$ (in addition, $T_{\mathrm{v}}$ omits the transpose
  superscript in Table 1 Row 8, `sections/mor.tex` line 507).
- **Why the literal $S = W_{\mathrm{p}} V_{\mathrm{v}}$ formula disagrees**: Since
  $W_{\mathrm{p}}, V_{\mathrm{v}} \in \mathbb{R}^{n \times r}$, the product
  $W_{\mathrm{p}} V_{\mathrm{v}}$ is only defined when $r = n$; moreover, even when $r = n$,
  recovering the second-order system from the block-diagonal Petrov–Galerkin projected companion
  realization $(\mathrm{diag}(W_{\mathrm{p}}, W_{\mathrm{v}})^{\mathsf{T}} E
  \mathrm{diag}(V_{\mathrm{p}}, V_{\mathrm{v}}), \mathrm{diag}(W_{\mathrm{p}},
  W_{\mathrm{v}})^{\mathsf{T}} A \mathrm{diag}(V_{\mathrm{p}}, V_{\mathrm{v}}), \dots)$ requires
  the $(1,2)$ block $S = W_{\mathrm{p}}^{\mathsf{T}} V_{\mathrm{v}} \in \mathbb{R}^{r \times r}$.
- **Counterexample**: `Papers.arxiv_2201_06518.sobtSO_literal_S_transfer_ne_fin_two`
  (`Papers/arxiv_2201_06518/DominantSubspace.lean`) constructs a Hurwitz-stable, controllable,
  observable two-degree-of-freedom system on `Fin 2` ($n = r = 2$) with symmetric positive-definite
  $M, C, K$, positive-definite companion Gramians $P, Q$ solving the dual generalized Lyapunov
  equations, exact partitioned Cholesky factors, and ordered thin SVDs $D_{\mathrm{p}},
  D_{\mathrm{v}}$, such that $S_{\mathrm{lit}} = W_{\mathrm{p}} V_{\mathrm{v}}$ is invertible yet
  its Equation (18) transfer function fails to agree with the block-projected companion transfer
  function.
- **Formalization**: Defining `sobtSOS W_p V_v := W_pᵀ * V_v` ($\mathbb{R}^{r \times r}$) and
  using the standard SVD factorization $U_{\mathrm{v}} \Sigma_{\mathrm{v}} T_{\mathrm{v}}^{\mathsf{T}}
  = L_{\mathrm{v}}^{\mathsf{T}} M R_{\mathrm{v}}$ yields exact equality between the
  Equation (18) second-order transfer function and the block-projected companion transfer function
  for all state and reduced dimensions $n, r$ whenever $W_{\mathrm{p}}^{\mathsf{T}} V_{\mathrm{p}}
  = I_r$ and $S = W_{\mathrm{p}}^{\mathsf{T}} V_{\mathrm{v}}$ is invertible
  (`sobtSO_quad_inv_eq_companion_projected` and `sobtSO_transfer_eq_companion_projected`).

## Source & Attribution

- **Title**: *Structured model order reduction for vibro-acoustic problems using interpolation and balancing methods*
- **Author(s)**: Quirin Aumann, Steffen W. R. Werner
- **Copyright**: Copyright © 2022 Quirin Aumann, Steffen W. R. Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06518 (`arXiv:2201.06518v1`, submitted 2022-01-17); DOI: https://doi.org/10.1016/j.jsv.2022.117363; *Journal of Sound and Vibration*, 543:117363, 2023.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2201_06518/` live inside `namespace Papers.arxiv_2201_06518` and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external hypotheses.

- **Formalized mathematical content**: Sections 1–3 and Section 4.1 (together with the analytical
  properties invoked in Sections 4.2–4.5), including frequency-domain vibro-acoustic state/output
  systems and Euclidean `L²` spectral norm surrogate bounds, Rayleigh and structural damping,
  interior/exterior acoustic models, the Case A–C model hierarchy, Hermitian Petrov–Galerkin
  projection and frequency-affine structure preservation, second-order Arnoldi SISO moment
  matching, Proposition 1 structured Hermite interpolation (and its para-Hermitian left-subspace
  formulation), AAA barycentric pencil realizations and shifted Taylor–Neumann matrix series with
  quadratic `soa` moment matching for Case C systems, first-order companion descriptor realizations
  and dual generalized Hurwitz Lyapunov Gramians with partitioned Cholesky factorizations, all
  eight second-order balanced truncation formulas in Table 1, dominant singular-subspace truncation
  error bounds, `MORscore` normalizations and trapezoidal quadrature, continuous vs. sampled
  band-limited relative `L_∞` errors, and the six complex/realified projection variants, each
  accompanied by concrete finite-dimensional witnesses.
- **Computational experiments**: Sections 4.2–4.5 report empirical frequency sweeps, `MORscore` bar
  charts, and relative error curves on four large-scale finite-element discretizations (`n = 95,480`
  to `386,076` generated with Kratos Multiphysics and reduced in MATLAB on CoolMUC-2). Those
  external FEM mesh datasets and numerical benchmark plots are empirical evaluations rather than
  mathematical theorem statements; the structural mathematical properties discussed in Sections
  4.2–4.5 (such as the `C = 0` and unstable-eigenvalue Lyapunov obstructions to second-order
  balanced truncation, the `m ≥ 3` analytical derivative vanishing of Case A/B factors under `sp`
  presampling, even reduced dimensions and conjugate-pair `± i ω` Hermite interpolation under
  realified projections, and collocated symmetric single-sided order doubling) are proved
  analytically in the modules below.
- **Statement discrepancies**: Three typographical formula discrepancies in `arXiv:2201.06518v1`
  (Proposition 1(b)–(c), Equation (16), and Table 1 Row 8 / Equation (18)) are documented with
  compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2201_06518/`)

| Module | Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_06518/VibroAcoustic.lean` | §§1–2 | Frequency-domain vibro-acoustic systems (Equations (1)–(4)), Euclidean `L²` operator-norm surrogate error bound, Rayleigh and structural damping, second-order transfer function (Equation (5)), interior/exterior acoustics, Case A–C hierarchy, and `Fin 2` witnesses. |
| `Papers/arxiv_2201_06518/KrylovProjection.lean` | §§3.1–3.2.1 | Hermitian Petrov–Galerkin projection (Equation (9)), frequency-affine preservation (Equations (10)–(11)) across Cases A–C, Hermitian and complex-symmetric preservation, multi-point Hermite interpolation (Equation (12)), and shifted/multi-shift second-order Arnoldi SISO moment matching (Equation (13)). |
| `Papers/arxiv_2201_06518/StructuredInterpolation.lean` | §3.2.2, §4.2 | Structured Hermite interpolation (Equations (14)–(15), Proposition 1), para-Hermitian left-subspace equivalence, Proposition 1(b) anti-holomorphic counterexample, multi-shift global bases, and collocated complex-symmetric single-sided order doubling. |
| `Papers/arxiv_2201_06518/BarycentricSeries.lean` | §3.3 | AAA barycentric Case C dynamic stiffness, transfer, and input/output realizations (Equation (17)), exact Taylor–Neumann matrix series coefficients (Equation (16)), operator-norm power-series convergence, and the `s₀^ℓ` exponent-base counterexample. |
| `Papers/arxiv_2201_06518/BarycentricCaseC.lean` | §3.3 | Quadratic stiffness truncation `aaaCaseCQuadStiff`, MIMO resolvent 2-jet invariance, one-sided (`1 ≤ r ≤ 3`) and two-sided (`d ≤ 5`) `soa` moment matching for Case C transfer functions, and `Fin 2 → Fin 1` witness. |
| `Papers/arxiv_2201_06518/CompanionLyapunov.lean` | §3.4, §§4.2–4.3 | Companion descriptor realization `(compE, compA, compB, compD)`, Schur-complement determinant and transfer equivalence, dual generalized Lyapunov equations, Hurwitz Gramians, partitioned Cholesky factors, `C = 0` and unstable-eigenvalue obstructions, and exact rational `Fin 2` SPD witness. |
| `Papers/arxiv_2201_06518/BalancedTruncation.lean` | §3.4 | Truncated `Matrix.CompactSVD` algebra, all eight second-order balanced truncation formulas (Table 1: `v`, `fv`, `vpm`, `pm`, `pv`, `vp`, `p`, `so`), biorthogonality and Gramian diagonalizations, and Chahlaoui et al. companion structure recovery (Equation (18)). |
| `Papers/arxiv_2201_06518/DominantSubspace.lean` | §3.4, §4.1 | Dominant singular-subspace spectral error (`‖X - V Vᵀ X‖ = σ_{r+1}`) and rank recovery, one-sided Gramian SPD preservation, Equation (18) `S = W_p V_v` counterexample, and `Fin 2 → Fin 1` balanced truncation witness. |
| `Papers/arxiv_2201_06518/EvaluationMetrics.lean` | §§4.1–4.5 | `MORscore` normalizations (`φ_r`, `φ_ε`) and trapezoidal quadrature (`trapezoidal_integral`), continuous vs. sampled band-limited relative `L_∞` error and greedy vanishing, Case A/B `sp` derivative vanishing (`m ≥ 3`), and the six projection variants (`tsimag`, `tsreal`, `osimaginput`, `osrealinput`, `osimagoutput`, `osrealoutput`) with conjugate-pair `± i ω` Hermite interpolation. |

### Shared Prerequisite Modules Added in `PaperLib/`

- `PaperLib/NumericalAnalysis/ModelReduction/StructuredHermite/Basic.lean`: complex matrix
  Leibniz calculus, oblique Petrov–Galerkin frequency projectors, Beattie–Gugercin (2009)
  structured Hermite interpolation, and column realification `[Re V, Im V]`.
- `PaperLib/NumericalAnalysis/ModelReduction/StructuredHermite/BarycentricPencil.lean`:
  bidiagonal linear matrix pencil realizations of barycentric rational functions, determinant
  identity, and shifted resolvent Neumann series.
- `PaperLib/NumericalAnalysis/ModelReduction/StructuredHermite/SecondOrderKrylov.lean`:
  Bai–Su (2005) two-matrix second-order Krylov sequences/subspaces, shifted quadratic matrix
  pencils, and resolvent Taylor-jet invariance.
