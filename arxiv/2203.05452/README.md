# Formalization of `arXiv:2203.05452`

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Valentin Carlier and Florent Renac, *Invariant domain preserving high-order spectral discontinuous
> approximations of hyperbolic systems*, `arXiv:2203.05452` (`main.tex`).

## Formalization Notes

*Invariant domain preserving high-order spectral discontinuous approximations of hyperbolic systems*
by Valentin Carlier and Florent Renac (`main.tex`).

All declarations in `Papers/arxiv_2203_05452/` are scoped inside `namespace Papers.arxiv_2203_05452`.
Where the source preprint omits a regularity hypothesis or contains a sign/multiplicity slip, the
notes below record the exact source location, the mathematical obstruction, a compiling Lean
counterexample satisfying all remaining original hypotheses, and the sharp amended theorem alongside
valid general cases.

---

### Note A — Regularity of the Compact Cell $\kappa$ in Lemma 3.1

1. **Source location**: `main.tex`, Section 3.1, Lemma 3.1 (lines 418–430) and the first sentence
   of its proof (line 433: *"It is known that $(f, g) \mapsto \int_\kappa f(\mathbf{y})
   g(\mathbf{y})\,dV$ defines a scalar product on $\mathcal{C}^0(\kappa, \mathbb{R})$ and
   therefore on $\mathbb{P}_\kappa$"*).
2. **Mathematical counterexample**: Lemma 3.1 assumes only that $\kappa \subset \mathbb{R}^d$ is
   compact, $\mathbb{P}_\kappa \subset \mathcal{C}^0(\kappa, \mathbb{R})$ is finite-dimensional and
   contains $1_\kappa$, and $(\varpi_i^\kappa, \mathbf{y}_i^\kappa)_{1 \le i \le N_v}$ has positive
   weights $\varpi_i^\kappa > 0$ integrating products $\int_\kappa f g\,dV$ exactly on
   $\mathbb{P}_\kappa$. Take $d = 1$, $\kappa = [0, 1] \cup \{2\}$ (compact with positive Lebesgue
   measure $|\kappa| = 1$), $\mathbb{P}_\kappa = \{f_0 + c \mathbf{1}_{\{2\}}: f_0 \text{ constant},
   c \in \mathbb{R}\} \subset \mathcal{C}^0(\kappa, \mathbb{R})$ (since $\{2\}$ is clopen in
   $\kappa$), volume quadrature $N_v = 1$, $y_1 = 1/2 \in \kappa$, $\varpi_1 = 1 > 0$, and trace
   node $x_1 = 2 \in \kappa$. Because $\{2\}$ has Lebesgue measure $0$, $\int_\kappa f g\,dx =
   f(1/2) g(1/2)$ holds for all $f, g \in \mathbb{P}_\kappa$. Yet for $f = \mathbf{1}_{\{2\}} \in
   \mathbb{P}_\kappa$, $\langle f \rangle_\kappa = 0$, $f(y_1) = 0$, and $f(x_1) = 1$, so any
   identity $\langle f \rangle_\kappa = \nu_1 f(y_1) + \beta_1 f(x_1)$ forces $\beta_1 = 0$,
   contradicting $\beta_1 > 0$. The bilinear form $(f, g) \mapsto \int_\kappa f g\,dV$ is only
   positive-definite on $\mathcal{C}^0(\kappa, \mathbb{R})$ when every nonempty open subset of
   $\kappa$ has strictly positive measure.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2203_05452.NumericalAnalysis.not_exists_trace_quadrature_compact_isolated_point` in
   `Papers/arxiv_2203_05452/TraceQuadrature.lean`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2203_05452.NumericalAnalysis.exists_average_trace_quadrature_of_isOpenPosMeasure`
     and `Papers.arxiv_2203_05452.NumericalAnalysis.exists_cellAverage_trace_quadrature` in
     `Papers/arxiv_2203_05452/TraceQuadrature.lean` (assuming
     `[(Measure.comap Subtype.val μ).IsOpenPosMeasure]`, the exact necessary and sufficient
     condition for $\int_\kappa f^2\,d\mu = 0 \Rightarrow f = 0$ on $\mathcal{C}^0(\kappa)$).
   - `Papers.arxiv_2203_05452.NumericalAnalysis.exists_cellAverage_trace_quadrature_volume` in
     `Papers/arxiv_2203_05452/TraceQuadrature.lean` (specializing to Euclidean Lebesgue measure on
     any regular compact cell satisfying `closure (interior κ) = κ` and `(interior κ).Nonempty`,
     covering all polygonal, polyhedral, simplicial, and curvilinear hexahedral mesh elements).
   - `Papers.arxiv_2203_05452.NumericalAnalysis.exists_convex_trace_quadrature_of_separating`,
     `Papers.arxiv_2203_05452.NumericalAnalysis.sum_mul_eq_sum_modalTraceAlpha_of_orthonormal`, and
     `Papers.arxiv_2203_05452.NumericalAnalysis.sum_mul_eq_sum_modalTraceAlpha_of_integral_orthonormal`
     (Corollary 3.2) require no measure-theoretic hypothesis once discrete point separation or modal
     orthonormality holds.

---

### Note B — Continuity / Local Boundedness of $|\lambda|$ in Lemmas 3.3 and 3.5

1. **Source location**: `main.tex`, Section 3.2, Lemma 3.3 (lines 523–542) and its proof (lines
   600–605: *"the application $\mathbf{u} \mapsto \max_{1 \le k \le N_f} |\lambda|(\mathbf{u},
   \mathbf{u}_h^-(\mathbf{x}_k^\kappa), \mathbf{n}_k^\kappa) + \frac{1}{d(\mathbf{u}, \partial B)}$
   is continuous in the interior of $\mathcal{B}$ and is hence locally bounded around
   $\sum_{k=1}^{N_f} \tilde{\gamma}_k^\kappa \mathbf{u}_h^-(\mathbf{x}_k^\kappa)$"*), and
   analogously Section 3.5, Lemma 3.5 (lines 784–790).
2. **Mathematical counterexample**: Section 2.1 (Eqs. (2.2)–(2.3), lines 205–225) defines an
   invariant domain $\mathcal{B}$ relative to a maximum wave-speed bound $|\lambda|(\mathbf{u}_L,
   \mathbf{u}_R, \mathbf{n})$ without imposing continuity or local boundedness on $|\lambda|$, and
   monotonicity of invariant domains (`IsInvariantDomain.mono_waveSpeed`) allows replacing
   $|\lambda|$ by any larger function. Moreover, an invariant domain $\mathcal{B}$ need not be open
   (e.g. closed intervals $[a, b]$ or minimum-entropy sublevel sets $\mathcal{B}(s_0) = \{\mathbf{U}
   \in \Omega^a_d : s(\mathbf{U}) \ge s_0\}$), where $d(\mathbf{u}, \partial \mathcal{B}) = 0$ on
   $\partial \mathcal{B} \cap \mathcal{B}$. Taking $d = 1$, $\mathcal{B} = \mathbb{R}$ (as well as
   every closed interval $[a, b]$), $f(u) = u$, $N_f = 2$ with $s = (1/2, 1/2)$, $n = (-1, 1)$ (closed
   surface), and $u^- = (0, 2)$ gives boundary-weighted average $u_0^\star = 1$ and
   pseudo-equilibrium state $u^\star(\lambda) = 1 - \lambda^{-1} \ne 1$ for every $\lambda > 0$.
   Defining the valid wave-speed bound $|\lambda|(u_L, u_R, n) = \max(1, 2 / |u_L - 1|)$ for
   $u_L \ne 1$ and $1$ at $u_L = 1$ preserves both $\mathbb{R}$ and every $[a, b]$ as invariant
   domains, yet $|\lambda|(u^\star(\lambda), u_k^-, n_k) = \max(1, 2\lambda) \ge 2\lambda > \lambda$
   for all $\lambda > 0$ (matching $2\lambda$ for $\lambda \ge 1/2$ and $1 > \lambda$ for
   $0 < \lambda < 1/2$), so no finite pair $(u^\star, \lambda^\star > 0)$ can satisfy Eqs. (3.13)
   and (3.14).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2203_05452.NumericalAnalysis.not_exists_pseudoEquilibrium_of_unbounded_waveSpeed` in
   `Papers/arxiv_2203_05452/PseudoEquilibrium.lean`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2203_05452.NumericalAnalysis.exists_pseudoEquilibrium_of_ray_bounded`,
     `Papers.arxiv_2203_05452.NumericalAnalysis.exists_pseudoEquilibrium_of_continuousWithinAt`, and
     `Papers.arxiv_2203_05452.NumericalAnalysis.exists_pseudoEquilibrium_of_continuousOn` in
     `Papers/arxiv_2203_05452/PseudoEquilibrium.lean` (requiring only `ContinuousWithinAt` at the
     boundary-weighted average $\bar{u}_0 \in \mathcal{B}$ or `ContinuousOn` on $\mathcal{B}$, with
     no openness assumption on $\mathcal{B}$).
   - `Papers.arxiv_2203_05452.NumericalAnalysis.tendsto_dyadicPseudoState` (Eq. (3.17)),
     `Papers.arxiv_2203_05452.NumericalAnalysis.exists_localPseudoEquilibrium_of_continuousOn`
     (Lemma 3.5), `Papers.arxiv_2203_05452.NumericalAnalysis.tendsto_fastSeq_of_continuousOn_segment`
     (Eq. (3.26)), and
     `Papers.arxiv_2203_05452.NumericalAnalysis.tendsto_localFastSeq_of_continuousOn_convexHull`
     (Eq. (3.29)).
   - For the compressible Euler system,
     `Papers.arxiv_2203_05452.CompressibleEuler.continuousOn_eulerAcousticWaveSpeed_left` and
     `Papers.arxiv_2203_05452.CompressibleEuler.euler_exists_localPseudoEquilibrium` in
     `Papers/arxiv_2203_05452/CompressibleEulerIDP.lean` discharge this continuity hypothesis
     unconditionally on `eulerAdmissibleSet d`.

---

### Notes C.1 & C.2 — Scaling Parameter Convention and Multi-Constraint Reduction in Section 3.4

1. **Source location**: `main.tex`, Section 3.4, Eq. (3.25) (lines 692–699) and the multi-constraint
   sentence on line 701.
2. **Mathematical counterexamples**:
   - **Note C.1 (damping parameterization vs `max` in lines 693–699)**: Lines 693–699 write
     $\tilde{\mathbf{u}}_h^{(n+1)} = (1 - \theta_\kappa) \mathbf{u}_h^{(n+1)} + \theta_\kappa
     \langle \mathbf{u}_h^{(n+1)} \rangle_\kappa$ together with
     $\theta_\kappa = \min_{\mathbf{z}} \max\{0 \le t \le 1: \psi((1 - t)\mathbf{u}_h(\mathbf{z})
     + t \langle \mathbf{u}_h^{(n+1)} \rangle_\kappa) \ge m_\kappa^\psi\}$. Because
     $\psi(\langle \mathbf{u}_h^{(n+1)} \rangle_\kappa) \ge m_\kappa^\psi$ always holds by
     Eq. (3.24), $t = 1$ belongs to the admissible set at every node $\mathbf{z}$! Consequently,
     $\max$ evaluates identically to $t = 1$ at every node, forcing $\theta_\kappa = 1$ and
     $\tilde{\mathbf{u}}_h^{(n+1)} \equiv \langle \mathbf{u}_h^{(n+1)} \rangle_\kappa$ —
     destroying high-order accuracy even on smooth affine profiles that already strictly satisfy
     $\psi(\mathbf{u}_h(\mathbf{z})) > m_\kappa^\psi$. In Zhang–Shu scaling limiters, either one
     uses the retention parameterization $\tilde{\mathbf{u}} = (1 - \theta)\langle \mathbf{u}\rangle
     + \theta \mathbf{u}$ with $\max t$ (`sSup`) and $\min$ across nodes/constraints, or
     equivalently the damping parameterization $(1 - \vartheta)\mathbf{u} + \vartheta \langle
     \mathbf{u}\rangle$ with $\min t$ (`sInf`, $\vartheta = 1 - \theta$).
   - **Note C.2 (taking `min` instead of `max` of damping parameters across multiple constraints on
     line 701)**: Even if one fixes Note C.1 within the damping parameterization
     $(1 - \vartheta)\mathbf{u} + \vartheta \langle \mathbf{u}\rangle$ by using minimal damping
     $\vartheta(\psi_i) = \inf\{t \in [0, 1]: \psi_i((1 - t)\mathbf{u} + t\langle\mathbf{u}\rangle)
     \ge m^{\psi_i}\}$, line 701 prescribes $\vartheta_\kappa = \min_i \vartheta_\kappa(\psi_i)$.
     Smaller damping $\vartheta$ moves closer to the unlimited state $\mathbf{u}$, not the safe cell
     average $\langle \mathbf{u}\rangle$! On $E = \mathbb{R} \times \mathbb{R}$ with
     $\mathcal{B} = \mathbb{R}^2$, cell average $\langle u \rangle = (1, 1)$, single node
     $u(0) = (-1, 1)$, quasiconcave coordinate functionals $\psi_0 = \mathrm{fst}$ and
     $\psi_1 = \mathrm{snd}$, and lower bounds $m = (0, 0)$, the minimal feasible damping factors
     are $\vartheta_0 = 1/2$ and $\vartheta_1 = 0$; taking $\vartheta = \min(1/2, 0) = 0$ leaves
     $\tilde{u}(0) = (-1, 1)$ unchanged, violating $\psi_0(\tilde{u}(0)) = -1 < 0 = m_0$. Under
     damping $(1 - \vartheta)\mathbf{u} + \vartheta\langle\mathbf{u}\rangle$, one must take
     $\max_i \vartheta_\kappa(\psi_i)$; under retention
     $(1 - \theta)\langle\mathbf{u}\rangle + \theta\mathbf{u}$, one takes $\min_i \theta_\kappa(\psi_i)$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2203_05452.NumericalAnalysis.literal_paper_limiter_collapses_to_cell_average` and
     `Papers.arxiv_2203_05452.NumericalAnalysis.literal_paper_limiter_destroys_affine_profile` in
     `Papers/arxiv_2203_05452/QuasiconcaveLimiter.lean` (Note C.1).
   - `Papers.arxiv_2203_05452.NumericalAnalysis.literal_min_damping_fails_multi_constraint` in
     `Papers/arxiv_2203_05452/QuasiconcaveLimiter.lean` (Note C.2).
4. **Sharp amended theorems**:
   - Retention formulation (`entropyScalingPath uBar u θ = fun z ↦ (1 - θ) • uBar + θ • u z` with
     `sSup` over $t \in [0, 1]$ and `Finset.inf'` over nodes and constraints):
     `nodalQuasiconcaveTheta`, `singleQuasiconcaveTheta`, `multiQuasiconcaveTheta`,
     `multiQuasiconcaveTheta_eq_one_of_le`, `multiQuasiconcaveTheta_mem_and_le_of_usc`, and
     `multiQuasiconcaveTheta_mem_and_le_of_continuousOn` in
     `Papers/arxiv_2203_05452/QuasiconcaveLimiter.lean`.
   - Dual damping formulation (`(1 - ϑ) • u z + ϑ • uBar` with `sInf` over $t \in [0, 1]$ and
     `Finset.sup'` over nodes and constraints, satisfying $\vartheta = 1 - \theta$):
     `one_sub_nodalQuasiconcaveTheta_eq_sInf`, `multiQuasiconcaveDamping`,
     `multiQuasiconcaveDamping_def`, `multiQuasiconcaveDamping_eq_sup'_sInf`,
     `damping_comb_eq_entropyScalingPath_apply`, and `damping_comb_eq_entropyScalingPath` in
     `Papers/arxiv_2203_05452/QuasiconcaveLimiter.lean`.

---

### Note D — Boundary Multiplicity Weights of Hexahedral DGSEM in Dimension $d \ge 4$ (Section 4.2, line 941)

1. **Source location**: `main.tex`, Section 4.2, lines 843–858 and lines 934–941: after setting up
   tensor-product hexahedral DGSEM on $[-1, 1]^d$ for arbitrary spatial dimension $d \ge 1$ and
   polynomial degree $p \ge 1$, line 941 defines the modified surface trace weights by three cases:
   $\tilde{\omega}_i^f J_\kappa(\mathbf{x}_i^\kappa) = \frac{1}{d} \omega_j^V
   J_\kappa(\mathbf{y}_j^\kappa)$ at vertices, $\frac{1}{d - 1} \omega_j^V
   J_\kappa(\mathbf{y}_j^\kappa)$ on edges, and $\omega_j^V J_\kappa(\mathbf{y}_j^\kappa)$
   otherwise.
2. **Mathematical counterexample**: A tensor-product GLL node
   $\xi_{\mathbf{i}} = (\xi_{i_1}, \dots, \xi_{i_d}) \in [-1, 1]^d$ having exactly $m$ coordinates in
   $\{-1, +1\}$ (`dgsemBoundaryMultiplicity`) lies on the intersection of $m$ boundary facets of
   $[-1, 1]^d$ (a $(d - m)$-face) and is visited $m$ times in the facet sum $\sum_{i=1}^{N_f}$. In
   dimensions $1 \le d \le 3$, every boundary multiplicity $1 \le m \le d$ belongs to
   $\{d, d - 1, 1\}$, so the three-branch rule equals $1 / m$ everywhere. For $d \ge 4$ and $p \ge 2$,
   however, a node on a $(d - m)$-ridge with $2 \le m \le d - 2$ (for example, $d = 4, p = 2$ at
   $\mathbf{i} = (0, 0, 1, 1)$ where $\xi_{\mathbf{i}} = (-1, -1, 0, 0)$ has $m = 2 \notin \{4, 3, 1\}$)
   is neither a $0$-dimensional vertex ($m = 4$) nor a $1$-dimensional edge ($m = 3$), so the literal
   "else" branch assigns factor $1$ instead of $1 / 2$ on both incident facets, over-counting that
   node's volume weight twice and violating both the cell-average decomposition (lines 936–937) and
   the unit-sum identity Eq. (3.4) ($1 < \sum \nu_i^\kappa + \sum \beta_k^\kappa$).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2203_05452.NumericalAnalysis.not_dgsem_literal_three_branch_exact_dim4` in
   `Papers/arxiv_2203_05452/SpectralSchemes.lean`.
4. **Sharp amended theorems**:
   - `dgsemTildeWeight`, `dgsem_volume_sum_eq_interior_add_tilde`,
     `dgsemCellAverage_eq_interior_add_tilde`, `dgsem_trace_quadrature_weights`, and
     `dgsem_idp_of_cfl` in `Papers/arxiv_2203_05452/SpectralSchemes.lean` (dividing by the exact
     facet multiplicity `dgsemBoundaryMultiplicity`, valid for all $d \ge 1$ and $p \ge 1$).
   - `dgsemTildeWeight_eq_threeBranch_of_le_three` in `Papers/arxiv_2203_05452/SpectralSchemes.lean`
     (proving exact agreement with the paper's three-branch formula in all dimensions $1 \le d \le 3$).

---

### Benign Typographical Notes (No Repair Hypothesis Required)

- **Section 2.1, Eq. (2.3) (line 211) & Section 2.2, Eq. (2.5) (line 255)**: The right-hand sides
  write $\Delta t$ where the self-similar ratio $\tau = \Delta t / h$ is intended (explicitly
  clarified on line 224: *"provided the CFL condition $\tau |\lambda|(\mathbf{u}_L, \mathbf{u}_R,
  \mathbf{n}) \le \frac{1}{2}$ is satisfied, with $\tau = \Delta t / h$"*); formalized cleanly in
  terms of $\tau = \Delta t / h$ in `riemannFanAvg` and proved equal to the spacetime slab average
  over $[-h/2, h/2]$ in `slab_integral_eq_riemannFanAvg`.
- **Section 2.2, Proof of Lemma 2.5 (line 324)**: Line 324 writes $h_{\mathcal{W}^b}(\mathbf{u},
  \mathbf{u}_R, \mathbf{n})$ when citing Eq. (2.7b) for the right-interface update with left state
  $\mathbf{u}_L$ and right state $\mathbf{u}$, where $h_{\mathcal{W}^b}(\mathbf{u}_L, \mathbf{u},
  \mathbf{n})$ is meant; formalized with exact left/right argument order in
  `SatisfiesRightInterfaceIDP` and `mixed_flux_rusanov_update_mem`.
- **Section 3.3, Eq. (3.23) (line 675), Section 4.1, Eq. (4.4) (line 825), & Section 4.2, Eq. (4.6)
  (line 951)**: The displayed CFL formulas abbreviate $|\lambda|(\mathbf{u}_h^-, \mathbf{u}_h^+)$
  omitting the third outward-normal argument $\mathbf{n}_k^\kappa$ from Eq. (3.19); all Lean
  theorems include the explicit unit normal `n k` / `dgsemOutwardNormal Ja k`.

## Source & Attribution

- **Title**: *Invariant domain preserving high-order spectral discontinuous approximations of hyperbolic systems*
- **Author(s)**: Valentin Carlier, Florent Renac
- **Copyright**: Copyright © 2022 Valentin Carlier, Florent Renac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05452 (`arXiv:2203.05452`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Highlights

- **standard Lean axioms, zero `sorry`, zero custom axioms**: Every theorem across Sections 1–5 of the
  paper is proved unconditionally from standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Layer 3 `PaperLib` integration**: Reuses
  `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyFlux`,
  `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyScaling` (`entropyScalingPath`),
  `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`
  (`shuOsherStages`, `shuOsherRK3Tableau`), `PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor`
  (Gauss–Lobatto–Legendre quadrature, differentiation matrices, and curvilinear discrete metric
  identities `SatisfiesMetricIdentities`), and `PaperLib.Analysis.CompressibleEuler.EntropyPair`
  (`eulerAdmissibleSet`, `eulerFlux`, `eulerPressureOfCons`, `tadmorEntropy`).
- **Unconditional multi-dimensional Compressible Euler IDP theorem**: Rather than assuming invariant
  domains of the compressible Euler system as an external black box, `CompressibleEulerIDP.lean`
  proves unconditionally in arbitrary spatial dimension $d \in \mathbb{N}$ for every adiabatic index
  $\gamma > 1$ that `eulerAdmissibleSet d` ($\rho > 0$, $\rho e > 0$) is a convex invariant domain
  under the explicit acoustic wave-speed bound `eulerAcousticWaveSpeed`, that minimum-entropy sets
  `eulerMinEntropySet d γ Cv s₀` are convex, and that $(\rho, \rho e, s)$ are simultaneously
  quasiconcave and continuous on `eulerAdmissibleSet d`.
- **Counterexamples and sharp amended theorems**: Four localized slips in the source preprint
  (isolated points in Lemma 3.1, unbounded/discontinuous wave speeds in Lemmas 3.3 & 3.5, limiter
  sign/duality in Eq. (3.25), and $d \ge 4$ codimension-$r$ ridge multiplicities in Section 4.2)
  are accompanied by compiling counterexamples and sharp amended theorems documented in
  `## Formalization Notes`.

## Module Layout

| Module | Scope (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`RiemannSolver.lean`](Papers/arxiv_2203_05452/RiemannSolver.lean) | Sections 1, 2.1, 2.2, 3.2 (Rusanov) | `IsEntropyFluxPairOn`, `SatisfiesDistributionalEntropyIneq`, `riemannFanAvg`, `slab_integral_eq_riemannFanAvg`, `IsInvariantDomain`, `SatisfiesInterfaceIDP`, `IsApproxRiemannSolver`, `IsIDPARS`, `mixed_flux_rusanov_update_mem`, `rusanovDirFlux`, `rusanovARS` |
| [`TraceQuadrature.lean`](Papers/arxiv_2203_05452/TraceQuadrature.lean) | Section 3.1 (Lemma 3.1, Corollary 3.2), Remark 3.3 | `exists_convex_trace_quadrature_of_separating`, `exists_average_trace_quadrature_of_isOpenPosMeasure`, `exists_cellAverage_trace_quadrature`, `exists_cellAverage_trace_quadrature_volume`, `not_exists_trace_quadrature_compact_isolated_point`, `modalTraceAlpha`, `modalTraceEpsilon`, `sum_mul_eq_sum_modalTraceAlpha_of_orthonormal`, `sum_mul_eq_sum_modalTraceAlpha_of_integral_orthonormal`, `modal_trace_s_div_beta_eq_sup'` |
| [`QuasiconcaveLimiter.lean`](Papers/arxiv_2203_05452/QuasiconcaveLimiter.lean) | Section 3.1 (SSPRK), Section 3.4 (Eqs. (3.24), (3.25)) | `shuOsherStages_mem_convex`, `shuOsherRK3_mem_convex`, `cellQuasiconcaveBound`, `multiQuasiconcaveTheta`, `multiQuasiconcaveDamping`, `multiQuasiconcaveTheta_mem_and_le_of_continuousOn`, `literal_paper_limiter_collapses_to_cell_average`, `literal_min_damping_fails_multi_constraint` |
| [`PseudoEquilibrium.lean`](Papers/arxiv_2203_05452/PseudoEquilibrium.lean) | Sections 3.1 (Eq. (3.11)), 3.2 (Lemma 3.3), 3.3 (Theorem 3.4, Eq. (3.23)) | `SatisfiesSurfaceClosure`, `pseudoEquilibriumState`, `exists_pseudoEquilibrium_of_continuousWithinAt`, `exists_pseudoEquilibrium_of_continuousOn`, `tendsto_dyadicPseudoState`, `faceIDPUpdate`, `cellAverage_mem_invariantDomain_of_local_cfl`, `cellAverage_mem_invariantDomain_of_cfl`, `cellAverage_mem_invariantDomain_of_modal_cfl` |
| [`PseudoEquilibriumLocal.lean`](Papers/arxiv_2203_05452/PseudoEquilibriumLocal.lean) | Section 3.5 (Eqs. (3.26), (3.29), Lemma 3.5) | `fastInitialLambda1`, `fastTheta`, `fastSeqState`, `tendsto_fastSeq_of_continuousOn_segment`, `localPseudoEquilibriumState`, `exists_localPseudoEquilibrium_of_continuousOn`, `tendsto_localFastSeq_of_continuousOn_convexHull`, `burgers_pseudoEquilibrium_cfl_witness` |
| [`SpectralSchemesCore.lean`](Papers/arxiv_2203_05452/SpectralSchemesCore.lean) | Sections 4.0, 4.1 (Modal DG), 4.2 core (DGSEM) | `spectralExpansion`, `spectralEulerUpdate`, `modalDGResidual`, `modalDG_cellAverage_eq_const_mode`, `modalDGResidual_freeStream_eq_zero`, `modalDG_idp_of_cfl`, `modalDG_exists_pseudoEquilibrium_and_idp`, `finFunctionFinEquiv_update`, `DGSEMFacet`, `dgsemRefBasis`, `dgsemResidual`, `dgsem_satisfiesSurfaceClosure_of_metricIdentities`, `dgsemCellAverage_eulerUpdate_eq` |
| [`SpectralSchemes.lean`](Papers/arxiv_2203_05452/SpectralSchemes.lean) | Sections 4.2–4.3 (Eq. (4.6), Note D, curvilinear witnesses) | `dgsemBoundaryMultiplicity`, `card_filter_dgsemFacetNode_eq_multiplicity`, `dgsemInteriorWeight`, `dgsemTildeWeight`, `dgsem_trace_quadrature_weights`, `dgsemTildeWeight_eq_threeBranch_of_le_three`, `not_dgsem_literal_three_branch_exact_dim4`, `dgsem_sVol_div_tildeWeight_eq`, `dgsemFaceUpdate`, `dgsem_idp_of_cfl`, `dgsem_exists_pseudoEquilibrium_and_idp`, `dgsem_shearMetric2D_curvilinear_witness` |
| [`CompressibleEulerIDP.lean`](Papers/arxiv_2203_05452/CompressibleEulerIDP.lean) | Section 5 (Eq. (5.1), lines 986–990, Table 5.1) | `eulerPhysicalSpecificEntropy`, `eulerVolumetricEntropy`, `isEntropyFluxPairOn_eulerVolumetricEntropy`, `eulerMinEntropySet`, `convex_eulerMinEntropySet`, `eulerAcousticWaveSpeed`, `isInvariantDomain_eulerAdmissibleSet`, `eulerLimiterFunc`, `euler_highOrder_idp_step_and_limiter`, `sod_euler_idp_limiter_witness` |

Umbrella entrypoint: [`Papers/arxiv_2203_05452.lean`](Papers/arxiv_2203_05452/).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2203_05452'
```
