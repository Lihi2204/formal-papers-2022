# Modelling Polarity-Driven Laminar Patterns in Bilayer Tissues with Mixed Signalling Mechanisms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2209.06753v2` inside `namespace Papers.arxiv_2209_06753`.

## Source & Attribution

- **Title**: *Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling mechanisms*
- **Author(s)**: Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley
- **Copyright**: Copyright © 2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06753 (`arXiv:2209.06753v2`); arXiv math.DS (2022-09-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: All mathematical definitions, examples, remarks, lemmas, theorems, and corollaries across Sections 2.1–2.2, Sections 3.1–3.4, Appendix A, and Appendix C of `arXiv:2209.06753v2` are formalized, together with exact parameter verifications for Appendix B Table 1 and analytical laminar spectral minimality for the two non-bipartite bilayer families $\mathcal{G}_1$ `(2, 2, 2, 2)` and $\mathcal{G}_3$ `(2, 4, 2, 4)` from Appendix B Table 2 used in Example 3.2.
- **Numerical simulation boundary**: Numerical MATLAB `ode15s` integration tolerances, random initial-condition sampling, Voronoi diagram plotting procedures, and the numerical `eig` eigenvalue-ordering experiments for $\mathcal{G}_2$ `(2, 3, 2, 3)` and $\mathcal{G}_4$ `(4, 3, 4, 3)` in Appendix B (the ODE numerical methods subsection, Table 2, and Figure 7) are computational/numerical experiments rather than analytical theorems; the underlying ODE vector fields, parameter regimes, steady-state brackets, Jacobian entries, instability criteria, and contrasting laminar steady states for those parameter sets (as well as exact analytical spectra for $\mathcal{G}_1$ and $\mathcal{G}_3$) are proved in `CrosstalkExample.lean`, `CrosstalkRegimes.lean`, `BipartiteSpectralGap.lean`, and `SpectralAndGlobal.lean`.
- **Statement discrepancies and repairs**: Five statement discrepancies in `arXiv:2209.06753v2` (concerning the converse branch condition in Lemma 2.1, multidimensional Jacobian uniqueness in Lemma 2.2, the `k = 1` Lipschitz boundary in Remark 2.1, off-diagonal Jacobian row sums versus Kamke's Type K condition in Lemma 3.1 / Theorem 3.1 / Lemma 3.6 / Theorem 3.2, and period-2 bipartite factors in Lemma 3.4) are documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples in `ErrataCounterexamples.lean` and `ErrataMonotoneCounterexamples.lean` and sharp repaired theorems.

## Module Map

### Paper Modules (`Papers/arxiv_2209_06753/`)

| Module | Contents |
| :--- | :--- |
| `InterwovenMatrix.lean` | Section 2.1 & Appendix A: `interwovenMatrix`, row-stochasticity, Example 2.1 (`example_interweave_mats`), stride permutation conjugation to `blockDiagonal' W` (Lemma A.1), non-irreducibility, characteristic polynomial, spectrum, inverse, trace, determinant, and Perron root `perronRoot_interwovenMatrix` (Lemma A.2), and matrix powers `interwovenMatrix_pow` (Lemma A.3). |
| `BilayerModel.lean` | Sections 2.1–2.2 & Section 3 carriers: `IOSystem`, `outputVec`, `inputVec`, `vectorField`, `stackedTransfer`, `auxiliaryMap`, `auxiliaryVectorField`, `IsConnectivityMatrix`, `bilayerBlockMatrix`, `bilayerAdjMatrix`, 2D periodic contact bilayer `exampleContactBilayer` (Example 2.2), steady-state equivalence (Lemma 2.1), Brouwer fixed-point existence and mean-value / Banach contraction uniqueness of homogeneous steady states (Lemma 2.2, Remark 2.1), competitive sign patterns `HasSignPatternS1` / `HasSignPatternS2`, and equitable bilayer quotient matrices `reducedBilayerMatrix`, `polarityFraction`, `laminarEigenvalue`, and `reducedInterwovenMatrix`. |
| `HSSInstability.lean` | Section 2.2: Fréchet derivative `IOSystem.hasFDerivAt_vectorField_homogeneousVec` of the global IO vector field at a homogeneous steady state, simultaneous orthogonal/unitary diagonalization of commuting channel matrices and mode-pencil stability equivalence `isHurwitzStable_globalJacobian_iff_of_simultaneous_diag` (Lemma 2.3), determinant parity sign condition for Hurwitz matrices (Lemma 2.4), determinant instability criteria `exists_pos_eigenvalue_globalJacobian_of_det_one_sub_neg` and `exists_pos_eigenvalue_globalJacobian_of_prod_roots_neg` (Theorem 2.1), and SISO / DIDO instability corollaries (Corollary 2.1). |
| `QuotientLaminar.lean` | Sections 3.1–3.2: Type K and irreducible Metzler monotone comparison wrappers and `S₁ ↔ S₂` conjugation `hasSignPatternS2_altSignDiag_conj_iff` (Lemmas 3.1–3.2), semi-regular equitable partition `isEquitablePartition_bilayerAdjMatrix_of_semiRegular` and contrasting steady-state lifting `IOSystem.contrasting_steadyState_lift_reducedBilayerMatrix`, upper-triangular similarity and spectrum of `reducedInterwovenMatrix a b * (1 ⊗ₖ B)` without channel commutativity (Lemma 3.3), irreducibility of `interwovenMatrix W * cellBlockDiag Q` under positive diagonal entries on `W` or `Q` (Lemma 3.4), and laminar steady-state convergence in cooperative quotient regimes with bilayer lifting (Theorem 3.1). |
| `BipartiteSpectralGap.lean` | Section 3.3 & Appendix C: bipartite spectral symmetry about `0`, row-stochastic spectral bounds in `[-1, 1]`, non-minimality `bipartite_laminarEigenvalue_not_isLeast_and_ne_sInf` of the laminar quotient eigenvalue on bipartite bilayers (Lemma 3.5), non-bipartite staggered contact bilayer `staggeredContactBilayer` attaining the laminar spectral minimum when `4 * w₁ ≤ w₂`, symmetric biadjacency characteristic-polynomial factorization, and spectral gaps `(lam₂, -lam₂)` about `0` for `exampleContactBilayer` (2D) and `exampleContactBilayer3D` (3D) (Lemma C.1 and Theorem C.1). |
| `SpectralAndGlobal.lean` | Sections 3.3–3.4: non-bipartite staggered diffusive bilayer `staggeredDiffusiveBilayer` attaining the laminar spectral minimum when `2 * w₁ ≤ w₂`, laminar eigenvector lift `mulVec_bilayerLiftMatrix_reducedLaminarEigenvector`, block-transformed large-scale auxiliary Jacobian `bilayerSignDiag_conj_auxiliaryJacobian` and off-diagonal row-sum identity, pure-interlayer Metzler / irreducible-Metzler cooperativity and global laminar convergence, and flow invariance `auxiliaryVectorField_bilayerLiftState` / `IOSystem.vectorField_bilayerLiftState` on the equitable laminar subspace (Lemma 3.6 and Theorem 3.2). |
| `CrosstalkExample.lean` | Example 3.1: three-component DIDO Hill lateral-inhibition / diffusive-crosstalk kinetics `crosstalkIOSystem`, unique intracellular steady-state map `crosstalkSteadyMap` and homogeneous steady state `crosstalkHSS`, exact characteristic roots `-1, -1 ± i √r` and Hurwitz stability of `crosstalkJacobianA`, Fréchet certification of `crosstalkTransfer` and `HasSignPatternS1` on `crosstalkTransferJacobian`, DIDO instability characterization, and planar best-response construction `exists_contrasting_laminar_steadyState_crosstalk` of contrasting laminar steady states. |
| `CrosstalkRegimes.lean` | Examples 3.1–3.2 & Appendix B Table 1: rational enclosures for `tableOneParams`, Figure 5 unstable `(0.6, 0.02)` and stable `(1.5, 0.15)` polarity regimes, and verification of the 60-cell non-bipartite bilayer `sixtyCellBilayerGraph` (`sixtyCellDiffusionGraph`, `sixtyCellContactGraph`) at `(0.4, 0.1)`. |
| `ErrataCounterexamples.lean` | Explicit finite-dimensional counterexamples on `IOSystem` and `IsConnectivityMatrix` establishing sharpness boundaries for the Section 2.2 steady-state and contraction discrepancies (Items 1–3 of [Formalization Notes](#formalization-notes)). |
| `ErrataMonotoneCounterexamples.lean` | Explicit finite-dimensional counterexamples on `IOSystem`, `reducedBilayerMatrix`, `exampleContactBilayer`, `staggeredContactBilayer`, and `ODE.IsTypeKOn` establishing sharpness boundaries for the Section 3 monotone-dynamics and interwoven-product discrepancies (Items 4–5 of [Formalization Notes](#formalization-notes)). |

### Reusable `PaperLib/` Prerequisite Leaves Added

- `PaperLib/Analysis/Matrix/SimultaneousDiagonalization.lean`: simultaneous unitary and orthogonal diagonalization of pairwise commuting families of Hermitian and real symmetric matrices, together with Kronecker-sum pencil diagonalization `(I_N ⊗ A + ∑_k W_k ⊗ D_k)`.
- `PaperLib/Analysis/ODE/TypeKComparison.lean`: cross-cut and quiver characterizations of `Matrix.IsIrreducibleMetzler` (extending `PaperLib.LinearAlgebra.Matrix.MetzlerPerron`), Kamke's Type K quasimonotone condition (`ODE.IsTypeKOn`), equivalence between `ODE.IsTypeKOn` and `Matrix.IsMetzler` Jacobians on open sets, forward differential inequalities, and order-interval trapping.
- `PaperLib/Analysis/ODE/CooperativeMonotone.lean`: strong chronological order preservation (`ODE.lt_of_forall_isIrreducibleMetzler`) for `C¹` systems with irreducible Metzler Jacobians, monotone and strictly monotone trajectories from nonnegative/nonpositive initial velocity cones, equilibrium limit characterization, and global forward convergence in compact order intervals.

## Formalization Notes

This section records five mathematical statement discrepancies encountered while formalizing
Joshua W. Moore, Trevor C. Dale, and Thomas E. Woolley, *"Modelling polarity-driven laminar
patterns in bilayer tissues with mixed signalling mechanisms"*, `arXiv:2209.06753v2`
(`polar_patterns_mixed_D2.tex`, 2022-09-14). For each item, a compiling finite-dimensional
counterexample on the paper's canonical `IOSystem`, `IsConnectivityMatrix`, bilayer quotient, and
Kamke monotonicity carriers is provided in `Papers/arxiv_2209_06753/ErrataCounterexamples.lean` and
`Papers/arxiv_2209_06753/ErrataMonotoneCounterexamples.lean`, together with the corresponding
repaired statement proved under standard Lean axioms.

---

### 1. Converse Steady-State Correspondence When $r < n$ (Lemma 2.1)

- **Source location**: Section 2.2, Lemma 2.1 (`polar_patterns_mixed_D2.tex`, lines 358–373,
  specifically line 372).
- **Source statement**: Assume that for every $u_0 \in \mathbb{R}^r$, $f(x, u_0) = 0$ admits a
  steady-state map $x^* = S(u_0)$ with $T(u_0) := h(S(u_0))$. The converse half of Lemma 2.1 states
  that if $S : \mathbb{R}^r \to \mathbb{R}^n$ is injective and $x^*$ is a steady state of the IO
  system (2.1) with $u^* := (W_1 \diamond \dots \diamond W_r) H(x^*)$, then $u^*$ is a steady state
  of the auxiliary map $u = (W_1 \diamond \dots \diamond W_r) T(u)$.
- **Discrepancy**: When $1 \le r < n$, injectivity of the branch $S : \mathbb{R}^r \to \mathbb{R}^n$
  does not force every zero $x$ of $f(\cdot, u_0) = 0$ to lie in $\mathrm{im}(S)$. A second branch
  of intracellular equilibria $f(x^*_i, u^*_i) = 0$ outside $\mathrm{im}(S)$ can have output
  $h(x^*_i) \ne h(S(u^*_i)) = T(u^*_i)$, so $u^*$ fails the auxiliary fixed-point equation even when
  both equilibrium branches are locally Hurwitz-stable.
- **Counterexample**: `Papers.arxiv_2209_06753.counterexample_lemma_aux_ss_injective` constructs a
  two-cell system (`Cell = Fin 2`, `State = Fin 2`, `Chan = Fin 1`, so $1 \le r < n$) with a
  symmetric row-stochastic irreducible connectivity matrix, $C^2$ kinetics and output maps, a
  globally injective $C^2$ branch $S(u) = (u_0, 0)$ with Hurwitz-stable intracellular Jacobians
  $\mathrm{diag}(-1, -2)$ on both equilibrium branches, and a nonnegative homogeneous steady state
  $x^* \ge 0$ whose input $u^*$ does not satisfy `auxiliaryMap W T u* = u*`.
- **Formalized repair**: `IOSystem.eq_and_auxiliaryMap_eq_of_isSteadyState` and
  `IOSystem.transfer_fixedPt_of_isHomogeneousSteadyState` (`BilayerModel.lean`) replace injectivity
  of $S$ by fiberwise uniqueness of the intracellular root ($\forall u\, x,\; f(x, u) = 0 \to x =
  S(u)$), which holds in Example 3.1 (`existsUnique_crosstalkSteadyState` in
  `CrosstalkExample.lean`).

---

### 2. Multidimensional Root Uniqueness and Multiple Homogeneous Steady States (Lemma 2.2)

- **Source location**: Section 2.2, Lemma 2.2 (`polar_patterns_mixed_D2.tex`, lines 377–405).
- **Source statement**: Under bounded nonnegative outputs $h : \mathbb{R}_{\ge 0}^n \to Y \subset
  \mathbb{R}_{\ge 0}^r$, Lemma 2.2 asserts that if $\partial f(x, u_0)/\partial x$ is nonsingular at
  every $x \in X \subseteq \mathbb{R}_{\ge 0}^n$, then for every $u_0 \in U$ there is a unique root
  $x^* \in X$ of $f(x, u_0) = 0$ and the IO system admits a unique homogeneous steady state. The
  proof (lines 387–396) applies the scalar mean value theorem row-by-row and factors out a single
  matrix $\partial f(\xi, u_0)/\partial x$.
- **Discrepancy**:
  1. In dimension $n \ge 2$, the coordinatewise mean value theorem evaluates distinct rows of
     $\partial f/\partial x$ at potentially distinct intermediate points $\xi^{(1)}, \dots,
     \xi^{(n)}$; pointwise invertibility of $\partial f(x, u_0)/\partial x$ on a convex compact box
     $X \subset \mathbb{R}_{\ge 0}^2$ with nonempty interior does not prevent multiple solutions of
     $f(x, u_0) = 0$ (Gale–Nikaido counterexample family).
  2. Even when $x = S(u_0)$ is globally unique for every $u_0$ and $\partial f/\partial x$ is
     everywhere constant and Hurwitz-stable, Brouwer's fixed-point theorem gives existence of a
     fixed point $T(u_0) = u_0$ on the compact box $U$ without uniqueness when $T$ is a bounded
     sigmoidal transfer map with multiple intersections with the diagonal.
- **Counterexamples**:
  - `Papers.arxiv_2209_06753.counterexample_lemma_exist_uni_HSS_invertible_jacobian` exhibits a
    two-cell `IOSystem` with $C^2$ maps, bounded positive output $h$, globally injective $C^2$
    branch $S$, and $X = [0, 2] \times [0, 2\pi] \subset \mathbb{R}_{\ge 0}^2$ (with nonempty
    interior) on which $\det(\partial f / \partial x) = e^{2 x_0} > 0$ everywhere while
    $f(\cdot, u_0) = 0$ has two distinct roots $x_1 \ne x_2$ in $X$ at $u_0 = (0) \ge 0$.
  - `Papers.arxiv_2209_06753.counterexample_lemma_exist_uni_HSS_multiple_hss` exhibits a one-state
    SISO system with unique intracellular equilibrium $S(u) = T(u)$, constant Hurwitz-stable
    Jacobian $\partial f/\partial x = -1$, bounded positive strictly increasing $C^2$ transfer $T$,
    and two distinct nonnegative homogeneous steady states $3 \ne 4$.
- **Formalized repairs**: Brouwer existence is proved unconditionally on bounded boxes in
  `IOSystem.exists_isHomogeneousSteadyState_of_bounded` (`BilayerModel.lean`); intracellular root
  uniqueness is proved under strict directional nondegeneracy
  `IOSystem.eq_of_f_eq_zero_of_dotProduct_mulVec_ne_zero`, and global homogeneous steady-state
  uniqueness is proved under Banach contraction (`IOSystem.existsUnique_isHomogeneousSteadyState_of_euclideanLipschitz`
  with $k < 1$) and, for Example 3.1, via strict antitonicity of the scalar residual
  (`existsUnique_crosstalkHSSScalar` in `CrosstalkExample.lean`).

---

### 3. Contraction Constant Boundary $k = 1$ (Remark 2.1)

- **Source location**: Section 2.2, Remark 2.1 (`polar_patterns_mixed_D2.tex`, lines 407–413).
- **Source statement**: Remark 2.1 states that if the transfer map $T : U \to Y$ is Lipschitz
  continuous with Lipschitz constant $k \in (0, 1]$, then the IO system has a unique homogeneous
  steady state by contraction mapping arguments.
- **Discrepancy**: Banach's contraction mapping theorem requires a strict contraction constant
  $k \in [0, 1)$; at the boundary value $k = 1$, a bounded positive $C^2$ map $T$ with global
  Lipschitz constant $1$ can have an interval of fixed points $T(u) = u$ and hence infinitely many
  homogeneous steady states.
- **Counterexample**: `Papers.arxiv_2209_06753.counterexample_remark_lipschitz_one` constructs a
  globally bounded positive strictly increasing $C^2$ transfer map with Euclidean Lipschitz constant
  $k = 1 \in (0, 1]$ admitting distinct nonnegative homogeneous steady states $2 \ne 3$.
- **Formalized repair**: `existsUnique_fixedPt_of_euclideanLipschitz` and
  `IOSystem.existsUnique_isHomogeneousSteadyState_of_euclideanLipschitz` (`BilayerModel.lean`)
  establish existence and uniqueness for $k < 1$.

---

### 4. Off-Diagonal Jacobian Row Sums vs. Kamke's Type K Condition and Invariant Homogeneous Subspace (Lemma 3.1, Theorem 3.1, Lemma 3.6, Theorem 3.2)

- **Source location**:
  - Section 3.1, Lemma 3.1 (`polar_patterns_mixed_D2.tex`, lines 528–537, equation at line 534).
  - Section 3.2, Theorem 3.1 (lines 673–756, proof lines 738–755).
  - Section 3.4, Lemma 3.6 (lines 945–1032, proof lines 1020–1031) and Theorem 3.2 (lines
    1036–1042).
- **Source statement**: Lemma 3.1 states Kamke's Type K condition on $\dot{z} = g(z)$ in differential
  form as nonnegativity of the off-diagonal Jacobian row sums $\sum_{j \ne i} \partial g_i /
  \partial z_j \ge 0$. Theorem 3.1 and Lemma 3.6 verify this row-sum inequality for the
  sign-transformed auxiliary systems (on $\mathbb{R}^{2r}$ with $R = \mathrm{diag}(1, -1) \otimes J$
  and on $\mathbb{R}^{rN}$ with $R = \mathrm{diag}(I_{|L_1|}, -I_{|L_2|}) \otimes J$) under
  $a_k, b_k \in (0, \tfrac{1}{2}]$ or sufficiently small intralayer weights $w_1^{[k]} > 0$, deduce
  Type K strong monotonicity, and conclude convergence to contrasting laminar steady states for
  perturbed trajectories near the unstable homogeneous steady state (Theorem 3.1) or for arbitrary
  initial conditions in the state space (Theorem 3.2).
- **Discrepancy**:
  1. On open subsets of $\mathbb{R}^m$ ($m \ge 3$), Kamke's Type K condition requires *each
     individual* off-diagonal partial derivative to be nonnegative ($\partial g_i/\partial z_j \ge 0$
     for all $j \ne i$, i.e., `Matrix.IsMetzler`), not merely their row sum
     (`ODE.isMetzler_of_isTypeKOn_of_isOpen` in `TypeKComparison.lean`; the two conditions coincide
     for $m = 2$, `ODE.isMetzler_fin_two_iff_offDiag_rowSum_nonneg`).
  2. In the reduced system with $r \ge 2$ and $a_k > 0$, the transformed Jacobian $R (\mathcal{D}
     G_{\mathrm{red}}) R$ has same-layer cross-channel entries $-a_k |\partial T_i/\partial u_j| < 0$
     ($i \ne j$), violating `ODE.IsTypeKOn`. Likewise, in a non-bipartite large-scale bilayer with
     any $w_1^{[k]} > 0$, same-layer adjacent cells carry the same sign in $R$, producing negative
     off-diagonal entries $-w_1^{[k]} \partial T_i/\partial u_i < 0$ even for $r = 1$.
  3. Moreover, the homogeneous diagonal $\{z \mid z_1 = \dots = z_N\}$ is flow-invariant for every
     row-stochastic connectivity family (`IOSystem.vectorField_bilayerLiftState` at homogeneous
     states); perturbations of an unstable homogeneous steady state along a stable transverse mode
     inside the homogeneous subspace remain homogeneous for all $t \ge 0$ and converge back to the
     homogeneous steady state rather than to a contrasting laminar state.
- **Counterexamples**:
  - `Papers.arxiv_2209_06753.counterexample_lemma_type_k_offDiag_rowSum` exhibits a $3 \times 3$
    Hurwitz matrix with strictly positive off-diagonal row sums and irreducible $|M|$ whose linear
    flow fails `ODE.IsTypeKOn` on $\mathbb{R}_{\ge 0}^3$.
  - `Papers.arxiv_2209_06753.counterexample_thm_laminar_reduced_mimo_and_homogeneous` constructs a
    two-channel ($r = 2$) $C^2$ `IOSystem` with injective $C^2$ branch $S$, Hurwitz-stable
    $\partial f/\partial x = -I_2$, ambient equitable bilayer `exampleContactBilayer 3 3 14`
    reducing to $a_k = b_k = \tfrac{3}{10} \in (0, \tfrac{1}{2}]$, competitive $\mathcal{S}_2$
    transfer, Hurwitz $-I + \mathcal{D}T(u_0)$, and $\det(I - \Lambda_2 \mathcal{D}T(u_0)) < 0$
    that fails `ODE.IsTypeKOn` on $\mathbb{R}^4$ and on the positive orthants, while for every
    $\varepsilon > 0$ an $\varepsilon$-perturbation inside the homogeneous subspace stays
    homogeneous for all $t \ge 0$ and converges back to the homogeneous steady state.
  - `Papers.arxiv_2209_06753.counterexample_lemma_large_scale_mono_pos_w1` shows on the connected
    non-bipartite 6-cell bilayer `exampleContactBilayer 3 w₁ w₂` that for every $w_1 > 0$ and
    $w_2 > 0$, a full $C^2$ Hurwitz-stable SISO `IOSystem` with bounded positive $\mathcal{S}_2$
    transfer and unique HSS fails `ODE.IsTypeKOn` under `bilayerSignDiag`.
  - `Papers.arxiv_2209_06753.counterexample_thm_global_convergence_staggered_pos_w1` verifies the
    same failure on the non-bipartite staggered contact bilayer `staggeredContactBilayer 3 w₁ w₂`
    for every $0 < 4 w_1 \le w_2$, where the laminar quotient eigenvalue additionally attains
    $\min(\mathrm{Spec}(W))$ (`IsLeast (spectrum ℝ W)`) and $\det(I - \Lambda_2 \mathcal{D}T(u_0)) < 0$.
- **Formalized repairs**:
  - Lemmas 3.1 and 3.2 are formalized with genuine entrywise off-diagonal nonnegativity
    (`Matrix.IsMetzler` / `Matrix.IsIrreducibleMetzler`) in `TypeKComparison.lean`,
    `CooperativeMonotone.lean`, and `QuotientLaminar.lean`, while preserving the paper's exact
    off-diagonal row-sum identity as `offDiag_rowSum_bilayerSignDiag_conj_auxiliaryJacobian`
    (`SpectralAndGlobal.lean`).
  - Theorem 3.1 (`exists_laminar_convergence_reduced` and `IOSystem.exists_laminar_convergence_bilayer`
    in `QuotientLaminar.lean`) proves monotone convergence to contrasting laminar steady states from
    perturbations along the positive laminar cone in the cooperative quotient regimes ($r = 1$ with
    $a, b \in (0, 1)$, or arbitrary $r \ge 1$ in the pure-interlayer limit $a = b = 0$), and lifts
    every contrasting quotient steady state to the full semi-regular bilayer via
    `IOSystem.contrasting_steadyState_lift_reducedBilayerMatrix`.
  - For the $r = 2$ DIDO Hill crosstalk system of Examples 3.1 and 3.2 with general $a_k, b_k \in
    (0, 1)$, contrasting laminar steady states on both the quotient and arbitrary semi-regular
    bilayers (including the 60-cell non-bipartite bilayer of Example 3.2) are proved unconditionally
    via a planar best-response fixed-point construction in
    `exists_contrasting_steadyState_reduced_crosstalk` and
    `exists_contrasting_laminar_steadyState_crosstalk` (`CrosstalkExample.lean`).
  - Lemma 3.6 and Theorem 3.2 (`SpectralAndGlobal.lean`) prove full-space `Matrix.IsMetzler` /
    `Matrix.IsIrreducibleMetzler` cooperativity and cone convergence in the pure-interlayer regime
    (`IsPureInterlayer`, $w_1^{[k]} = 0$), together with exact flow invariance of the equitable
    laminar subspace `bilayerLiftState` (`auxiliaryVectorField_bilayerLiftState`,
    `IOSystem.vectorField_bilayerLiftState`) and polarised spectral dominance
    `equitable_polarised_spectral_dominance_and_laminar_convergence`.

---

### 5. Period-Two Bipartite Factors in Interwoven Matrix Products (Lemma 3.4)

- **Source location**: Section 3.2, Lemma 3.4 (`polar_patterns_mixed_D2.tex`, lines 651–669).
- **Source statement**: Let $P$ be the interwoven matrix (2.2) of irreducible connectivity matrices
  $W_1, \dots, W_r \in \mathcal{W}$, and let $Q = \mathrm{diag}(Q_1, \dots, Q_N)$ with each $Q_k \in
  \mathbb{R}^{r \times r}$ irreducible. Lemma 3.4 claims that $P Q$ is irreducible, arguing in line
  668 that connectedness of $\mathcal{G}_i$ implies $(W_i)^{r N} > 0$ entrywise.
- **Discrepancy**: Entrywise positivity of a power of an irreducible nonnegative matrix requires
  primitivity (aperiodicity), not merely irreducibility; moreover $Q_k$ must be entrywise
  nonnegative. When $W_i$ and $Q_k$ are both period-2 bipartite permutation matrices (such as the
  $2 \times 2$ swap matrix), every walk alternates both cell parity and channel parity
  simultaneously, splitting the index set into two disconnected parity components so that $P Q$ is
  reducible.
- **Counterexample**: `Papers.arxiv_2209_06753.counterexample_lemma_irreducible_bipartite_period_two`
  exhibits irreducible connectivity matrices $W_c = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0
  \end{smallmatrix}\bigr]$ and irreducible nonnegative blocks $Q_u = \bigl[\begin{smallmatrix} 0 & 1
  \\ 1 & 0 \end{smallmatrix}\bigr]$ for which `interwovenMatrix W * blockDiag Q` is not irreducible.
- **Formalized repair**: `isIrreducible_interwovenMatrix_mul_cellBlockDiag` (`QuotientLaminar.lean`)
  proves irreducibility of $P Q$ for entrywise nonnegative irreducible $W_c$ and $Q_u$ whenever
  either every $W_c$ has positive diagonal or every $Q_u$ has positive diagonal — a hypothesis
  satisfied automatically by every reduced bilayer matrix $\overline{W}_c =
  \bigl[\begin{smallmatrix} a_c & 1 - a_c \\ 1 - b_c & b_c \end{smallmatrix}\bigr]$ with $a_c, b_c
  \in (0, 1)$, yielding Lemma 3.4 unconditionally on the paper's quotient system in
  `isIrreducible_reducedInterwovenMatrix_mul_cellBlockDiag`.
