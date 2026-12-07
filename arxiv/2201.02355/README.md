# Projective Embedding of Dynamical Systems: Uniform Mean Field Equations (`arXiv:2201.02355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Caravelli, Fabio L. Traversa, Michele Bonnin, and Fabrizio
Bonani, *Projective Embedding of Dynamical Systems: uniform mean field equations*,
`arXiv:2201.02355v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Caravelli, Traversa, Bonnin, and Bonani, *Projective Embedding of Dynamical Systems: uniform mean
field equations*, `arXiv:2201.02355v1` (`Draft_JNS.tex`), together
with the corresponding Lean 4 counterexamples on genuine carriers and the amended theorems proved
in `Papers/arxiv_2201_02355/`.

### 1. Asymptotic Complement Term in Example 2.1, Eqs. (7)–(9)

- **Source location**: `Draft_JNS.tex:210-223` (Example 2.1, Eqs. (7) and (9)).
- **Note**: For the linear PEDS system
  $d\vec{X}/dt = a\boldsymbol{\Omega}\vec{X} - \alpha(\boldsymbol{I} - \boldsymbol{\Omega})\vec{X}$
  with $\alpha > 0$, $\boldsymbol{\Omega}^2 = \boldsymbol{\Omega}$, and $\vec{X}(0) = x_0\vec{b}$,
  `Draft_JNS.tex:211` replaces $-\alpha(\boldsymbol{I} - \boldsymbol{\Omega})t$ by $\boldsymbol{0}$
  inside the matrix exponential for $t \to +\infty$, writing
  $e^{[a\boldsymbol{\Omega} - \alpha(\boldsymbol{I} - \boldsymbol{\Omega})]t}\vec{X}(0) \approx
  e^{a\boldsymbol{\Omega}t}\vec{X}(0)$ and expanding $e^{a\boldsymbol{\Omega}t} =
  (\boldsymbol{I} - \boldsymbol{\Omega}) + e^{at}\boldsymbol{\Omega}$ in Eq. (9) to obtain
  $\vec{X}(t) \approx (\boldsymbol{I} - \boldsymbol{\Omega})\vec{X}(0) + x(t)\boldsymbol{\Omega}\vec{b}$.
  Because $\boldsymbol{\Omega}$ and $\boldsymbol{I} - \boldsymbol{\Omega}$ are orthogonal
  idempotents, the exact matrix exponential is
  $e^{-\alpha t}(\boldsymbol{I} - \boldsymbol{\Omega}) + e^{at}\boldsymbol{\Omega}$, so the
  complement component decays as $e^{-\alpha t}(\boldsymbol{I} - \boldsymbol{\Omega})\vec{X}(0) \to
  \vec{0}$ rather than remaining $(\boldsymbol{I} - \boldsymbol{\Omega})\vec{X}(0)$ (while the
  projected identity $\boldsymbol{\Omega}\vec{X}(t) = x(t)\boldsymbol{\Omega}\vec{b}$ in
  Eq. (10) holds identically for all $t \in \mathbb{R}$).
- **Lean counterexample**:
  `Papers.arxiv_2201_02355.linearPedsTrajectory_sub_undamped_tendsto_ne_zero` in
  `Papers/arxiv_2201_02355/ScalarDynamics.lean` shows that for $N = 2$,
  $\boldsymbol{\Omega} = \boldsymbol{\Omega}_1$, $\vec{b} = (2, 0)^T$
  ($\frac{1}{2}\vec{1}^T\boldsymbol{\Omega}_1\vec{b} = 1$), $a = 0$, $\alpha = 1 > 0$, and
  $x_0 = 1$, subtracting $(\boldsymbol{I} - \boldsymbol{\Omega})\vec{X}(0) +
  x(t)\boldsymbol{\Omega}\vec{b}$ from $\vec{X}(t)$ converges as $t \to +\infty$ to
  $-(\boldsymbol{I} - \boldsymbol{\Omega})\vec{X}(0) = (-1, 1)^T \neq \vec{0}$.
- **Amended statements**: `exp_smul_pedsLinear`, `mulVec_linearPedsTrajectory`,
  `tendsto_linearPedsTrajectory_sub`, and `pedsProjection_linearPedsTrajectory` in
  `Papers/arxiv_2201_02355/ScalarDynamics.lean`.

### 2. Decay-Free Trajectory Containment in Proposition 3.2

- **Source location**: `Draft_JNS.tex:536-538` (Proposition 3.2, *Banality
  of mean value*) and `Draft_JNS.tex:540-558` (proof), referencing Definition 3.1, Eq. (41)
  (`Draft_JNS.tex:527-533`).
- **Note**: Proposition 3.2 states that for any analytic
  scalar target system $dx/dt = f(x)$ (Eqs. (37)–(38)) and any size-$N$ projector
  $\boldsymbol{\Omega}$ satisfying $\boldsymbol{\Omega}\vec{1} \neq \vec{0}$, the decay-free PEDS
  system $d\vec{X}/dt = \boldsymbol{\Omega}\vec{F}(\vec{X})$ (under either the standard commuting or
  standard non-commuting matrix map with $\vec{b} = \vec{1}$) contains the target dynamics in the
  sense of Eq. (41) ($\mathcal{P}\phi_t(\vec{X}) = \phi_t'(x)$ for a linear map
  $\mathcal{P} : \mathbb{R}^N \to \mathbb{R}$). In `Draft_JNS.tex:540-550`, substituting the
  homogeneous ansatz $\vec{X}(t) = x(t)\vec{1}$ yields
  $(dx/dt)\vec{1} = f(x)\boldsymbol{\Omega}\vec{1}$ and projects by $\boldsymbol{\Omega}$ to obtain
  $(dx/dt - f(x))\boldsymbol{\Omega}\vec{1} = \vec{0}$; however, the complementary projection
  $(\boldsymbol{I} - \boldsymbol{\Omega})(d\vec{X}/dt) =
  (dx/dt)(\boldsymbol{I} - \boldsymbol{\Omega})\vec{1} = \vec{0}$ holds along non-constant
  trajectories only when $\boldsymbol{\Omega}\vec{1} = \vec{1}$.
- **Lean counterexamples**:
  `Papers.arxiv_2201_02355.not_contained_banality_comm_of_mulVec_ones_ne_ones` and
  `Papers.arxiv_2201_02355.not_contained_banality_noncomm_of_mulVec_ones_ne_ones` in
  `Papers/arxiv_2201_02355/ScalarDynamics.lean` show that for $N = 2$, the idempotent matrix
  $\boldsymbol{\Omega} = \begin{pmatrix} 1 & -2 \\ 0 & 0 \end{pmatrix}$ ($\boldsymbol{\Omega}^2 =
  \boldsymbol{\Omega}$, $\boldsymbol{\Omega}\vec{1} = (-1, 0)^T \neq \vec{0}$), and the polynomial
  target system $f(x) = 1 + x^2$ with solution $x(t) = \tan t$ on $(-\pi/2, \pi/2)$ ($x(0) = 0$),
  no differentiable trajectory $\vec{X}$ of either the standard commuting or standard non-commuting
  decay-free PEDS system and no linear functional $\mathcal{P} : \mathbb{R}^2 \to \mathbb{R}$
  satisfy $\mathcal{P}(\vec{X}(t)) = x(t)$ on $(-\pi/2, \pi/2)$.
- **Amended statements**:
  1. Under $\boldsymbol{\Omega}^2 = \boldsymbol{\Omega}$ and $\boldsymbol{\Omega}\vec{1} = \vec{1}$
     (satisfied in particular by $\boldsymbol{\Omega}_1$ and every constant-unit-row-sum projector),
     full trajectory containment holds for both matrix maps via $\vec{X}(t) = x(t)\vec{1}$ and
     $\mathcal{P}_{\boldsymbol{\Omega}}$ (`prop_banality_comm_contained`,
     `prop_banality_noncomm_contained`).
  2. Under the original hypothesis $\boldsymbol{\Omega}\vec{1} \neq \vec{0}$ alone, homogeneous
     equilibrium equivalence ($\boldsymbol{\Omega}\vec{F}(x^*\vec{1}) = \vec{0} \iff f(x^*) = 0$)
     holds for both matrix maps (`prop_banality_comm_fixedPoint_iff`,
     `prop_banality_noncomm_fixedPoint_iff`).

### 3. Fractional-Power Domain for the Mixed Commutative Map in Corollary 3.7 and Proposition 3.10

- **Source location**: `Draft_JNS.tex:395` (Eq. (29)), `Draft_JNS.tex:744-768`
  (Corollary 3.7), and `Draft_JNS.tex:1070-1129` (Proposition 3.10).
- **Note**: The mixed commutative matrix map (Eq. (29)) applies
  fractional powers $(\boldsymbol{X}_1^{j_1} \cdots \boldsymbol{X}_m^{j_m})^{1/k}$ of homogeneous
  degree $k = \sum_{r=1}^m j_r \ge 1$ to real diagonal matrices.
  1. When $k$ is even and $x_1^{j_1} \cdots x_m^{j_m} < 0$ at a real equilibrium $\vec{x}^* \in
     \mathbb{R}^m$, no real $k$-th root satisfies $(\rho(x_1^{j_1} \cdots x_m^{j_m}))^k =
     x_1^{j_1} \cdots x_m^{j_m}$: for $m = 2$, $f_1(x_1, x_2) = 1 + x_1 x_2$, $f_2(x_1, x_2) =
     x_1 + x_2$ at the equilibrium $\vec{x}^* = (1, -1)$, any real root assignment yields
     $(1 + \rho(-1)^2)\vec{1} \neq \vec{0}$, so $\vec{X}^* = (\vec{1}, -\vec{1})$ is not an
     equilibrium of the real mixed-commutative PEDS system.
  2. Even when $k$ is odd so that every real number admits a unique real $k$-th root satisfying
     $(\rho_k(y))^k = y$ on all of $\mathbb{R}$, when an equilibrium coordinate vanishes ($x_j^* =
     0$ with $0 < j_j < k$), simplifying $(x_j^*)^{(k-1) j_j / k} (x_j^*)^{j_j / k - 1} =
     (x_j^*)^{j_j - 1}$ in `Draft_JNS.tex:1111-1120` cancels $0^{j_j/k}$ against the singular
     factor $0^{j_j/k - 1}$. For $N = 2$, $m = 2$, $f_1(x_1, x_2) = x_1 x_2^2$ ($k = 3$),
     $f_2(x_1, x_2) = x_2 - 1$, and standard decay $\alpha = 1 > 0$ at the equilibrium
     $\vec{x}^* = (0, 1)$, varying $X_{1,1} = s$ around $(0, 0), (1, 1)$ under the unique real cube
     root gives $(\boldsymbol{\Omega}_1 (\boldsymbol{X}_1 \boldsymbol{X}_2^2)^{1/3})^3 \vec{1} =
     (s / 8)\vec{1}$, whose two-sided derivative with respect to $X_{1,1}$ at $\vec{X}^*$ is
     $1/8 \neq 1/2 = \Omega_{1,11} (\partial f_1 / \partial x_1)(0, 1)$ (so the full $(1, 1)$ entry
     derivative is $1/8 - 1/2 = -3/8 \neq 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2201_02355.mixedComm_not_equilibrium_at_signed_target_fixedPoint` in
    `Papers/arxiv_2201_02355/VectorDynamics.lean` (even-degree signed equilibrium $(1, -1)$).
  - `Papers.arxiv_2201_02355.mixedComm_partialDeriv_ne_claimed_at_boundary_equilibrium` in
    `Papers/arxiv_2201_02355/MixedCommJacobian.lean` (odd-degree real cube root at boundary
    equilibrium $(0, 1)$).
- **Amended statements**: Corollary 3.7 holds on the nonnegative
  orthant $x_r \ge 0$ for the real mixed commutative map (and on all of $\mathbb{R}^m$ for the
  standard commutative and non-commutative maps; `VectorDynamics.lean`), while Proposition 3.10
  holds for equilibria in the positive orthant $\vec{x}^* \in (0, \infty)^m$
  (`prop_generale` in `MixedCommJacobian.lean`), and the standard commutative and non-commutative
  multivariate fixed-point Jacobian formulas hold on all of $\mathbb{R}^m$ (`VectorJacobian.lean`).

### 4. Uniform Gershgorin Radius for Generalization A in Section 3.4.1

- **Source location**: `Draft_JNS.tex:993-1003`.
- **Note**: For the Generalization A fixed-point Jacobian
  $\boldsymbol{J}(\vec{X}^*) = f'(x^*)\boldsymbol{\Omega}_1 - \boldsymbol{D}(\boldsymbol{I} -
  \boldsymbol{\Omega}_1)$, `Draft_JNS.tex:999` derives the off-diagonal sum
  $R_i = \frac{N-1}{N}\lvert f'(x^*) + D_{ii}\rvert$ and `Draft_JNS.tex:1001` defines
  $\bar{D} = \max_i \lvert D_{ii}\rvert$, but writes the uniform radius as
  $\bar{R} = \frac{N-1}{N}\lvert f'(x^*)\rvert$ (omitting $+\bar{D}$).
- **Lean counterexample**: `Papers.arxiv_2201_02355.not_mem_unrepaired_gershgorin_disks_genA` in
  `Papers/arxiv_2201_02355/ScalarJacobian.lean` shows that for $N = 2$, $f(x) = x^2$ at the
  equilibrium $x^* = 0$ ($f'(0) = 0$) and positive diagonal matrix
  $\boldsymbol{D} = \mathrm{diag}(1, 3)$,
  $\boldsymbol{J}(\vec{0}) = \begin{pmatrix} -1/2 & 1/2 \\ 3/2 & -3/2 \end{pmatrix}$ has
  eigenvalues $0$ and $-2$, neither of which lies in the radius-$\bar{R} = 0$ disks centered at
  $z_1 = -1/2$ and $z_2 = -3/2$.
- **Amended statements**: `genA_eigenvalue_mem_rowGershgorin`,
  `genA_eigenvalue_mem_colGershgorin`, and `genA_eigenvalue_mem_uniformGershgorin` in
  `Papers/arxiv_2201_02355/ScalarJacobian.lean` establish the exact row disks of radius
  $\frac{N-1}{N}\lvert f'(x^*) + D_{ii}\rvert$, exact column disks of radius
  $\frac{1}{N}\sum_{k \neq i} \lvert f'(x^*) + D_{kk}\rvert$, and the uniform bound of radius
  $\frac{N-1}{N}(\lvert f'(x^*)\rvert + \bar{D})$.

### 5. Sign of the $y$-Gradient Component in Section 4.2.2

- **Source location**: `Draft_JNS.tex:1384-1392` (Section 4.2.2).
- **Note**: For the two-dimensional potential
  $V(x, y) = \exp(x^2 / 2 - y^2 / 2 + y^4 / 4)$ in Section 4.2.2, which attains its global
  minima $e^{-1/4}$ at $(x^*, y^*) = (0, \pm 1)$, differentiating with respect to $y$ gives
  $\partial V / \partial y = (y^3 - y) V(x, y) = -(y - y^3) V(x, y)$, so the negative gradient
  component $dy/dt = -\partial V / \partial y$ equals $(y - y^3) V(x, y)$ (making $(0, \pm 1)$
  asymptotically stable equilibria of gradient descent), whereas `Draft_JNS.tex:1391` writes
  $dy/dt = f_y(x, y) = -(y - y^3) V(x, y)$ (and `Draft_JNS.tex:1405-1406` flips the signs of the
  $\frac{1}{2}(\boldsymbol{\Omega}_1 \boldsymbol{Y})^2$ and
  $-\frac{1}{4}(\boldsymbol{\Omega}_1 \boldsymbol{Y})^4$ exponent terms in $\boldsymbol{V}_1$ and
  $\boldsymbol{V}_2$, for which ordering equivalence on $\vec{1}$ holds identically under either
  sign convention by `exp_add_scalarNoncommMatrixMap_mulVec_ones`).
- **Lean counterexample**:
  `Papers.arxiv_2201_02355.neg_deriv_twoDimExpPotential_snd_ne_claimed` in
  `Papers/arxiv_2201_02355/AnalyticalExamples.lean` verifies at $(x, y) = (0, 1/2)$ that
  $-\partial_y V(0, 1/2) = \frac{3}{8} V(0, 1/2) \neq -\frac{3}{8} V(0, 1/2)$.
- **Amended statements**: `hasDerivAt_neg_twoDimExpPotential_fst`,
  `hasDerivAt_neg_twoDimExpPotential_snd`, `twoDimExpPotential_critical_iff`,
  `twoDimExpPotential_global_minima`, `exp_add_scalarNoncommMatrixMap_mulVec_ones`, and
  `twoDimPotential_peds_ordering_equiv` in `Papers/arxiv_2201_02355/AnalyticalExamples.lean`.

## Source & Attribution

- **Title**: *Projective Embedding of Dynamical Systems: uniform mean field equations*
- **Author(s)**: Francesco Caravelli, Fabio L. Traversa, Michele Bonnin, Fabrizio Bonani
- **Copyright**: Copyright © 2022 Francesco Caravelli, Fabio L. Traversa, Michele Bonnin, Fabrizio
  Bonani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02355 (`arXiv:2201.02355v1`); DOI:
  https://doi.org/10.1016/j.physd.2023.133747; *Physica D* 450, 133747 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint
  `arXiv:2201.02355v1`. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

All definitions, propositions, corollaries, analytical examples, and proof arguments in Sections 2–4
of `arXiv:2201.02355v1` (`Draft_JNS.tex`) are formalized in
`namespace Papers.arxiv_2201_02355` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture
hypotheses. Numerical trajectory plots in Section 4 (`Potential1d.png`, `1Dsystem.png`,
`PotentialExp2d.png`, `2Dsystem.png`, `memristors.png`) are illustrative simulations whose
underlying analytical potentials, critical points, matrix-exponential ordering identities,
dissipative Hamiltonian equilibria, and memristor network equations are proved in
`Papers/arxiv_2201_02355/AnalyticalExamples.lean`.

## Module Map

All modules are re-exported by `Papers/arxiv_2201_02355.lean`:

| Module | Coverage (`Draft_JNS.tex`) | Highlights |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2 (`L125–496`) | Projectors (`IsTrivialProjector`, `uniformMeanFieldProj`), `pedsProjection`, variable orderings (`VariableOrdering`, `orderedMatrixMonomial`, Ex. 2.6 `orderedMatrixMonomial_eq_diagMat_iff_eq_one`), Ex. 2.14 (`uniformMeanFieldProj_mul_diagMat_sq_fin_two`), and decay maps (`standardDecay`, `generalizedDecayA`, `generalizedDecayB`, `IsOmegaEligible`). |
| `MatrixMaps.lean` | Sec. 2.1 (`L248–462`) | Scalar and multivariate matrix maps (`scalarCommMatrixMap`, `scalarNoncommMatrixMap`, `mvCommMatrixMap`, `mvMixedCommMatrixMap`, `mvNoncommMatrixMap`), diagonal equivalences, PEDS vector fields, and Fréchet `jacobianMatrix`. |
| `ScalarDynamics.lean` | Ex. 2.1, Ex. 2.15, Sec. 3.1–3.2 (`L191–245`, `L464–472`, `L527–712`) | Matrix exponential of projectors (`exp_smul_idempotent`, `exp_smul_pedsLinear`), exact linear PEDS trajectories (`tendsto_linearPedsTrajectory_sub`), Def. 3.1 (`IsContainedDynamics`), Prop. 3.2 (`prop_banality_*`), Prop. 3.3 (`prop_convergence1_*`), Ex. 3.6 (`logisticTwoDim_*`), Prop. 3.4 (`prop_span`), and Cor. 3.5 (`cor_lyapunov1`). |
| `ScalarJacobian.lean` | Sec. 3.4.1 (`L770–1007`) | Prop. 3.8 (`jacobianMatrix_scalarPedsCommField`, `jacobianMatrix_scalarPedsNoncommField`), Cor. 3.9 (`jacobianMatrix_scalarPeds*_uniformMeanField`), 1D mean-field `charpoly` & stability/barrier-to-saddle classification, Gen. B commutativity & eigenvalue bounds, and Gen. A row/column/uniform Gershgorin localization. |
| `VectorDynamics.lean` | Sec. 3.3 & 3.4.2 (`L744–768`, `L1243–1285`) | Prop. 3.12 (`prop_independence`), Cor. 3.13 (`cor_independence`), and Cor. 3.7 (`coro_multibanality_*`) across standard commutative, non-commutative, and mixed commutative multivariate embeddings. |
| `VectorJacobian.lean` | Sec. 3.4.2 (`L1009–1068`, `L1131–1189`) | Termwise Fréchet differentiation of entire multivariate series (`differentiable_of_entire_mvSeries`), commuting multivariate Jacobian (`mvPedsComm_jacobianBlock_at_uniform`), and Prop. 3.11 (`prop_noncomm_jacobian`) for arbitrary variable orderings. |
| `MixedCommJacobian.lean` | Sec. 3.4.2 (`L1070–1129`) | Prop. 3.10 (`prop_generale`) for the mixed commutative fractional-power map at positive-orthant uniform equilibria, plus boundary counterexample at `(0, 1)`. |
| `VectorStability.lean` | Sec. 3.4.2 (`L1190–1241`) | Kronecker fixed-point Jacobians for all three multivariate embeddings, general rank-`k` projector `charpoly` (`charpoly_kroneckerPedsJacobian`), eigenvalue multiplicities, stability & barrier-to-saddle theorems (`kroneckerPedsJacobian_stable`, `kroneckerPedsJacobian_saddle_of_unstable`), and concrete coupled quadratic `m = 2, N = 3` instantiations. |
| `AnalyticalExamples.lean` | Sec. 4 (`L1291–1522`) | Positive diagonal similarity & real orthogonal spectral diagonalization (`exists_orthogonal_diag_scalarNoncommMatrixMap`), 1D quartic potential, 2D exponential potential & ordering equivalence (`twoDimPotential_peds_ordering_equiv`), dissipative Hamiltonian equilibria, least-squares circuit projectors, and memristor network PEDS equivalence (`memristor_network_peds_eq`). |
