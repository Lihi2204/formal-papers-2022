# Local-Basis Difference Potentials Method for Elliptic PDEs in Complex Geometry (`arXiv:2211.06133v1`)

Lean 4 formalization of Qing Xia, *"Local-basis Difference Potentials Method for elliptic PDEs in complex geometry"* (`arXiv:2211.06133v1`), inside `namespace Papers.arxiv_2211_06133`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record statement and formula discrepancies encountered while formalizing `arXiv:2211.06133v1` (Qing Xia, *"Local-basis Difference Potentials Method for elliptic PDEs in complex geometry"*, DOI `10.1016/j.jcp.2023.112246`) in Lean 4 under standard Lean axioms. Each item cites the exact compiled TeX location in the source archive and pairs the repaired Lean 4 formulation with a compiling counterexample on canonical carriers.

---

### 1. Reduced BEP Exterior Non-Resonance for Indefinite Helmholtz (`tex/schemes.tex:158-164`, )

- **Source (`arXiv:2211.06133v1`, `tex/schemes.tex:158-164`)**: States that for a well-posed discrete auxiliary problem on $M^0$, the reduced Boundary Equation with Projection $u_{\gamma^+} - P_{\gamma^+} u_\gamma = \mathrm{Tr}_{\gamma^+}(G_{nh} f)$ on $\gamma^+$ is equivalent to the existence of a grid solution $L_{nh} u = f$ on $M^+$ with full boundary trace $\mathrm{Tr}_\gamma u = u_\gamma$.
- **Formalization note**: For Poisson and modified Helmholtz operators $\Delta_h u - \sigma u$ with $\sigma \ge 0$, negative definiteness of $L_{nh}$ rules out non-trivial exterior Dirichlet modes on $M^-$ unconditionally (`Papers.arxiv_2211_06133.bep_reduced_1dO2_iff` and `Papers.arxiv_2211_06133.bep_reduced_2dO2_iff`). For general indefinite Helmholtz operators ($\sigma < 0$), unique solvability of the auxiliary problem on $M^0$ alone does not exclude an exterior Dirichlet resonance on $M^-$ supported away from $M^+$; in general, full-trace recovery is equivalent to `ExteriorUnique` (`Papers.arxiv_2211_06133.bep_reduced_exteriorUnique_iff`, while interior-trace recovery on $\gamma^+$ holds unconditionally via `Papers.arxiv_2211_06133.bep_reduced_iff`).
- **Lean counterexample**: `Papers.arxiv_2211_06133.bep_reduced_helmholtz_exterior_resonance_counterexample` (`Papers/arxiv_2211_06133/BoundarySystems.lean`) exhibits the well-posed indefinite Helmholtz auxiliary problem $h = 1, \sigma = -2$ on `uniform1DGrid 4 1` ($\det L_h = 1$) with $M^+ = \{2, 3\}$, where $u_\gamma(1) = 1$ and $u_\gamma(2) = u_\gamma(3) = u_\gamma(4) = 0$ satisfies the reduced BEP on $\gamma^+ = \{2, 3\}$ with $f = 0$, yet no grid solution of $L_h u = 0$ on $M^+$ realizes $\mathrm{Tr}_\gamma u = u_\gamma$.

### 2. Augmented Cut-Cell BEP Proof Note on $\omega$ (`tex/schemes.tex:692`, )

- **Source (`arXiv:2211.06133v1`, `tex/schemes.tex:692`)**: While Proposition  (`tex/schemes.tex:674-680`) states that the augmented system $u_{\zeta^+} - P_{\zeta^+} u_\zeta = G_{nh} f$ recovers $u_\zeta = \mathrm{Tr}_\zeta u$, the closing sentence of the proof writes that the $\omega$-component of $u_\zeta$ is given directly by $G_{nh} f(x_{jk})$ for $x_{jk} \in \omega$.
- **Formalization note**: At $x \in \omega \subseteq M^+ \setminus \gamma^+$, the identity $u_{\zeta^+} - P_{\zeta^+} u_\zeta = \mathrm{Tr}_{\zeta^+}(G_{nh} f)$ rearranges to $u_\zeta(x) = P_{N^+\gamma} u_\gamma(x) + G_{nh} f(x)$, which includes the homogeneous difference potential contribution $P_{N^+\gamma} u_\gamma(x)$ (`Papers.arxiv_2211_06133.new_bep_iff` and `Papers.arxiv_2211_06133.new_bep_exists_sol_iff`).
- **Lean counterexample**: `Papers.arxiv_2211_06133.new_bep_omega_ne_particularSol_witness` (`Papers/arxiv_2211_06133/BoundarySystems.lean`) shows on `uniform1DGrid 6 1` with $M^+ = [2, 5]$, $S = \{3\}$, and $f = 0$ that the constant harmonic density $u_\zeta \equiv 1$ satisfies the augmented BEP while $3 \in \omega$ has $u_\zeta(3) = 1 \neq 0 = G_{nh} 0(3)$.

### 3. Sign Convention in Inline Four-Point Cubic Extrapolation (`tex/schemes.tex:838`)

- **Source (`arXiv:2211.06133v1`, `tex/schemes.tex:838`)**: Writes the one-sided fourth-order extrapolation at $x_{-1}$ from $x_0, x_1, x_2, x_3$ as $u_{-1} = -4 u_0 + 6 u_1 - 4 u_2 + u_3$.
- **Formalization note**: Evaluating the fourth forward difference $\Delta^4 u_{-1} = u_{-1} - 4 u_0 + 6 u_1 - 4 u_2 + u_3 = \mathcal{O}(h^4)$ yields $u_{-1} = 4 u_0 - 6 u_1 + 4 u_2 - u_3$, formalized as `Papers.arxiv_2211_06133.extrapO4` with exact cubic reproduction (`extrapO4_reproduces_cubic`) and $\mathcal{O}(h^4)$ Taylor error bound (`abs_extrapO4_sub_le`).
- **Lean counterexample**: `Papers.arxiv_2211_06133.extrapO4Source_const_ne_one` (`Papers/arxiv_2211_06133/LocalBasis.lean`) records the printed formula as `extrapO4Source` and verifies `extrapO4Source 1 1 1 1 = -1 ≠ 1` on the constant function $1$.

### 4. Domain Indicator in Continuous Differential Potential (`tex/theory.tex:36`, )

- **Source (`arXiv:2211.06133v1`, `tex/theory.tex:36`)**: Writes the continuous differential potential as $P_{D\Gamma} \mathbf{u}_\Gamma = \tilde{u} - \tilde{G}[X_D L \tilde{u}]$ with the characteristic function $X_D$ of the full auxiliary box $D$ instead of the interior subdomain $X_\Omega$ (compare the discrete counterpart $\chi_{M^+}$ in  at `tex/theory.tex:63`).
- **Formalization note**: When $\tilde{u}$ satisfies the homogeneous auxiliary boundary condition on $\partial D$, $\tilde{G}[X_D L \tilde{u}] = \tilde{u}$ by uniqueness of the auxiliary problem, which would make $\tilde{u} - \tilde{G}[X_D L \tilde{u}]$ vanish identically. `Papers.arxiv_2211_06133.contDiffPotential` pairs $\tilde{u}$ with $z = \tilde{G}[X_\Omega L \tilde{u}]$ matching  (`tex/theory.tex:125-145`).
- **Lean counterexample**: `Papers.arxiv_2211_06133.contDiffPotential_chiD_vanishes` (`Papers/arxiv_2211_06133/Convergence.lean`) proves that replacing $X_\Omega$ by $X_D$ collapses the potential to $0$ identically on $N^0$ for every grid function satisfying `aux.homBC`.

### 5. Zero-Extension Jump in Proof of Density-Perturbation Lemma (`tex/theory.tex:186`, )

- **Source (`arXiv:2211.06133v1`, `tex/theory.tex:184-187`)**: Extends $v_\gamma = \mathrm{Tr}_\gamma u - \mathrm{Tr}_\gamma u_h$ by $0$ outside $\gamma$ to $v_{N^0}$ and writes $\lVert L_h v_{N^0} \rVert_\infty \le \lVert L_h(\mathrm{Tr}_{N^0} u - u_h) \rVert_\infty \le C h^{\min(p, q)}$.
- **Formalization note**: Extending $v_\gamma$ by zero across the interior interface between $\gamma^+$ and $M^+ \setminus \gamma$ introduces an $\mathcal{O}(h^{q-2})$ discrete second-difference jump whenever $q \ge 0$ and $0 < h < 1$. The conclusion $\lVert P_{N^+\gamma} v_\gamma \rVert_{N^+,\infty} \le C h^{\min(p, q)}$ of  holds without zero-extension jumps by applying extension invariance of $P_{N^+\gamma}$ on $N^+$ (`diffPotential_eq_sub_solve_on_nPlus`) to $e = \mathrm{Tr}_{N^0} u - u_h$ together with the discrete maximum principle on $N^+$ (`Papers.arxiv_2211_06133.lemma_ugamma_1dO2` and `Papers.arxiv_2211_06133.lemma_ugamma_2dO2`).
- **Lean counterexample**: `Papers.arxiv_2211_06133.zeroExt_laplacian_jump_counterexample` (`Papers/arxiv_2211_06133/Convergence.lean`) shows on `uniform1DGrid 5 1` with $M^+ = [2, 4]$, $\gamma = \{1, 2, 4, 5\}$, and $v_\gamma \equiv h^q$ that at the interior node $3 \in M^+ \setminus \gamma$, $\lvert \mathrm{op1DO2}\; h\; (\mathrm{zeroExtOn}\; \gamma\; v_\gamma)\; 3 \rvert = 2 h^q / h^2 > h^q$ for all $0 < h < 1$.

### 6. BEP Compatibility in Max-Norm Convergence (`tex/theory.tex:217-227`, )

- **Source (`arXiv:2211.06133v1`, `tex/theory.tex:217-239`)**: States  for a density $u_\gamma$ satisfying $\lVert u_\gamma - \mathrm{Tr}_\gamma u \rVert_\infty \le C h^q$, and proves it by applying  to $P_{N^+\gamma} u_\gamma - P_{N^+\gamma} \mathrm{Tr}_\gamma u$.
- **Formalization note**: In the Local-basis Difference Potentials Method (`tex/theory.tex:246`), $u_\gamma$ is computed from the reduced BEP boundary system, so $u_\gamma = \mathrm{Tr}_\gamma u_h$ for an interior discrete PDE solution $L_h u_h = f_h$ on $M^+$, making  directly applicable (`Papers.arxiv_2211_06133.thm_conv_1dO2` and `Papers.arxiv_2211_06133.thm_conv_2dO2`). For an arbitrary non-BEP density $u_\gamma$ whose $\gamma^+$ and $\gamma^-$ layers oscillate independently at scale $h^q$, the discrete double-layer operator $P_{N^+\gamma}$ has $\ell^\infty \to \ell^\infty$ norm $\Theta(h^{-1})$, losing one order in $h$.
- **Lean counterexample**: `Papers.arxiv_2211_06133.thm_conv_non_bep_counterexample` (`Papers/arxiv_2211_06133/Convergence.lean`) proves on the unit interval $(N + 1) h = 1$ (`N = 4m - 1`, $h = 1/(4m)$, $M^+ = [m + 1, 3m - 1]$, $u \equiv 0$) that the non-BEP density spike $u_\gamma(m + 1) = h^2$ (and $0$ elsewhere on $\gamma$) satisfies $\lVert u_\gamma \rVert_{\gamma,\infty} \le h^2$ ($q = 2$) while $\lvert P_{N^+\gamma} u_\gamma(m + 1) \rvert = \frac{3m - 1}{4} h^2 = \Theta(h)$, exceeding $K h^2$ for every constant $K$ as $m \to \infty$.

### 7. Minor Typographical Notes in Proofs and Pseudocode

- **`tex/schemes.tex:1122, 1147`**: Line 1122 prints $\Lambda^{(2h)} \otimes I \otimes S$ in place of $\Lambda^{(2h)} \otimes I \otimes I$ in the 3D Kronecker-sum diagonalization, and line 1147 prints lowercase $\lambda^{(2h)}_{jj}$ for $\Lambda^{(2h)}_{jj}$. The 3D solver, eigenvalue diagonalization, and uniqueness are proved in `Papers.arxiv_2211_06133.k3d2h_eq_sine_diag`, `Papers.arxiv_2211_06133.k3d2h_mulVec_fst3d2hSolve`, and `Papers.arxiv_2211_06133.eq_fst3d2hSolve_of_k3d2h_mulVec` (`Papers/arxiv_2211_06133/FastPoisson.lean`).
- **`tex/theory.tex:375, 379` (proof of )**: Line 375 omits the factor $h^2$ in $[A_0^{-1}]_{21} = h^2$ when deriving a contradiction from $[A_0^{-1}]_{11} = 0$, and line 379 prints $=$ in place of $\le$ when bounding the Sherman–Morrison rank-one update norm. In `Papers/arxiv_2211_06133/DensityAccuracy.lean`, `l1d2h_inv_col_zero`, `l1d2h_inv_col_last`, `isUnit_dirichletO2Matrix`, and `dirichletO2Matrix_inv_rowSum_le` derive the exact closed-form columns of $A_0^{-1}$ and $A_1^{-1}$ directly and prove the uniform $\ell^\infty$ bound $\lVert M^{-1} \rVert_\infty \le \frac{3}{2} ((N + 1) h)^2 + 11$.

## Source & Attribution

- **Title**: *Local-basis Difference Potentials Method for elliptic PDEs in complex geometry*
- **Author(s)**: Qing Xia
- **Copyright**: Copyright © 2022 Qing Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06133 (`arXiv:2211.06133` / `arXiv:2211.06133v1`); DOI: https://doi.org/10.1016/j.jcp.2023.112246; Elsevier Mathematics Journals (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every compiled definition, proposition, lemma, theorem, algorithm specification, and analytical numerical-test geometry from the source archive (`draft.tex` and `\input` chapters `tex/intro.tex`, `tex/schemes.tex`, `tex/theory.tex`, `tex/numerics.tex`, and `tex/conclusion.tex` of `arXiv:2211.06133v1`) is formalized in `Papers/arxiv_2211_06133/` under standard Lean axioms:

- **Section 2 (`tex/schemes.tex`)**:
  - Discrete grid partitions $M^0, M^+, M^-, N^0, N^+, N^-, \gamma, \gamma^+, \gamma^-$, 1D $(2n+1)$-point and 2D tensor-product stencils, O2/O4 cut-cell point sets $\eta, \omega, \zeta, \zeta^\pm$, and fourth-order two-layer exterior boundary decomposition $\gamma^- = \gamma^-_1 \sqcup \gamma^-_2$.
  - 1D piecewise-linear (`phi1`, `phi1Node`) and piecewise-cubic (`phi3`, `phi3Node`) local basis functions, 2D tensor-product local bases (`phi11Node`, `phi33Node`), equivalence with cellwise Lagrange interpolation (`Lagrange.basis`, `phi3Node_eq_lagrangeBasis_on_cell`), polynomial reproduction (`phi1Node_reproduces_affine`, `phi3Node_reproduces_cubic`, `sum_iteratedDeriv_two_phi3Node_reproduces_cubic`), sharp Taylor remainder bounds (`abs_phi1_interp_sub_le`), Laplacian compatibility (`laplacian_phi33Node_eq`), and O2/O4 extrapolations (`extrapO2`, `extrapO4`, `abs_extrapO2_sub_le`, `abs_extrapO4_sub_le`).
  - Discrete auxiliary problems, particular solutions $G_{nh} f$, difference potentials $P_{N^+\gamma} v_\gamma$, boundary projections $P_\gamma, P_{\gamma^+}, P_{\zeta^+}$, full Boundary Equation with Projection (, `bep_iff`), reduced BEP on $\gamma^+$ (, `bep_reduced_exteriorUnique_iff`, unconditional `bep_reduced_1dO2_iff` and `bep_reduced_2dO2_iff` for $\sigma \ge 0$), augmented cut-cell BEP (, `new_bep_iff`, `new_bep_exists_sol_iff`), discrete Green's formula (, `discreteGreen_eq_on_nPlus`), assembled 1D/2D O2 & O4 local-basis boundary systems (`BoundaryEqs1DO2`, `BoundaryEqs1DO4`, `BoundaryEqs2DO2`, `BoundaryEqs2DO2GenBC`, `BoundaryEqs2DO4`) with square-system cardinality theorems (`boundaryEqs2DO2_square_card`, `boundaryEqs2DO4_square_card`), and Algorithm 1 (, `localDpmReconstruct_spec`).
  - Antisymmetric discrete sine transform (DST-I) fast Poisson solvers in 1D, 2D, and 3D second order (`fst1d2hSolve`, `fst2d2hSolve`, `fst3d2hSolve`) and 1D and 2D fourth order (`fst1d4hSolve`, `fst2d4hSolve`), positive definiteness (`posDef_neg_l1d2h`, `posDef_neg_l2d2h`, `posDef_neg_l1d4h`, `posDef_neg_l2d4h`), and uniform $\ell^\infty$ inverse bounds (`l1d2h_linf_bound`, `l2d2h_linf_bound`, `l1d4h_linf_bound`).
- **Section 3 (`tex/theory.tex`)**:
  - Continuous differential potential and discrete difference potential, extension invariance on $N^+$ (`diffPotential_eq_discDiffPotentialN0_on_nPlus`), operator approximation lemma (, `lemma_lap`, `lemma_lap_1dO2`, `lemma_lap_2dO2`, `lemma_lap_1dO2_contDiff`), density-perturbation lemma (, `lemma_ugamma_1dO2`, `lemma_ugamma_2dO2`), and max-norm convergence theorem (, `thm_conv_1dO2`, `thm_conv_2dO2`, `thm_conv_discreteGreen_1dO2`, `thm_conv_discreteGreen_2dO2`).
  - Two-stage Sherman–Morrison–Woodbury invertibility (`isUnit_dirichletO2Matrix`), uniform $\ell^\infty$ inverse operator-norm bound (`dirichletO2Matrix_inv_rowSum_le`, `dirichletO2Matrix_inv_linftyOpNorm_le`), equivalence with and unique solvability of the coupled 1D O2 boundary equation system (`boundaryEqs1DO2_iff_dirichletO2Matrix`, `existsUnique_boundaryEqs1DO2`), end-to-end $\mathcal{O}(h^2)$ density and interior accuracy on $C^4$ solutions (, `thm_O2_density_accuracy`, `thm_O2_density_accuracy_phi1Node`, `thm_O2_density_accuracy_continuous`, `localDpm_1dO2_dirichlet_error_le`), and failure of non-negativity for the fourth-order cubic basis (`o4_nonnegativity_failure`).
- **Section 4 (`tex/numerics.tex`)**:
  - Exact analytical PDE identities for the manufactured test solution $u(x,y) = \sin(x)\cos(y)$ (`laplacian_manufacturedSol`, `helmholtz_manufacturedSol`) and level-set benchmark domains: axis-aligned ellipse $\psi(x,y) = x^2 + \alpha^2 y^2 - 1$ inside $[-1.2, 1.2]^2$ with outward unit normal and Robin boundary residual (`ellipseDomain`, `ellipseOutwardNormal`, `robinBoundaryResidual`), perforated unit-disk domain $\psi = \psi_1 \psi_2 \psi_3$ inside $[-1.15, 1.15]^2$ (`multiConnectedDomain`), and barycentric triangular domain with vertices $(0.5, 0.9), (0.9, -0.2), (-0.9, -0.9)$ and determinant $\Delta = -113/50$ inside $[-1.1, 1.1]^2$ (`triangleDomain`, `triangleDelta_eq`). Empirical convergence tables and runtime plots are outside formal proof scope.

See `## Formalization Notes` for statement discrepancies noted during formalization of `arXiv:2211.06133v1` and their verified Lean 4 counterexamples.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2211_06133/Defs.lean` | Core structures (`StencilGrid`, `AuxProblem`, `AuxProblem.IsSolution`, `LevelSetDomain`) |
| `Papers/arxiv_2211_06133/PointSets.lean` | Discrete point sets (`mMinus`, `nZero`, `nPlus`, `nMinus`, `gamma`, `gammaPlus`, `gammaMinus`), 1D/2D stencils, cut-cell sets (`etaPoints`, `omegaPoints`, `zetaPoints`, `zetaPlus`, `zetaMinus`), O4 layers |
| `Papers/arxiv_2211_06133/LocalBasis.lean` | 1D/2D O2 & O4 local bases (`phi1`, `phi3`, `phi11Node`, `phi33Node`), Lagrange interpolation equivalence, Taylor bounds, extrapolations (`extrapO2`, `extrapO4`) |
| `Papers/arxiv_2211_06133/FastPoisson.lean` | 1D/2D/3D O2 & 1D/2D O4 DST-I fast Poisson solvers (`alg:fst`), positive definiteness, uniform $\ell^\infty$ inverse bounds |
| `Papers/arxiv_2211_06133/DifferencePotentials.lean` | Particular solutions, difference potentials, projections, `thm:bep`, `thm:bep_reduced`, `prop:new_bep`, discrete Green's formula, Algorithm 1 (`alg:local_dpm`) |
| `Papers/arxiv_2211_06133/BoundarySystems.lean` | Coupled 1D/2D O2 & O4 local-basis boundary equation systems, concrete 1D/2D O2 Helmholtz & Poisson `AuxProblem` instances, exterior uniqueness & witnesses |
| `Papers/arxiv_2211_06133/Convergence.lean` | Differential vs. difference potentials, discrete maximum principle on $N^+$, `lemma:lap`, `lemma:ugamma`, `thm:conv`, source-discrepancy counterexamples |
| `Papers/arxiv_2211_06133/DensityAccuracy.lean` | Sherman–Morrison–Woodbury proof of `thm:O2_density_accuracy`, `BoundaryEqs1DO2` matrix equivalence & unique solvability, smooth $C^4$ $\mathcal{O}(h^2)$ accuracy |
| `Papers/arxiv_2211_06133/NumericalSetups.lean` | Section 4 manufactured solution PDE identities and level-set benchmark geometries |
| `Papers/arxiv_2211_06133.lean` | Root entry point re-exporting all modules under standard Lean axioms |
