# Boundary and Interface Methods for Energy-Stable Finite Difference Discretizations of the Dynamic Beam Equation (`arXiv:2210.13131v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gustav Eriksson, Jonatan Werpers, David Niemelä, Niklas Wik, Valter Zethrin, and Ken Mattsson**, *"Boundary and interface methods for energy stable finite difference discretizations of the dynamic beam equation"*, `arXiv:2210.13131v1` (`2022-10-24`; published in *Journal of Computational Physics*, DOI: `10.1016/j.jcp.2023.111907`).

## Scope

- **Namespace**: All declarations reside inside `namespace Papers.arxiv_2210_13131`, re-exported through `Papers/arxiv-2210.13131.lean`.
- **Coverage**: Formalizes all continuous PDE energy identities, clamped/free boundary and piecewise-constant interface well-posedness conditions, diagonal-norm fourth-derivative summation-by-parts (SBP) operators (Definition 1) and boundary $N$-splittings, Lemmas 1–4 for homogeneous beams (clamped/free SAT and projection), Lemmas 5–7 for piecewise homogeneous dual-block beams (interface SAT, interface projection, and hybrid SAT–projection in both single-interface and periodic ring configurations), fourth-order explicit time-stepping consistency, real-nonpositive spectral theory and CFL stability ($k^2 \rho(D) < 12$ and undivided mesh scaling $\tilde D = h^4 D$), analytical separated standing-wave solutions (including transcendental frequency quantization $\cos \beta \cosh \beta = 1$ and periodic ring frequency matching), and an explicit narrow-diagonal second-order `FourthDerivSbpOp` instantiation establishing polynomial consistency, half-$N$ splitting, full constraint rank, and simultaneous positive spectral radius across all schemes. Empirical floating-point error sweeps and benchmark timing tables in Section 7 are outside analytical theorem scope; two minor typographical discrepancies in auxiliary displays are documented with counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2210.13131/Defs.lean` | Continuous $L^2$ inner products and norms, Euler–Bernoulli dynamic beam PDE (`IsHomogBeamSol`), clamped/free/interface conditions (`HasClampedBC`, `HasFreeBC`, `HasBeamInterfaceConds`), discrete $H$-weighted inner products (`hInner`, `hNormSq`), `FourthDerivSbpOp` (Definition 1), `HasSbpSplit`, and $M$-orthogonal constraint projection (`sbpProj`). |
| `Papers/arxiv-2210.13131/ContinuousBeam.lean` | Twice-iterated integration by parts (`integral_timeDeriv_mul_spaceDeriv4`), homogeneous and piecewise homogeneous continuous energy derivatives and conservation (`hasDerivAt_contHomogEnergy`, `contHomogEnergy_eq_of_clamped`, `contHomogEnergy_eq_of_free`, `contHomogEnergy_eq_of_mixed`, `hasDerivAt_contPiecewiseEnergy`, `contPiecewiseEnergy_eq_of_bc_and_interface`, `contPiecewiseEnergy_eq_of_periodic_and_interface`), separated standing waves (`standingWave`), frequency quantization (`clamped_standingWave_freq_eq`, `free_standingWave_freq_eq`, `exists_clamped_standingWave`, `exists_free_standingWave`), ring frequency matching (`piecewise_ring_freq_matching`), and formalization notes counterexamples. |
| `Papers/arxiv-2210.13131/HomogeneousSbp.lean` | Homogeneous beam discretizations: Lemma 1 clamped SAT (`posSemidef_clampedSatBlockMat_iff`, `clampedSat_energy_hasDerivAt_zero`, `clampedSatSystemMat_isSelfAdjoint_negSemidef`), Lemma 2 clamped projection (`clampedProj_energy_hasDerivAt_zero`, `clampedProjSystemMat_isSelfAdjoint_negSemidef`), Lemma 3 free SAT (`freeSat_energy_hasDerivAt_zero`, `freeSatSystemMat_isSelfAdjoint_negSemidef`), Lemma 4 free projection (`freeProj_energy_hasDerivAt_zero`, `freeProjSystemMat_isSelfAdjoint_negSemidef`), and the half-$N$ splitting criterion (`hasSbpSplit_of_half_posSemidef`). |
| `Papers/arxiv-2210.13131/MultiblockSat.lean` | Kronecker dual-block operators (`kronecker_finTwo_eq_fromBlocks`, `dualMassMat`, `dualDiffMat`, `dualMassNormMat`), Lemma 5 interface SAT (`posSemidef_dualSatA1_iff`, `posSemidef_dualSatA2_iff`, `dualSat_interface_energy_hasDerivAt`, `dualSat_energy_hasDerivAt_zero`, `dualSatSystemMat_isSelfAdjoint_negSemidef`), two-block IBVP free-outer SAT (`dualIbvpFreeSatSystemMat_isSelfAdjoint_negSemidef`), and periodic ring SAT (`dualRingSatSystemMat_isSelfAdjoint_negSemidef`). |
| `Papers/arxiv-2210.13131/MultiblockProj.lean` | Lemma 6 interface projection (`dualProj_interface_energy_hasDerivAt`, `dualProj_energy_hasDerivAt_zero`, `dualProjSystemMat_isSelfAdjoint_negSemidef`, `dualRingProjSystemMat_isSelfAdjoint_negSemidef`) and Lemma 7 hybrid SAT–projection (`dualHybrid_interface_energy_hasDerivAt`, `dualHybrid_energy_hasDerivAt_zero`, `dualHybridSystemMat_isSelfAdjoint_negSemidef`, `dualRingHybridSystemMat_isSelfAdjoint_negSemidef`). |
| `Papers/arxiv-2210.13131/TimeIntegration.lean` | Generalized congruence diagonalization and real nonpositive spectrum (`exists_congruence_diag_neg_of_posDef_mul`, `complex_root_charpoly_real_nonpos_of_posDef_mul`), intrinsic spectral radius (`sbpSpectralRadius`), fourth-order explicit time-stepping Taylor consistency (`timeStep4thOrder_first_step_taylor`, `timeStep4thOrder_step_taylor`), modal sharpness at $k^2 \rho(D) = 12$, full-vector CFL stability (`timeStep4thOrder_cfl_bounded_of_mem_range`, `timeStep4thOrder_cfl_split_bounded`), and undivided mesh scaling (`undivided_cfl_iff`). |
| `Papers/arxiv-2210.13131/SecondOrderSbp.lean` | Boundary-stencil linear independence (`HasIndepBoundaryStencils`), end-to-end spectral and CFL stability corollaries across Sections 4–6 (`HasRealNonposSpectrumAndCfl`), and concrete narrow-diagonal second-order `FourthDerivSbpOp` (`secondOrderSbpOp`) proving interior 5-point stencil, polynomial consistency, `HasSbpSplit`, full constraint rank, and simultaneous positive undivided spectral radius (`secondOrderSbpOp_spectralRadius_pos`). |

## Formalization Notes

Source paper: Gustav Eriksson, Jonatan Werpers, David Niemelä, Niklas Wik, Valter Zethrin, and Ken Mattsson, *"Boundary and interface methods for energy stable finite difference discretizations of the dynamic beam equation"*, `arXiv:2210.13131v1` (`2022-10-24`, DOI: `10.1016/j.jcp.2023.111907`).

All analytical lemmas and stability results of `arXiv:2210.13131v1` hold under standard Lean axioms. Two minor typographical discrepancies in displayed auxiliary expressions are recorded below together with their Lean repairs and counterexamples in `Papers/arxiv-2210.13131/ContinuousBeam.lean`.

### 1. Factor of `2` in the Continuous Piecewise Energy Derivative (`report.tex`, lines 354–360 and 378–385)

- **Compiled location**: Section 5.1 (`report.tex`, Equation (39) on lines 354–360 and Equations (43)–(44) on lines 378–385 of `arXiv:2210.13131v1`).
- **Note**: The piecewise energy is defined without a factor of $\frac{1}{2}$ as
  $$E^{(a,b)} = b^{(1)} \|u_t^{(1)}\|^2 + b^{(2)} \|u_t^{(2)}\|^2 + a^{(1)} \|u_{xx}^{(1)}\|^2 + a^{(2)} \|u_{xx}^{(2)}\|^2,$$
  matching the homogeneous energy convention of Section 4.1 (Equation (6), lines 132–138, where $\frac{d}{dt} E = 2a[-u_t u_{xxx} + u_{tx} u_{xx}]_{x_l}^{x_r}$). Differentiating $E^{(a,b)}$ in time and integrating by parts twice on $[x_l, 0]$ and $[0, x_r]$ yields an overall factor of $2$ multiplying the boundary and interface flux terms:
  $$\frac{d}{dt} E^{(a,b)} = 2 a^{(1)} \bigl[u_{tx}^{(1)} u_{xx}^{(1)} - u_t^{(1)} u_{xxx}^{(1)}\bigr]_{x_l}^{0} + 2 a^{(2)} \bigl[u_{tx}^{(2)} u_{xx}^{(2)} - u_t^{(2)} u_{xxx}^{(2)}\bigr]_{0}^{x_r},$$
  whereas lines 355 and 379 omit the prefactor $2$ (which reappears in the corresponding semi-discrete estimate Equation (60) on lines 540–547). When homogeneous outer boundary conditions and the interface conditions (45) hold, the boundary and interface flux terms vanish, so the conservation identity $\frac{d}{dt} E^{(a,b)} = 0$ (line 397) is unaffected.
- **Formalization & counterexample**:
  - Amended identities: `Papers.arxiv_2210_13131.hasDerivAt_contPiecewiseEnergy` and `Papers.arxiv_2210_13131.hasDerivAt_contPiecewiseEnergy_of_interface` prove the exact derivative with the prefactor $2$, followed by `hasDerivAt_contPiecewiseEnergy_zero` under homogeneous outer boundary conditions.
  - Counterexample to the unscaled formula: `Papers.arxiv_2210_13131.piecewiseEnergy_deriv_ne_singleFlux_counterexample` constructs smooth standing-wave solutions $u_1(x, t) = u_2(x, t) = \cos t \, (\cosh x + \cos x)$ on $[-1, 0]$ and $[0, 1]$ with $a_1 = a_2 = b_1 = b_2 = 1$ satisfying `IsHomogBeamSol` on both blocks and `HasBeamInterfaceConds` across $x = 0$, for which $\mathrm{singleFlux} > 0$ at $t_0 = \pi / 4$ and $\frac{d}{dt} E^{(a,b)}(t_0) = 2 \cdot \mathrm{singleFlux} \ne \mathrm{singleFlux}$.

### 2. Sign Swap of $A_3$ and $A_4$ in Clamped Standing-Wave Parameters (`report.tex`, Appendix A, Table 4, lines 805–820)

- **Compiled location**: Appendix A, Table 4 (`report.tex`, lines 805–820 of `arXiv:2210.13131v1`), paired with the standing-wave ansatz (75) (lines 663–673).
- **Note**: For the spatial profile
  $$X(x) = A_1 \cosh(\beta x) + A_2 \cos(\beta x) + A_3 \sin(\beta x) + A_4 \sinh(\beta x)$$
  on $[0, 1]$ with clamped boundary conditions $X(0) = X'(0) = X(1) = X'(1) = 0$ and $A_1 = 1$, $A_2 = -1$, $\cos \beta \cosh \beta = 1$ ($\beta \approx 4.730040744862704$), the left slope condition $X'(0) = \beta (A_3 + A_4) = 0$ gives $A_4 = -A_3$, and the right endpoint condition $X(1) = (\cosh \beta - \cos \beta) + A_3 (\sin \beta - \sinh \beta) = 0$ gives
  $$A_3 = \frac{\cosh \beta - \cos \beta}{\sinh \beta - \sin \beta} \approx +0.982502214576238, \qquad A_4 = -A_3 \approx -0.982502214576238.$$
  In Table 4, the Clamped column prints $A_3 = -0.982502214576238$ and $A_4 = +0.982502214576238$, interchanging the signs of $A_3$ and $A_4$.
- **Formalization & counterexample**:
  - Exact analytical parameterization and existence: `Papers.arxiv_2210_13131.hasClampedBC_standingWave_of_freq_eq` and `Papers.arxiv_2210_13131.exists_clamped_standingWave` prove that for the root $\beta \in (\pi, 2\pi)$ of $\cos \beta \cosh \beta = 1$, setting $A_1 = \sin \beta - \sinh \beta$, $A_2 = -(\sin \beta - \sinh \beta)$, $A_3 = \cos \beta - \cosh \beta$, and $A_4 = -(\cos \beta - \cosh \beta)$ (with $A_3 / A_1 = (\cosh \beta - \cos \beta) / (\sinh \beta - \sin \beta) > 0$ and $A_4 = -A_3$) yields a non-trivial exact solution satisfying both `IsHomogBeamSol` and `HasClampedBC`.
  - Counterexample to the printed signs: `Papers.arxiv_2210_13131.clampedStandingWave_printedSign_not_hasClampedBC` proves that for any $a, b > 0$, the standing wave with Table 4's printed clamped parameters $(A_1, A_2, A_3, A_4, \beta) = (1, -1, -0.982502214576238, 0.982502214576238, 4.730040744862704)$ solves `IsHomogBeamSol a b 0 1 Set.univ` but satisfies $X(1) > 100$, giving a counterexample to `HasClampedBC 0 1 Set.univ`.

## Source & Attribution

- **Title**: *Boundary and interface methods for energy stable finite difference discretizations of the dynamic beam equation*
- **Author(s)**: Gustav Eriksson, Jonatan Werpers, David Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson
- **Copyright**: Copyright © 2022 Gustav Eriksson, Jonatan Werpers, David Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13131 (`arXiv:2210.13131v1`); DOI: https://doi.org/10.1016/j.jcp.2023.111907; *Journal of Computational Physics* (Elsevier Mathematics Journals)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
