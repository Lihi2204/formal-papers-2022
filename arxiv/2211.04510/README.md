# Generalized Real-space Chern Number Formula and Entanglement Hamiltonian (`arXiv:2211.04510v1`)

Lean 4 formalization of Ruihua Fan, Pengfei Zhang, and Yingfei Gu, *Generalized Real-space Chern
Number Formula and Entanglement Hamiltonian* (`arXiv:2211.04510v1`, `SciPost Phys. 15, 249 (2023)`,
DOI `10.21468/SciPostPhys.15.6.249`), completely verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Generalized Real-space Chern Number Formula and Entanglement Hamiltonian*
- **Author(s)**: Ruihua Fan, Pengfei Zhang, Yingfei Gu
- **Copyright**: Copyright © 2022 Ruihua Fan, Pengfei Zhang, Yingfei Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04510 (`arXiv:2211.04510v1`); DOI: https://doi.org/10.21468/SciPostPhys.15.6.249; SciPost Phys. 15, 249 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Content & Module Structure

All declarations live in `namespace Papers.arxiv_2211_04510` and are re-exported by
`Papers/arxiv_2211_04510.lean`:

1. **Core Definitions & Operator Trace Infrastructure (`Defs.lean`, `TraceClassDecay.lean`,
   `ExpDecayOperators.lean`)**
   - Single-particle Hilbert space $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$
     (`SingleParticleHilbert`), exponentially localized gapped spectral projectors
     (`GappedProjector`), spatial projectors (`spatialProj`), three-sector and four-quadrant
     partitions (`SectorPartition`, `FourQuadrantPartition`), Kitaev's real-space Chern number
     $\nu(P)$ (Eq. 2.3, `realSpaceChern`), generalized invariants $\alpha_3(m, n)$, $\alpha_2(m, n)$,
     and $\rho(m, n)$ (Eqs. 2.8–2.9, A.1–A.3), and Hall transport relations (Eqs. 2.5, 2.7).
   - Trace-class ideal closure via `TauCeti.OperatorIdealFamily.traceClass` and exponential
     off-diagonal decay bounds (`MatrixExpBound`, `expDecay_isTraceClassOp`).

2. **Topological Invariance & Generalized Real-Space Formulas (`SectorInvariance.lean`,
   `FourQuadrantLemma.lean`, `GeneralizedFormulas.lean`)**
   - Cyclic symmetry, reflection antisymmetry, finite site-reassignment invariance of $\nu(P)$
     (Section 2.1), and base cases $\alpha_3(1, 1) = \alpha_2(1, 1) = \rho(1, 1) = \nu(P)$.
   - Four-quadrant invariance $\rho(m, n) = \nu(P)$ for all $m, n \ge 1$ (Appendix A, Eq. A.3).
   - Recurrence relations (Eqs. A.6, A.9–A.12) and closed-form evaluations
     $\alpha_3(m, n) = \frac{6 m! n!}{(m + n + 1)!}\nu(P)$ (Eqs. 2.8, A.1) and
     $\alpha_2(m, n) = \frac{2 m! n!}{(m + n)!}\nu(P)$ (Eqs. 2.9, A.2), plus finite sector
     reassignment invariance of $\alpha_3(m, n)$ and $\alpha_2(m, n)$.

3. **Momentum-Space TKNN Formula & Non-Vacuous Chern Insulator Witness (`TknnFormula.lean`,
   `QwzDecay.lean`, `ChernInsulatorWitness.lean`)**
   - Equivalence between Kitaev's real-space Chern number $\nu(P)$ and the momentum-space TKNN
     Berry-curvature integral over $[-\pi, \pi]^2$ for translation-invariant Bloch projectors
     (Section 2.1, Eq. 2.4, `tknn_formula`).
   - Explicit two-band Qi–Wu–Zhang (QWZ) Chern insulator witness (`qwzProjector`) with proved
     exponential real-space decay and nontrivial quantized invariant
     `qwzProjector_chern_eq_one : realSpaceChern qwzProjector standardKitaevPartition = 1`.

4. **Smooth Noncommutative Chern Number, Stokes Reduction & Blurred-Edge Derivation
   (`SlowVaryingDiag.lean`, `SmoothRampChern.lean`, `PolarStokes.lean`, `NoncommutativeChern.lean`,
   `SmoothChernLimit.lean`, `SmoothChernSharp.lean`, `SmoothChernBulk.lean`,
   `SmoothChernBlurred.lean`, `SmoothChernBoundaryAux.lean`, `SmoothChernBoundary.lean`)**
   - Regulator-scale independence of smooth half-space ramp commutators
     $2\pi i\,\mathrm{Tr}[P \Pi_x^{\Delta x} P, P \Pi_y^{\Delta y} P] = \nu(P)$ (Eqs. B.4–B.5).
   - Patch-grid Taylor linearization (`patch_linearization_approx`, Eq. B.6), bulk Jacobian
     integral limit $2\pi i\,\mathrm{Tr}(P f_0 P [(P f_1 P)^m, (P f_2 P)^n]) =
     \nu(P) \int f_0\,df_1^m \wedge df_2^n$ (`bulk_gradient_integral_limit`, Eqs. B.2–B.3),
     Stokes boundary contour limit $2\pi i\,\mathrm{Tr}[(P f P)^m, (P g P)^n] =
     \nu(P) \oint_\Sigma f^m dg^n$ (`smooth_boundary_contour_limit`, Eqs. 2.10, B.1, B.7–B.8),
     blurred-edge sharp-to-smooth invariance and Euler Beta evaluation $f_A + g_B = 1$
     (`sharp_to_blurred_commutator_eq`, `blurred_edge_beta_integral`, Eqs. 2.11–2.12, B.9–B.10),
     and the Heisenberg modular flow derivative $\frac{d}{ds} e^{isK} O e^{-isK}|_{s=0} = i[K, O]$
     (`hasDerivAt_modularFlow_zero`, Section 4, Eq. 4.1).

5. **Restricted Spectral Projectors & Entanglement Hamiltonian Hall Formulas
   (`RestrictedProj.lean`, `RestrictedSeries.lean`, `RestrictedReduction.lean`,
   `RestrictedCommutator.lean`, `FermionicFock.lean`, `GaussianStates.lean`,
   `EntanglementConductance.lean`, `MajoranaConductance.lean`, `Section2BandTheory.lean`,
   `MajoranaDoubling.lean`, `HallConductanceBridge.lean`)**
   - Large-disk limit for restricted spectral projector power commutators
     $12\pi i\,\mathrm{Tr}(P_{ABC}[P_{AB}^m, P_{BC}^n]) =
     6\left(\frac{1}{m+n+1} - \frac{m!n!}{(m+n+1)!}\right)\nu(P)$ (Eqs. 3.1, C.1–C.9), reflection
     symmetry under $P_\Omega \mapsto I_\Omega - P_\Omega$ (Eq. 3.2), and Mercator logarithmic
     commutator limits $12\pi i\,\mathrm{Tr}(P_{ABC}[\ln P_{AB}, P_{BC}]) = 3\nu(P)$ and
     $12\pi i\,\mathrm{Tr}(P_{ABC}[\ln P_{AB}, \ln P_{BC}]) = \pi^2 \nu(P)$ (Eq. 3.3).
   - Fermionic Fock space on `ExteriorAlgebra ℂ (ι → ℂ)`, complex and Majorana CAR relations,
     Gaussian ground-state energy minimization and two-point correlations (Eqs. 2.1–2.2, 2.6),
     Majorana spectrum doubling $\nu(P_{\mathrm{Maj}}) = 2\nu(P_{\mathrm{cx}})$ (Eqs. 2.5, 2.7),
     Wick's theorem, Peschel and Fidkowski entanglement Hamiltonians (Eqs. 3.6, 3.10), Lie algebra
     homomorphism $[-i K(A), -i K(B)] = -i K([A, B])$, and end-to-end derivations of the electric
     Hall conductance $\sigma_{xy} = \frac{i}{2}\langle\psi|[K_{AB}, Q_{BC}^2]|\psi\rangle =
     \nu(P)/(2\pi)$ (Eqs. 3.4–3.7) and chiral central charge
     $c_- = \frac{3i}{\pi}\langle\psi|[K_{AB}, K_{BC}]|\psi\rangle = \nu(P)/2$ (Eqs. 3.8–3.11),
     instantiated on both the QWZ Chern insulator (`qwzProjector`) and the decoupled dimer state
     (`dimerProjector`).

6. **Source Discrepancy Counterexamples (`Errata.lean`)**
   - Formalizes standard-Lean-axiom counterexamples (`eq_2_12_missing_chern_counterexample`,
     `eq_b6_missing_prefactor_counterexample`) and sharp repairs for minor typographical omissions
     in `main.tex` (`arXiv:2211.04510v1`).

## Formalization Notes

The compiled LaTeX source (`main.tex`, `arXiv:2211.04510v1`)
contains four minor typographical omissions that are documented with formal counterexamples and
sharp repairs:

1. **Section 2.2, Eq. (2.12) (`main.tex:432`)**: Prints
   $2\pi i \, \mathrm{Tr}[(P A P)^m, (P B P)^n] = \int_0^1 (1 - g_B)^m \, d g_B^n = \frac{m!\, n!}{(m+n)!}$,
   omitting the topological factor $\nu(P)$ on the right-hand side (and writing $2\pi i$ instead of
   $4\pi i$ on the left-hand side, as in Eq. (2.9) and Appendix B, Eq. (B.10) at line 967 where
   $\nu(P)$ is restored). Verified on the trivial projector $P = 0$ by
   `Papers.arxiv_2211_04510.eq_2_12_missing_chern_counterexample` (`Errata.lean`); repaired in
   `Papers.arxiv_2211_04510.alphaTwo_eq` (`GeneralizedFormulas.lean`) and
   `Papers.arxiv_2211_04510.blurred_edge_beta_integral` (`SmoothChernBoundary.lean`).
2. **Appendix B, Eq. (B.6), third line (`main.tex:910`)**: Prints
   $2\pi i \, \mathrm{Tr}_{\mathrm{patch}}(P f_0 P [P f_1 P, P f_2 P]) = 2\pi i \int_{\mathrm{patch}} f_0\, df_1 \wedge df_2 + O((\xi/L)^{3/2})$,
   omitting the prefactor $\nu(P) / (2\pi i)$ on the right-hand side (cf. Eq. (B.3) at line 852).
   Verified on $P = 0$ and compactly supported $C^2$ functions agreeing with $(1, x, y)$ on
   $[0, 1]^2$ by `Papers.arxiv_2211_04510.eq_b6_missing_prefactor_counterexample`
   (`Errata.lean`); repaired in `Papers.arxiv_2211_04510.patch_linearization_approx`
   (`SmoothChernSharp.lean`) and `Papers.arxiv_2211_04510.bulk_gradient_integral_limit`
   (`SmoothChernBulk.lean`).
3. **Appendix A, Eq. (A.6) (`main.tex:743`)**: States
   $\alpha_3(m, n) = \alpha_3(m-1, n) - \alpha_3(m-1, n+1)$ for $n > 1$, whereas $m$ is
   decremented and $n$ is incremented so the domain condition is $m > 1$ and $n \ge 1$ (consistent
   with the subsequent application at $n = 1$ at line 745). Formalized under sharp hypotheses
   `1 < m` and `1 ≤ n` in `Papers.arxiv_2211_04510.alphaThree_rec`
   (`GeneralizedFormulas.lean`).
4. **Section 2.1, Eq. (2.6) (`main.tex:338`)**: Prints
   $\{\chi_j, \chi_l\} = \delta_{jk}$, a typographical index mismatch for $\delta_{jl}$. Formalized
   with $\{\chi_a, \chi_b\} = \delta_{ab}$ in `Papers.arxiv_2211_04510.majorana_car_anticomm`
   (`MajoranaConductance.lean`).
