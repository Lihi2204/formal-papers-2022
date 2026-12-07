# Born-Oppenheimer and the Geometry of Ray Space (`arXiv:2208.03001v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms* (`arXiv:2208.03001v2`, J. Phys. A: Math. Theor., DOI `10.1088/1751-8121/aca63b`).

All declarations are contained in `namespace Papers.arxiv_2208_03001`, proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), and organized across the 15 leaf modules under `Papers/arxiv_2208_03001/`.

## Source & Attribution

- **Title**: *Born-Oppenheimer and the Geometry of Ray Space*
- **Author(s)**: Joseph Samuel
- **Copyright**: Copyright © 2022 Joseph Samuel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03001 (`arXiv:2208.03001v2`); DOI: 10.1088/1751-8121/aca63b; arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, derivations, geometric identities, no-go theorems, scaling laws, and static cold-atom trap constructions across Sections 1–8 of `mainclean.tex` (`arXiv:2208.03001v2`), including the Figure 1 (`geomwaveguide.pdf`) `N = 10` waveguide barrier profile:

- **Sections 1–3 (Spin-1/2 toy model & reduced Hamiltonian)**: Fast Pauli Hamiltonian `H_f = -μ B · σ` on `ℂ²`, Bloch-sphere spectral characterization, local unitary diagonalization `U† H_T U`, Maurer-Cartan flatness of the induced `U(n)` gauge connection `ωᵢ = U† ∂ᵢ U`, projector splitting into minimal-coupling Berry terms `(∇ᵢ + Aᵢ)²` and geometric scalar potential `V_geom = (ħ²/2m) ∑ᵢ (‖∂ᵢ e₊‖² - ‖⟨e₊ | ∂ᵢ e₊⟩‖²)`, nonnegativity and constant-direction characterization, and a joint non-vacuity witness (`toyModel_nonvacuous`).
- **Section 4 (Geometry of ray space)**: Fubini-Study overlap law `|⟨u | v⟩| = cos(d_FS([u], [v])) = cos(θ / 2)` on `ℂℙ¹ = S²`, gauge invariance of the Fubini-Study Hermitian form and metric, identification with the density-matrix trace metric `(1/2) Re Tr(ρ̇₁ ρ̇₂)`, Berry curvature as the antisymmetric symplectic part, Bargmann invariant and `±1` quantization for time-reversal-invariant (real) states, Bloch-sphere pullback `γᵢⱼ = (1/4) ⟨∂ᵢ n̂, ∂ⱼ n̂⟩`, contraction with positive semidefinite inverse spatial metrics, and a smooth degenerate pullback witness (`pullback_degeneracy_example`).
- **Section 5 (Isolating separate effects & discrepancy resolution)**: Concrete magnetic field configurations isolating `V_dyn` (unidirectional field), `A_geom` (constant-magnitude helical field with nonzero `2π`-periodic holonomy `-i π (1 - 1/√2)` in `berryPhase_ex2GroundState_nonzero` and vanishing local 3D curvature `Fᵢⱼ = 0` in `berryCurvature_ex2GroundState_zero`), and `V_geom` (`(ħ²/8m)(a'(y))²` with `Aᵢ = 0`). Two minor statement discrepancies in Section 5 of `arXiv:2208.03001v2` (the sign of `Aᵢ` in Eq. (28) vs. Eq. (18) and the Pauli-axis/eigenstate sign in Example 3) are formally refuted by counterexample theorems and repaired in `MagneticFields.lean`; see [Formalization Notes](#formalization-notes).
- **Section 6 (Multi-level molecular Hamiltonian & quantum geometric tensor)**: Hellmann-Feynman theorem, completeness relation, identification of the quantum geometric tensor `𝒱ᵢⱼ` with `⟨∂ᵢ eₙ | (I - |eₙ⟩⟨eₙ|) | ∂ⱼ eₙ⟩`, real-part Fubini-Study pullback, positive semidefiniteness and mass-weighted nuclear metric contraction, imaginary-part Berry curvature `Fᵢⱼ`, and smooth witnesses—formalized both for arbitrary finite-dimensional `N`-level Hermitian matrix Hamiltonians (`GeometricTensor.lean`, witness `sphereBloch_qgt_witness`) and for arbitrary (possibly infinite-dimensional) complex Hilbert spaces `ℋ` with unbounded symmetric `LinearPMap` molecular Hamiltonians `H_f(R) = H₀ + V_Ne(R)` and a `HilbertBasis` of eigenstates (`GeometricTensorHilbert.lean`, including automatic unconditional convergence of the QGT series via `HilbertBasis.hasSum_inner_mul_inner`, exact specialization `quantumGeometricTensor_eq_hilbert`, and the unbounded `ℓ²(ℕ, ℂ)` witness `ell2Bloch_qgt_witness`).
- **Section 7 (Cold-atom trapping, Earnshaw's & Wing's theorems, and scaling laws)**: Earnshaw's theorem for harmonic potentials, Wing's identity `Δ‖B‖ = ‖B‖ ∑ᵢ ‖∂ᵢ B̂‖² ≥ 0` and strict local minimum exclusion via the strong maximum principle, curl-freeness and non-divergence-freeness of `E_geom = -∇V_geom`, exact complex Biot-Savart formulas and harmonicity for `N`-wire waveguides and the 12-wire cube trap, strict 2D transverse confinement for all `N ≥ 3` waveguides, `2π k / N` symmetry and the Figure 1 (`N = 10`) confining-barrier/asymptotic-falloff profile, strict 3D quadratic confinement at `p₀ = (-1/4, 0, 0)` for the 12-wire cube trap (`CubeTrapMin.lean`), an explicit topological homeomorphism `≃ₜ S²` for every sufficiently small local equipotential level set around `p₀` (`cubeTrap_equipotentials_homeomorph_sphere` in `CubeTrapEquipotentials.lean`), and the `1/f²` spatial and `c` field-magnitude scaling laws.
- **Section 8 (Spin-state symmetry)**: Quaternionic anti-unitary spin-flip operator reversing `V_dyn` and `A_geom` (`Fᵢⱼ`) while preserving `V_geom` (`spinFlip_opposite_dyn_berry_same_vgeom`).

### Physical Remarks Outside Formal Theorem Statements

Contextual physics narratives, dimensional estimates, and experimental comparisons in the source paper—the classical bicycle-wheel/tea-bag analogy (Section 1), the adiabaticity scale heuristic `(dR/dt)·∇B̂ ≪ μ|B|/ħ` (Sections 2–3), numerical Zeeman and millimeter-vs-micron atomic clock comparisons (`10¹⁰ Hz ~ 10⁻⁵ eV`, Section 7), and the molecular `m_e / M_N` magnitude estimate and birefringent liquid-crystal optics analogy (Section 8)—are qualitative physics commentary rather than formal mathematical claims; the mathematical identities, mass-weighted nonnegativity, and `1/f²` / `c` scaling theorems underlying them are proved in full.

## Module Inventory

| Module | Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2208_03001/Defs.lean) | Core definitions (§§1–7) | `ketPlus`, `ketMinus`, `ketBra`, `projPlus`, `projMinus`, `blochVec`, `blochVec_eq_blochMap_perm`, `blochDensityMatrix`, `unitVec`, `pauliHam`, `dynPotential`, `partialDeriv`, `matrixPartialDeriv`, `unitaryGaugeField`, `covariantDeriv`, `berryConnection`, `berryCurvatureFromConn`, `geomScalarPotential`, `geomScalarPotentialBloch`, `fubiniStudyHerm`, `fubiniStudyMetric`, `densityMetric`, `quantumGeometricTensor`, `pmapApply`, `hilbertFubiniStudyHerm`, `hilbertFubiniStudyMetric`, `hilbertBerryConnection`, `hilbertGeomScalarPotential`, `quantumGeometricTensorHilbert`, `singleWireField`, `waveguideField`, `fourWireTransverse`, `cubeTrapField` |
| [ToyModel.lean](Papers/arxiv_2208_03001/ToyModel.lean) | Spin-1/2 model & reduced Hamiltonian (§§1–3) | `pauliHam_eigen_neg_iff`, `exists_eigenbasis_pauliHam`, `conj_pauliHam_unitary`, `unitaryGaugeField_skewHerm`, `unitaryGaugeField_flat`, `transformed_totalHam_eq`, `berryConnection_re_eq_zero`, `covariantDeriv_projPlus_split`, `reduced_hamiltonian_identity`, `geomScalarPotential_nonneg`, `geomScalarPotential_eq_zero_iff_collinear`, `geomScalarPotential_eq_bloch`, `geomScalarPotentialBloch_eq_zero_on_connected_iff`, `toyModel_nonvacuous` |
| [RaySpace.lean](Papers/arxiv_2208_03001/RaySpace.lean) | Ray space metric, overlap & Bargmann invariant (§4) | `inner_sq_eq_blochVec_dot`, `norm_inner_eq_cos_fubiniStudyDist`, `fubiniStudyDist_eq_half_blochAngle`, `fubiniStudyHerm_gauge_invariant`, `fubiniStudyMetric_posSemidef`, `berryCurvatureFromConn_eq_fubiniStudyHerm_sub`, `densityMetric_eq_fubiniStudyMetric`, `bargmannInvariant_gauge_invariant`, `bargmannInvariant_eq_one_or_neg_one_of_real`, `berryConnection_eq_zero_of_real` |
| [BlochPullback.lean](Papers/arxiv_2208_03001/BlochPullback.lean) | Bloch pullback metric & degeneracy (§4) | `matrixPartialDeriv_blochDensityMatrix`, `pullback_bloch_metric_eq`, `blochPullbackMetric`, `pullback_metric_posSemidef`, `contraction_posSemidef_nonneg`, `contraction_one_blochPullbackMetric_eq_geomScalarPotentialBloch`, `pullback_degeneracy_example` |
| [GeometricTensor.lean](Papers/arxiv_2208_03001/GeometricTensor.lean) | Finite-dimensional multi-level QGT (§6) | `hellmann_feynman_inner`, `sum_ketBra_orthonormal_eq_one`, `quantumGeometricTensor_eq_proj_inner`, `fubiniStudyHerm_eq_quantumGeometricTensor`, `quantumGeometricTensor_conj_symm`, `quantumGeometricTensor_real_part_eq_fubiniStudy`, `quantumGeometricTensor_real_part_posSemidef_and_contraction`, `quantumGeometricTensor_mass_weighted_contraction_nonneg`, `quantumGeometricTensor_imag_part_eq_berryCurvature`, `sphereBloch_qgt_witness` |
| [GeometricTensorHilbert.lean](Papers/arxiv_2208_03001/GeometricTensorHilbert.lean) | General Hilbert-space & unbounded `LinearPMap` QGT (§6) | `linearPMap_add_isFormalAdjoint`, `molecularHam_partialDeriv_eq`, `hellmann_feynman_hilbert`, `hilbert_fubiniStudyHerm_eq_tsum`, `quantumGeometricTensorHilbert_eq_fubiniStudyHerm`, `quantumGeometricTensorHilbert_conj_symm`, `quantumGeometricTensorHilbert_real_part_eq_fubiniStudy`, `quantumGeometricTensorHilbert_real_part_posSemidef_and_contraction`, `quantumGeometricTensorHilbert_mass_weighted_contraction_nonneg`, `quantumGeometricTensorHilbert_imag_part_eq_berryCurvature`, `quantumGeometricTensor_eq_hilbert`, `ell2Bloch_qgt_witness` |
| [MagneticFields.lean](Papers/arxiv_2208_03001/MagneticFields.lean) | Field examples, discrepancies, Earnshaw/Wing & scaling (§§5, 7) | `slowmode_sign_discrepancy`, `exists_const_groundState_unidirectional`, `ex2Field`, `berryPhase_ex2GroundState`, `berryPhase_ex2GroundState_nonzero`, `berryCurvature_ex2GroundState_zero`, `ex3_literal_pauli_mismatch`, `ex3_literal_ket_is_excited_state`, `ex3_repaired_field`, `ex3_repaired_berryCurvature_zero_and_nonneg`, `earnshaw_no_strictLocalMin`, `laplacian_norm_harmonic_eq`, `wing_no_strictLocalMin`, `scaling_spatial_dynPotential`, `scaling_spatial_geomPotentialBloch`, `scaling_field_magnitude` |
| [GeomElectricField.lean](Papers/arxiv_2208_03001/GeomElectricField.lean) | Geometric electric field & analytic lifting (§7) | `e2ToComplex`, `harmonicAt_conj_of_analyticAt`, `cauchyRiemann_partialDerivs`, `harmonicAt_comp_proj01`, `norm_sq_partialDeriv_unitVec`, `geomElectricField`, `geomElectricField_curl_zero`, `geomElectricField_non_divFree_witness`, `singleWireField_complex_eq`, `singleWireField_harmonicAt`, `singleWireField_div_zero` |
| [Waveguide.lean](Papers/arxiv_2208_03001/Waveguide.lean) | `N`-wire waveguide Biot-Savart & 2D confinement (§7) | `waveguideHolo`, `waveguideField_complex_eq`, `waveguideField_harmonicOnNhd`, `waveguide_wing_no_strictLocalMin`, `waveguide_vgeom_bounds`, `waveguide_axis_potential`, `waveguide_strictLocalMin_transverse` |
| [WaveguideFig1.lean](Papers/arxiv_2208_03001/WaveguideFig1.lean) | Waveguide symmetry & Figure 1 (`N = 10`) profile (§7) | `zAxisRotation`, `waveguide_rotational_symmetry`, `waveguide_fig1_n10` |
| [CubeTrap.lean](Papers/arxiv_2208_03001/CubeTrap.lean) | 12-wire cube trap Biot-Savart & Wing no-go (§7) | `fourWireHolo`, `fourWireTransverse_complex_eq`, `fourWireTransverse_harmonic_and_derivs`, `cycleCoordsLIE`, `cubeTrapField_eq_decomp`, `cubeTrapField_harmonicOnNhd`, `cubeTrap_wing_no_strictLocalMin` |
| [CubeTrapHoloJets.lean](Papers/arxiv_2208_03001/CubeTrapHoloJets.lean) | Cube trap partial derivatives & complex 2-jets (§7) | `cubeTrapGHolo`, `cubeTrapGpHolo`, `cubeTrap_g_coord_jets`, `cubeTrap_gp_coord_jets`, `cubeTrapField_partialDerivs` |
| [CubeTrapMin.lean](Papers/arxiv_2208_03001/CubeTrapMin.lean) | Strict 3D local minimum for the 12-wire cube trap (§7) | `cubeTrap_strictLocalMin` |
| [CubeTrapEquipotentials.lean](Papers/arxiv_2208_03001/CubeTrapEquipotentials.lean) | Spherical `S²` topology of local cube-trap equipotentials (§7) | `cubeTrap_equipotentials_homeomorph_sphere` |
| [SpinSymmetry.lean](Papers/arxiv_2208_03001/SpinSymmetry.lean) | Spin-flip symmetry of `V_dyn`, `A_geom`, `V_geom` (§8) | `spinFlipLIE`, `spinFlip`, `blochVec_spinFlip`, `ketBra_add_spinFlip`, `spinFlip_opposite_dyn_berry_same_vgeom` |

## Upstream Canonical Carriers Reused

- `EuclideanSpace ℝ (Fin d)`, `EuclideanSpace ℂ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `LinearPMap`, `LinearPMap.IsFormalAdjoint`, `HilbertBasis`, `lp` (`Mathlib.Analysis.InnerProductSpace.LinearPMap`, `Mathlib.Analysis.InnerProductSpace.l2Space`)
- `Matrix (Fin n) (Fin n) ℂ`, `Matrix.unitaryGroup`, `Matrix.PosSemidef` (`Mathlib.LinearAlgebra.Matrix.*`)
- `InnerProductSpace.HarmonicAt`, `InnerProductSpace.HarmonicOnNhd`, `Δ` (`Mathlib.Analysis.InnerProductSpace.Harmonic.Basic`, `Mathlib.Analysis.InnerProductSpace.Laplacian`)
- `TauCeti.pauli`, `TauCeti.isHermitian_pauli`, `TauCeti.pauli_mul_self`, `TauCeti.trace_pauli_mul_pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`)
- `TauCeti.eventually_eq_of_laplacian_nonpos_of_isLocalMin`, `TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff`, `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply` (`TauCeti.Analysis.InnerProductSpace.*`)
- `Matrix.blochMap`, `Matrix.norm_sq_blochMap` (`PaperLib.Analysis.Matrix.NumericalRangeTwo`)
- `TauCeti.ComplexProjectiveSpace`, `TauCeti.ComplexProjectiveSpace.fubiniStudyDist`, `TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist` (`PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2208_03001.GeometricTensorHilbert Papers.arxiv_2208_03001.CubeTrapEquipotentials
lake exe axioms --root Papers
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root .
```

## Formalization Notes

This note documents minor mathematical discrepancies identified in the compiled LaTeX source `mainclean.tex` (`arXiv:2208.03001v2`, Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*, DOI `10.1088/1751-8121/aca63b`) during formalization, together with their Lean 4 counterexamples and sharp repairs in `Papers/arxiv_2208_03001/MagneticFields.lean`.

### 1. Section 5, Eq. (28): Sign of the Berry Connection

- **Source location**: `mainclean.tex:386` (Eq. (28)) vs. `mainclean.tex:273` (Eq. (18)), in `arXiv:2208.03001v2`.
- **Discrepancy**: In Section 3 (`mainclean.tex:264–275`), projecting the kinetic term onto the fast ground eigenstate $|e_+(\vec{R})\rangle$ with connection $A_i = \langle e_+ | \partial_i e_+ \rangle$ (purely imaginary, $\operatorname{Re} A_i = 0$) yields the slow-mode minimal-coupling operator $(\nabla_i + A_i)(\nabla_i + A_i)$, proved in `Papers.arxiv_2208_03001.reduced_hamiltonian_identity` (`ToyModel.lean`). At `mainclean.tex:386`, Eq. (28) instead writes
  $$
  \mathcal{H}_{\mathrm{red}} = V_{\mathrm{dyn}}(\vec{R}) - \frac{\hbar^2}{2m}(\nabla_i - A_i(\vec{R}))(\nabla_i - A_i(\vec{R})) + V_{\mathrm{geom}}(\vec{R}),
  $$
  reversing the sign of $A_i$. Because $A_i$ is purely imaginary, $(\nabla_i - A_i)^2 \neq (\nabla_i + A_i)^2$ in general.
- **Formalized witness**: `Papers.arxiv_2208_03001.slowmode_sign_discrepancy` (`Papers/arxiv_2208_03001/MagneticFields.lean`, proved under standard Lean axioms) exhibits a smooth wave function $\xi(x,y,z) = e^{iy}$ and a constant purely imaginary connection $A = (0, i, 0)$ for which both the $y$-component and the full three-dimensional sum of $(\nabla_i - A_i)^2 \xi$ and $(\nabla_i + A_i)^2 \xi$ differ at the origin ($0$ vs. $-4$).
- **Resolution**: Eq. (18) (`mainclean.tex:273`) gives the exact sign consistent with $A_i = \langle e_+ | \partial_i e_+ \rangle$ and with all downstream Berry-potential calculations in Sections 3–8.

### 2. Section 5, Example 3: Pauli Matrix Assignment and Ground-State Eigenvector

- **Source location**: `mainclean.tex:415–432` (Eq. (30) and surrounding display), in `arXiv:2208.03001v2`.
- **Discrepancy (a) — swapped $\sigma_1$ and $\sigma_3$ components**: At `mainclean.tex:415`, the magnetic field is written as
  $$
  \vec{B}(\vec{R}) = B_0(\cos a(y)\,\hat{i} + \sin a(y)\,\hat{k}),
  $$
  while lines `416–423` write that $H_f = -\mu \vec{B}(\vec{R}) \cdot \vec{\sigma}$ is proportional to $\cos a(y)\,\sigma_3 + \sin a(y)\,\sigma_1 = \begin{bmatrix} \cos a(y) & \sin a(y) \\ \sin a(y) & -\cos a(y) \end{bmatrix}$. Under the standard Pauli basis $(\sigma_1, \sigma_2, \sigma_3)$ corresponding to $(\hat{i}, \hat{j}, \hat{k})$, $\vec{B} \cdot \vec{\sigma} = B_0(\cos a(y)\,\sigma_1 + \sin a(y)\,\sigma_3)$, which disagrees with $B_0(\cos a(y)\,\sigma_3 + \sin a(y)\,\sigma_1)$ whenever $B_0 \neq 0$ and $\sin a(y) \neq \cos a(y)$. Proved in `Papers.arxiv_2208_03001.ex3_literal_pauli_mismatch` (`Papers/arxiv_2208_03001/MagneticFields.lean`, under standard Lean axioms).
- **Discrepancy (b) — excited state in place of ground state**: At `mainclean.tex:427–432` (Eq. (30)), the ket written as the ground state of $-\mu B_0 (\cos a(y)\,\sigma_3 + \sin a(y)\,\sigma_1)$ is $(\sin(a(y)/2), -\cos(a(y)/2))^\top$. Direct multiplication shows this state has eigenvalue $+\mu B_0$ (the excited state for $\mu B_0 > 0$) rather than the ground-state eigenvalue $-\mu B_0$. Proved in `Papers.arxiv_2208_03001.ex3_literal_ket_is_excited_state` (`Papers/arxiv_2208_03001/MagneticFields.lean`, under standard Lean axioms).
- **Sharp repair**: Taking the repaired divergence-free field `ex3RepairedField` $\vec{B}_{\mathrm{rep}}(x,y,z) = B_0(\sin a(y), 0, \cos a(y))$ and the ground state `ex3GroundState` $|e_+(y)\rangle = (\cos(a(y)/2), \sin(a(y)/2))^\top$ gives $\vec{\nabla}\cdot\vec{B}_{\mathrm{rep}} = 0$, $H_f = -\mu B_0(\cos a(y)\,\sigma_3 + \sin a(y)\,\sigma_1)$, exact ground eigenvalue $-\mu B_0$, constant $V_{\mathrm{dyn}} = -\mu B_0$, vanishing Berry connection $A_i = 0$ and curvature $F = dA = 0$, and $V_{\mathrm{geom}} = (\mathrm{coeff}/4)\,(a'(y))^2 \ge 0$ (`Papers.arxiv_2208_03001.ex3_repaired_field` and companion theorems in `Papers/arxiv_2208_03001/MagneticFields.lean`).

### 3. Section 6 & Section 7 Extensions

- **Section 6 (`GeometricTensorHilbert.lean`)**: Alongside the finite-dimensional `N`-level matrix formulation in `GeometricTensor.lean`, `GeometricTensorHilbert.lean` formalizes Eqs. (31)–(39) on arbitrary (possibly infinite-dimensional) complex Hilbert spaces `ℋ` with unbounded symmetric partially defined operators `H_f(R) = H₀ + V_Ne(R) : ℋ →ₗ.[ℂ] ℋ` (`LinearPMap`) and a `HilbertBasis` of eigenstates `{eₘ(R)}_{m : ι}`, proving automatic convergence of the QGT series, exact recovery of the finite-dimensional case (`quantumGeometricTensor_eq_hilbert`), and a concrete unbounded witness on `ℓ²(ℕ, ℂ)` (`ell2Bloch_qgt_witness`).
- **Section 7 (`CubeTrapEquipotentials.lean`)**: Extending the two-sided quadratic confinement bounds at `p₀ = (-1/4, 0, 0)` from `cubeTrap_strictLocalMin` (`CubeTrapMin.lean`), `cubeTrap_equipotentials_homeomorph_sphere` constructs an explicit topological homeomorphism `≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` for every sufficiently small local equipotential level set `{x ∈ Metric.closedBall p₀ r | V x = V p₀ + ε}` (`0 < ε < (1/2) r²`).
