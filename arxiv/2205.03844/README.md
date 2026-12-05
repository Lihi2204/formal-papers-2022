# Real Hamiltonian Forms of Affine Toda Field Theories: Spectral Aspects (`arXiv:2205.03844v1`)

## Formalization Notes

This section records mathematical claims, formulas, and typographical adjustments in `arXiv:2205.03844v1`, paired with compiling genuine-carrier counterexamples in `Papers/arxiv-2205.03844/Errata.lean` and adjusted formulations across the formalization.

1. **Missing Kac--Moody marks and constant offset in CATFT Hamiltonian (eq. (15), Section 3.1)**:
   - *Source claim*: `\mathcal{H}_{\mathrm{ATFT}}^{\mathbb{C}} = \frac{1}{2}({\bf p}^0, {\bf p}^0) - \frac{1}{2}({\bf p}^1, {\bf p}^1) + \sum_{k=0}^r e^{-({\bf q}^0, \alpha_k)} \cos(({\bf q}^1, \alpha_k))`.
   - *Why false*: Omitting the Kac--Moody marks `n_k` and constant offset `- 1` yields `\mathcal{H}_{\mathrm{ATFT}}^{\mathbb{C}}(0, 0, 0, 0) = r + 1 \neq 0`, contradicting `\mathrm{Re}\,\mathcal{H}_{\mathrm{ATFT}}(0, 0) = 0` (`erratum_complex_toda_hamiltonian_vacuum_nonzero`).
   - *Adjusted formulation*: Include `d.extMark j` and `- 1` (`complexTodaHamiltonianDensity` in `RealHamiltonianForm.lean`), matching eq. (9) and eq. (21).

2. **Black reflection on white roots (eq. (18), Section 3.1)**:
   - *Source claim*: `\mathcal{C}^\# \alpha_j = \alpha_j` for every white root `\alpha_j \in W_g`, where `\mathcal{C}^\# = S_1` is the product of reflections in the black roots `B_g`.
   - *Why false*: Any vector fixed by `S_b` must be orthogonal to every black root `\beta_k \in B_g`, which fails already for the adjacent white root `\alpha_4` in `E₆⁽¹⁾` (`erratum_blackReflection_white_root_not_fixed`).
   - *Adjusted formulation*: The `+1`-eigenspace `V_+` of `S_b` consists of vectors orthogonal to all black roots (`mem_rhfPlusSubspace_iff_orthogonal_black` in `RealHamiltonianForm.lean`).

3. **Copy-pasted `E₆` minimal root in `E₈⁽¹⁾` (eq. (34), Section 3.4)**:
   - *Source claim*: `\alpha_0 = \frac{1}{2}(e_1 + e_2 + e_3 + e_4 + e_5 - e_6 - e_7 + e_8)`.
   - *Why false*: This vector satisfies neither `-\alpha_0 = \sum_{k=1}^8 n_k \alpha_k` nor `\omega_8 = -\alpha_0 = e_7 + e_8` (`erratum_e8_minimal_root_fails`).
   - *Adjusted formulation*: `\alpha_0 = -(e_7 + e_8)` (`e8MinimalRoot` in `ExceptionalE8.lean`).

4. **Printed `G₂` fundamental weight `\omega_1` (Section 3.6)**:
   - *Source claim*: `\omega_1 = e_1 - e_2 + 2e_3`.
   - *Why false*: `e_1 - e_2 + 2e_3` is not orthogonal to `e_1 + e_2 + e_3` and fails coroot duality `2(\omega_1, \alpha_j)/(\alpha_j, \alpha_j) = \delta_{1j}` against both the printed `e_1 - e_2` and the corrected `G₂` simple roots (`erratum_g2_printed_omega1_fails`).
   - *Adjusted formulation*: `\omega_1 = -e_1 + e_3` in `ℝ³` (`g2FundWeight3D` in `ExceptionalFG.lean`) and `\omega_1 = \sqrt{2}(\varepsilon_1 + \varepsilon_2)` in `𝔼₂` (`g2FundWeight2D`).

5. **Inconsistent `G₂⁽¹⁾` root formula, missing sign on `\alpha_0`, and wrong `l₁` ray angle (eq. (43) in Section 3.6; eq. (84) and eq. (85) in Section 5.2.5)**:
   - *Source claims*: Eq. (43) prints `\alpha_2 = -e_1 + e_2 + e_3` and `\alpha_0 = -e_1 - e_2 + 2e_3`; eq. (84) prints `+\alpha_0 = \sqrt{2}(\varepsilon_1 + 2\varepsilon_2)`; eq. (85) prints `l_1 : \arg \lambda = \pi/12`.
   - *Why false*: `-e_1 + e_2 + e_3` is not orthogonal to `e_1 + e_2 + e_3`, `+\alpha_0 = 3\alpha_1 + 2\alpha_2` has the opposite sign (`-\alpha_0` holds), and `h(G_2) = 6` gives `\pi/6 \neq \pi/12` (`erratum_g2_printed_roots_and_ray_fail`).
   - *Adjusted formulation*: `\alpha_1 = e_2 - e_1`, `\alpha_2 = e_1 - 2e_2 + e_3`, `\alpha_0 = e_1 + e_2 - 2e_3` (`g2Root3D` and `g2Root3D_null_relation` in `ExceptionalFG.lean`) and `spectralRayAngle 6 1 = \pi / 6`.

6. **Missing `\pi` in upper sector bound (eq. (54), Section 4.2)**:
   - *Source claim*: `\Omega_\nu : \frac{\pi(\nu - 1)}{h_g} \leq \arg(\lambda) \leq \frac{\nu}{h_g}` for `\nu = 1, \dots, 2h`.
   - *Why false*: Omitting `\pi` in the upper bound forces `\pi(\nu - 1)/h > \nu/h` whenever `h > 0` and `\nu \ge 2`, making the sector empty (`erratum_printed_sector_empty`).
   - *Adjusted formulation*: Use upper angle `\pi \nu / h_g` (written in `0`-based indexing as `\pi \nu / h \leq \arg \lambda \leq \pi (\nu + 1) / h` in `spectralSector`, `CoxeterSpectral.lean`).

7. **Notation clarification for `C_g` vs. `\tilde{C}_g` in eq. (55) (Section 4.2)**:
   - *Source text*: Eq. (55) writes `\mathcal{O}_j = \sum_{s=0}^{h_g-1} C_g^s(E_{\alpha_j})` in `Q_x = \sum_{j=1}^r q_{j,x}\mathcal{O}_j` for the transformed Lax operator `\mathcal{L}`.
   - *Clarification*: In the transformed operator `\mathcal{L}` (in the diagonal `\tilde{J}` gauge), the reduction automorphism is the Weyl-group realization `\tilde{C}_g` (eq. (51)--(52)) rather than the Cartan-torus realization `C_g` (eq. (48)--(49)), so writing `C_g` without a tilde in eq. (55) is a minor notation slip. Moreover, `Q_x` lies in the `1`-eigenspace of `\tilde{C}_g` (the unweighted orbit sum over `\tilde{C}_g`), whereas `\omega^{-s}`-weighting (as in eq. (53) for `\vec{v}_0`) projects onto the `\omega`-eigenspace. (`erratum_coxeter_unweighted_orbit_eq_zero` and `erratum_sl3_unweighted_orbit_eq_zero` in `Errata.lean` verify only that if the Cartan-torus element `C_g` satisfying `C_g E_{\alpha_j} C_g^{-1} = \omega E_{\alpha_j}` were used literally in an unweighted orbit sum, that sum would vanish for `h > 1`.)

8. **Off-diagonal weight vector in eq. (63) (Section 4.3)**:
   - *Source claim*: `d_{\nu,j}^+(\lambda) - d_{\nu,j}^-(\lambda) = -\ln \langle \omega_j^- | \hat{S}_\nu^- S_\nu^+(\lambda) | \omega_j^+ \rangle`.
   - *Why false*: Pairing `\langle \omega_j^- |` with `| \omega_j^+ \rangle` gives an off-diagonal entry, which vanishes at `S_\nu^- = S_\nu^+ = I` (`erratum_dpm_off_diag_zero_at_one`), making `-\ln 0` undefined.
   - *Adjusted formulation*: Use the diagonal pairing `-\ln \langle \omega_j^- | \hat{S}_\nu^- S_\nu^+(\lambda) | \omega_j^- \rangle` (`weight_pairing_lowest` in `MinimalScatteringData.lean`).

9. **Opposite sign in `E₆⁽¹⁾` projected minimal root (eq. (67), Section 5.2.1)**:
   - *Source claim*: `\alpha_0 = \frac{1}{2}(e_1 + e_2 + e_3 + e_4 + e_5 + \sqrt{3}\,\varepsilon_6)` with `\varepsilon_6 = \frac{1}{\sqrt{3}}(-e_6 - e_7 + e_8)`.
   - *Why false*: With `\alpha_1, \dots, \alpha_6` as printed in eq. (67), `\alpha_0 + \sum_{k=1}^6 n_k \alpha_k \neq 0` (`erratum_e6_del0_null_relation_fails`).
   - *Adjusted formulation*: `\alpha_0 = -\frac{1}{2}(e_1 + e_2 + e_3 + e_4 + e_5 + \sqrt{3}\,\varepsilon_6)` (`e6MinimalRoot6D` in `ExceptionalE6.lean`).

10. **Omitted row, transposed entries, sign differences, and degree for `E₇` (eq. (73) and eq. (74), Section 5.2.2)**:
    - *Source claims*: `C_{E_7}` is written as a `6 \times 7` matrix omitting the `e_6` row, swapping/flipping entries, and `P_{E_7} = z^7 + z^8 - z^4 - z^3 + z + 1`.
    - *Why false*: Rows `0` and `2` of the printed `6 \times 7` array are non-orthogonal (`\langle r_0, r_2 \rangle = -4/16 \neq 0`, `erratum_e7_printed_matrix_rows_not_orthogonal`), and the degree-`8` polynomial cannot equal the characteristic polynomial of any `7 \times 7` matrix (`erratum_e7_printed_charpoly_deg_ne_seven`).
    - *Adjusted formulation*: The `7 \times 7` orthogonal dihedral Coxeter matrix `matrixCE7` satisfies `C_{E_7}^9 = -I_7`, `\det C_{E_7} = -1`, and characteristic polynomial `P_{E_7}(z) = z^7 + z^6 - z^4 - z^3 + z + 1` (`matrixCE7`, `matrixCE7_eq_dihedralCoxeter`, `matrixCE7_charpoly` in `ExceptionalE7.lean`).

11. **Opposite sign for `\det C_{E_8}` (eq. (76), Section 5.2.3)**:
    - *Source claim*: `\det C_{E_8} = -1`.
    - *Why false*: `C_{E_8}` is a product of `8` reflections in `\mathbb{E}_8` and has determinant `+1` (`erratum_e8_det_ne_neg_one`).
    - *Adjusted formulation*: `\det C_{E_8} = 1` (`matrixCE8_det` in `ExceptionalE8.lean`).

12. **Unsigned basis mismatch for `C_{F_4}` (eq. (79), Section 5.2.4)**:
    - *Source claim*: States that `e_1, \dots, e_4` is the basis of `\mathbb{E}_4` in which `C_{F_4} = S_1 \circ S_2` has `(0, 1)` entry `-1/2`.
    - *Why false*: In the unsigned standard basis `(e_1, e_2, e_3, e_4)`, both `S_1 \circ S_2` and `S_2 \circ S_1` have `(0, 1)` entry `+1/2 \neq -1/2` (`erratum_f4_unsigned_basis_matrix_entry_ne`).
    - *Adjusted formulation*: `matrixCF4` represents `S_1 \circ S_2` in the signed orthonormal basis `(e_1, -e_2, e_3, -e_4)` (`matrixCF4_eq_dihedralCoxeter` in `ExceptionalFG.lean`).

13. **Over-constrained `-1`-eigenspace condition in RHF reduction (eq. (17) and eq. (20), Section 3.1)**:
    - *Source claim*: Pairs `\mathbf{q}^- \in \mathcal{M}_-` (`S_b \mathbf{q}^- = -\mathbf{q}^-`) with the orthogonality condition `(\mathbf{q}^-, \alpha_j) = 0` for every white root `\alpha_j \in W_g` (eq. (20)).
    - *Why false*: Because `S_b` maps `V_-` into the span of the black roots `B_g`, requiring `(v, \alpha_j) = 0` for all `\alpha_j \in W_g` simultaneously forces `v = 0` on `E_6^{(1)}` (`erratum_e6_rhfMinus_inter_white_perp_eq_zero`).
    - *Adjusted formulation*: The RHF Hamiltonian reduction `complexTodaHamiltonianDensity_eq_rhfHamiltonianDensity` (`RealHamiltonianForm.lean`) assumes `qPlus \in P.rhfPlusSubspace` and white-root orthogonality `(qMinus, \alpha_j) = 0` (`\alpha_j \in W_g`), satisfied by non-zero vectors such as `e6_nonzero_rhf_witness` (`ExceptionalE6.lean`).

14. **Spurious imaginary factor `i` in `\omega^\mathbb{C}` (eq. (16), Section 3.1)**:
    - *Source claim*: `\omega^{\mathbb{C}} = (d{\bf p}^0 \wedge i\,d{\bf q}^0) - (d{\bf p}^1 \wedge d{\bf q}^1)`.
    - *Why false*: The stray factor `i` makes the printed form evaluate to `i` (with nonzero imaginary part) on real rank-1 basis pairs `((0, e_0), (0, 0))` and `((e_0, 0), (0, 0))`, rather than `1` matching `\omega^{\mathbb{R}}` in eq. (22) (`erratum_ome0_spurious_imaginary_factor`).
    - *Adjusted formulation*: `complexTodaSymplecticForm` (`RealHamiltonianForm.lean`) drops the spurious `i` and packages the split-signature real symplectic 2-form `(u_0, v_0) \mapsto \omega_g(u_0, v_0) - \omega_g(u_1, v_1)` as a `TauCeti.SymplecticForm`.

15. **Swapped `B_g` and `W_g` labels in eq. (68) (Section 5.2.1) and eq. (85) (Section 5.2.5)**:
    - *Source claim*: Eq. (68) assigns `B_g \equiv \{\alpha_1, \alpha_4, \alpha_6\}` to `l_0` and `W_g \equiv \{-\alpha_2, -\alpha_3, -\alpha_5\}` to `l_1`; eq. (85) assigns `B_g \equiv \{\alpha_1\}` to `l_0` and `W_g \equiv \{-\alpha_2\}` to `l_1`.
    - *Why false*: Figures 1 and 5 and Section 3 (eq. (27), eq. (44)) define `W_{E_6} = \{\alpha_0, \alpha_1, \alpha_4, \alpha_6\}`, `B_{E_6} = \{\alpha_2, \alpha_3, \alpha_5\}`, `W_{G_2} = \{\alpha_0, \alpha_1\}`, and `B_{G_2} = \{\alpha_2\}`, and the Coxeter-plane realizations place the black simple roots on `l_0` and the white simple roots (and their negatives) on `l_1` (`erratum_e6_g2_label_swap`).
    - *Adjusted formulation*: `e6_rayReal_iff` and `g2_rayReal_iff` (`ExceptionalSpectral.lean`) align `l_0` with the black simple roots and `l_1` with the white simple roots consistently with Figures 1 and 5 and Section 3.

16. **Duplicate `\alpha_2`/`\alpha_3` typo and prime-label swap in `E₇⁽¹⁾` (eq. (32) in Section 3.3, eq. (71) in Section 5.2.2)**:
    - *Source text*: Eq. (71) prints `\alpha_2 = e_1 + e_2` twice and prints `\alpha_3 = e_6 - e_5` in place of `\alpha_7 = e_6 - e_5`; eq. (32) swaps the white (`n'`) and black (`n''`) prime labels (`n'_1 = n'_6 = 2, n'_4 = 4` and `n''_2 = 2, n''_3 = n''_5 = 3, n''_7 = 1`) relative to the white sum `\{0, 2, 3, 5, 7\}` and black sum `\{1, 4, 6\}` in eq. (32).
    - *Adjusted formulation*: `e7SimpleRoot7D` (`ExceptionalE7.lean`) uses the distinct simple roots `\alpha_1, \dots, \alpha_7` matching eq. (29), and `e7Marks` assigns `(2, 2, 3, 4, 3, 2, 1)` consistently with eq. (32).

17. **Copy-pasted `\mathbb{E}_7` basis description for `C_{E_8}` (Section 5.2.3)**:
    - *Source text*: Section 5.2.3 describes `C_{E_8}` (eq. (76)) as acting on `\mathbb{E}_7` with basis `\{e_1, \dots, e_6, \varepsilon_7\}` (copy-pasted from Section 5.2.2).
    - *Adjusted formulation*: `matrixCE8` (`ExceptionalE8.lean`) acts on `\mathbb{E}_8` in the standard orthonormal basis `\{e_1, \dots, e_8\}` (`matrixCE8_eq_dihedralCoxeter`).

18. **Reverse reflection factor order for `C'_{G_2}` (eq. (86), Section 5.2.5)**:
    - *Source text*: Eq. (81) defines `C_{G_2} = S_{\alpha_1} \circ S_{\alpha_2}` in `\mathbb{E}_3`, whereas eq. (86) gives `C'_{G_2} = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}` in the 2D basis `\{\varepsilon_1, \varepsilon_2\}`.
    - *Adjusted formulation*: `matrixCG2_3D_eq_dihedralCoxeter` (`ExceptionalFG.lean`) realizes `S_{\alpha_1} \circ S_{\alpha_2}`, while `matrixCG2_2D_eq_dihedralCoxeter` realizes the inverse composition `S_{\alpha_2} \circ S_{\alpha_1}` in `\{\varepsilon_1, \varepsilon_2\}`.

## Source & Attribution

- **Title**: *Real Hamiltonian forms of affine Toda field theories: spectral aspects*
- **Author(s)**: Vladimir S. Gerdjikov, Georgi G. Grahovski, Alexander A. Stefanov
- **Copyright**: Copyright © 2022 Vladimir S. Gerdjikov, Georgi G. Grahovski, Alexander A. Stefanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03844 (`arXiv:2205.03844v1`); DOI: https://doi.org/10.1134/S0040577922080037; Theor. Math. Phys. 212 (2022), 1053 - 1072
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 formalization of Vladimir S. Gerdjikov, Georgi G. Grahovski, and Alexander A. Stefanov, *"Real Hamiltonian forms of affine Toda field theories: spectral aspects"* (`arXiv:2205.03844v1`, latest non-withdrawn version). All definitions, theorems, and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `TauCeti` Cartan/LDU carriers and the reusable complex Morera ray-gluing and Liouville uniqueness module `PaperLib.Analysis.Complex.LineGluing`.

## Module Map

- `Papers/arxiv-2205.03844.lean`: root barrel module re-exporting all 13 paper submodules.
- `Papers/arxiv-2205.03844/AffineToda.lean`: Section 1--2 preliminaries (`AdmissibleRootDatum`, Lagrangian density, Hamiltonian density, `TauCeti.SymplecticForm` packaging `-TauCeti.stdSymplecticForm`, Chevalley--Weyl Lax representation, `(x, t)`-differentiated zero-curvature equivalence via `HasEntryDerivAt`, and concrete `A₁⁽¹⁾` witness).
- `Papers/arxiv-2205.03844/RealHamiltonianForm.lean`: Section 3.1 and Section 6 (`complexTodaHamiltonianDensity`, `complexTodaSymplecticForm` and `rhfSymplecticForm` as `TauCeti.SymplecticForm`, `BipartiteRootPartition`, hyperplane reflections via `Submodule.reflection`, simple and extended dihedral Coxeter operators, `V_+ ⊕ V_-` phase-space splitting, RHF reduction identity, and dual RHF inequivalence).
- `Papers/arxiv-2205.03844/EuclideanMatrixHelpers.lean`: shared orthonormal basis `stdBasisVec`, pairwise-orthogonal reflection expansions, algebraic `ℤ[√k]` matrix helpers, and companion-matrix characteristic polynomial machinery.
- `Papers/arxiv-2205.03844/ExceptionalFG.lean`: Sections 3.5--3.6 and 5.2.4--5.2.5 (`F₄⁽¹⁾` and `G₂⁽¹⁾` root systems, fundamental weights, bipartite partitions, `TauCeti.DynkinType` Cartan links, and Coxeter matrices, powers, determinants, and characteristic polynomials).
- `Papers/arxiv-2205.03844/ExceptionalE6.lean`: Sections 3.2 and 5.2.1 (`E₆⁽¹⁾` root system, 6D projection, fundamental weights, bipartite partition, nonzero RHF witness, `TauCeti` Cartan/Coxeter links, and `C_{E₆}` matrix and characteristic polynomial).
- `Papers/arxiv-2205.03844/ExceptionalE7.lean`: Sections 3.3 and 5.2.2 (`E₇⁽¹⁾` root system, 7D projection, fundamental weights, bipartite partition, `TauCeti` Cartan/Coxeter links, and repaired `C_{E₇}` matrix and characteristic polynomial).
- `Papers/arxiv-2205.03844/ExceptionalE8.lean`: Sections 3.4 and 5.2.3 (`E₈⁽¹⁾` root system, fundamental weights, bipartite partition, `TauCeti` Cartan/Coxeter links, and `C_{E₈}` matrix, determinant, and characteristic polynomial).
- `Papers/arxiv-2205.03844/CoxeterSpectral.lean`: Sections 4.1--4.2 (`coxeterPrimitiveRoot`, character eigenvector `coxeterCharacterVector`, Lax `ℤ_h` covariance, continuous-spectrum rays `l_ν` and sectors `Ω_ν`, simple-root ray-real identification `bipartiteCoxeterPlane_rayReal_iff`, Coxeter-plane vectors, similarity transform, and dressing differential identity).
- `Papers/arxiv-2205.03844/GaussFactorization.lean`: Sections 4.2 and 5.1 unitriangular orderings bridged to `TauCeti.LinearAlgebra.Matrix.LDU`, diagonal minor extraction via `Matrix.det_toSquareBlockProp_blockLDU`, `GaussFactorData`, sewing matrices, and `ℤ_h`-propagation.
- `Papers/arxiv-2205.03844/RiemannHilbert.lean`: Sections 4.2--4.3 sector covering geometry, `IsRegularRHPSolution`, global RHP ratio gluing `rhpRatioGlobal` via `PaperLib.Analysis.Complex.LineGluing`, and potential reconstruction `reconstructedPotential`.
- `Papers/arxiv-2205.03844/ExceptionalSpectral.lean`: Section 5.2 cyclotomic exponent classifications for `G₂, F₄, E₆, E₇, E₈`, `E₆`/`E₇` projected weights, unconditional Perron--Frobenius bipartite Coxeter-plane realizations (`*_rayReal_iff`), and explicit Coxeter eigenvectors.
- `Papers/arxiv-2205.03844/MinimalScatteringData.lean`: Section 5.1 (`MinimalScatteringDataT₁`, `MinimalScatteringDataT₂`, analytic diagonal RHP factors, Theorem 1 Parts A, B, and C, weight-pairing formulas, and non-trivial `A₁⁽¹⁾` witness).
- `Papers/arxiv-2205.03844/Errata.lean`: compiling counterexamples on genuine carriers for formalization notes in `arXiv:2205.03844v1`.

## Scope and Assumptions

- All declarations in `Papers/arxiv-2205.03844` and `PaperLib.Analysis.Complex.LineGluing` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero unproved placeholders.
- Section 2 (`todaSpatialCompatibility`, `todaZeroCurvature_iff`, `todaZeroCurvature_eq_todaForce`) formalizes the local `(x, t)`-differentiated Lax zero-curvature equivalence via `HasDerivAt` and `HasEntryDerivAt` at a spacetime point `(x, t)` (`sl2_nonzero_zeroCurvature_witness`), rather than solving the global hyperbolic PDE Cauchy problem on Sobolev spaces.
- Theorem 1 (`MinimalScatteringData.lean`) formalizes each part under the paper's structural assumptions: Part A recovers `S_ν^±, D_ν^±, T_ν^±, G_ν, T_ν` from scattering data on rays `l_0, l_1` alone, deriving `D₁^± = D₂^±` via principal-minor extraction and diagonal RHP uniqueness under `HasAnalyticDiagonalFactor` (eq. (63)) and unitriangularity in `ord`; Part B proves uniqueness of any two regular RHP solutions sharing sewing matrices `G_ν`; Part C deduces potential uniqueness directly from Part B and the `λ → ∞` sector limit (eq. (62)).
- Formalization notes in the compiled text of `arXiv:2205.03844v1` (documented in `## Formalization Notes`) are amended in `RealHamiltonianForm.lean`, `CoxeterSpectral.lean`, `MinimalScatteringData.lean`, `ExceptionalFG.lean`, `ExceptionalE6.lean`, `ExceptionalE7.lean`, and `ExceptionalE8.lean`, with compiling counterexamples in `Errata.lean`.
