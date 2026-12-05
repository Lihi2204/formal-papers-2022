# Formalization of `arXiv:2204.00383`

## Formalization Notes

The items below record formalization notes and statement discrepancies identified in `paper2.tex` (`arXiv:2204.00383`, submitted 2022-03-31).

### 1. Theorem 1 (`\label{must-be-discontinuous}`, Section 5, lines 380–383)

- **Compiled claim**: Assuming Axioms 1–5 (`paper2.tex`, lines 356–368), any iterative function `f` over the positive semidefinite (PSD) cone must have discontinuities on the set of PSD matrices.
- **Note**: As stated, Axioms 1–5 do not rule out an algorithm that immediately maps every PSD matrix `M` to its sorted diagonal eigenvalue matrix `diag(λ_max, …, λ_min)` in a single step, collapsing each non-scalar orthogonal similarity orbit to a unique fixed point. For `2 × 2` matrices, `spectralSortMap2` (`Papers/arxiv_2204_00383/AxiomaticDiscontinuity.lean`) is globally continuous on `Matrix (Fin 2) (Fin 2) ℝ` and satisfies all five literal axioms: it preserves the PSD cone, stays in the orthogonal similarity orbit of `M`, converges in one step (`f^[k] M = f M` for `k ≥ 1`) to a PSD fixed point, has only diagonal fixed points, and has every fixed point attractive (its basin is the entire orbit). Additionally, in the single-fixed-point topological branch (`paper2.tex`, lines 389–394), merely having the whole orbit in the basin of attraction of a unique fixed point `X₀` does not force `OrthogonalOrbit M` to be contractible without either ruling out degree-zero collapses (for instance, assuming `orbitSelfMap` is homotopic to the identity) or assuming Lyapunov stability at `X₀` (`IsLyapunovStableOnOrbit`), since an orientation-preserving flow on a circle with one fixed point can attract every point while winding around the circle.
- **Counterexample**: `exists_continuous_axiomsOneToFive_counterexample` in `Papers/arxiv_2204_00383/AxiomaticDiscontinuity.lean` proves `Continuous spectralSortMap2 ∧ IterativeEigenvalueAxioms spectralSortMap2`.
- **Formalized adjusted formulations**:
  1. `not_continuousOn_of_axioms_with_diag_fixed`: in any dimension `2 ≤ n`, Axioms 1–5 together with the diagonal fixed-point condition `∀ D, D.PosSemidef → D.IsDiag → f D = D` (satisfied by both QR and Cholesky/LR) rule out continuity on the PSD cone by exhibiting two distinct diagonal fixed points on a non-scalar orbit (`not_continuousOn_of_two_attractive_fixedPoints`).
  2. `not_continuousOn_of_axioms_with_homotopic_id`: for any non-scalar PSD matrix `M`, Axioms 1–5 together with Lyapunov stability at fixed points (`IsLyapunovStableOnOrbit`) and `ContinuousMap.Homotopic (orbitSelfMap f hM hax hcont) (ContinuousMap.id (OrthogonalOrbit M))` yield a contradiction against `not_contractibleSpace_orthogonalOrbit`.

## Source & Attribution

- **Title**: *A visualisation for conveying the dynamics of iterative eigenvalue algorithms over PSD matrices*
- **Author(s)**: Ran Gutin
- **Copyright**: Copyright © 2022 Ran Gutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00383 (`arXiv:2204.00383`, submitted 2022-03-31); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

This directory formalizes the mathematical results in `paper2.tex` (`arXiv:2204.00383`, 2022-03-31) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All declarations live in `namespace Papers.arxiv_2204_00383`. Rather than proving the literal unamended statement of Theorem 1, which admits a globally continuous counterexample (`spectralSortMap2` in `AxiomaticDiscontinuity.lean`), the formalization provides both the compiling counterexample and two sharp repaired discontinuity theorems (`not_continuousOn_of_axioms_with_diag_fixed` and `not_continuousOn_of_axioms_with_homotopic_id`); see `## Formalization Notes`. Pedagogical remarks, historical background, embedded figure graphics (absent from the TeX-only source archive), and open questions on non-symmetric or Hessenberg matrices are informal discussion outside the formal theorem inventory.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2204_00383/Basic.lean) | Sec. 1 (L62–79), Sec. 2 fn. 2 (L112–117), Sec. 3 (L312–315) | `exists_shift_posDef`, `jordanWielandtMatrix`, `gramLeft_posSemidef`, `OrthogonallySimilar`, `orthogonallySimilar_iff_eigenvalues₀_eq`, `orthogonallySimilar_iff_charpoly_eq` |
| [QRAlgorithm.lean](Papers/arxiv_2204_00383/QRAlgorithm.lean) | Sec. 1 (L54–68), Sec. 2 Obs. 4, 8–9, Table 2 | `qrFactorPair`, `qrIterStep`, `qrIterStep_eq_conj`, `qrIterStep_orthogonallySimilar`, `qrIterStep_eq_self_iff_isDiag`, `qrIterStep_smul_of_pos`, `qrIterStep_vecMulVec_eq_diagonal` |
| [LRAlgorithm.lean](Papers/arxiv_2204_00383/LRAlgorithm.lean) | Sec. 1 (L69–79), Sec. 2 Obs. 4, 8–9 | `lrCholeskyFactor`, `lrCholeskyStep`, `lrCholeskyStep_eq_inv_mul_mul_of_posDef`, `lrCholeskyStep_orthogonallySimilar`, `lrCholeskyStep_eq_self_iff_isDiag`, `lrCholeskyStep_vecMulVec_eq_diagonal` |
| [EllipsoidModel.lean](Papers/arxiv_2204_00383/EllipsoidModel.lean) | Sec. 2 fn. 2 (L114–116), ellipsoid model (L120–129), Obs. 4, 9, 10, shifting (L273–288) | `cayleyTransform`, `cayleyTransform_skewSymm`, `psdEllipsoid`, `psdEllipsoid_injective_on_posSemidef`, `existsUnique_posSemidef_psdEllipsoid_eq`, `qrIterStep_psdEllipsoid_congruent`, `psdEllipsoid_reflection_invariant_iff_isDiag`, `eigenvalues₀_add_smul_one` |
| [TwoByTwoDynamics.lean](Papers/arxiv_2204_00383/TwoByTwoDynamics.lean) | Sec. 2 Obs. 1–8 (L158–193) | `qrFactorPair_fin_two_of_posDef`, `lrCholeskyFactor_fin_two_of_posDef`, `tendsto_qrIterStep_fin_two`, `tendsto_lrCholeskyStep_fin_two`, `qrIterStep_fin_two_zero_zero_lt`, `qrIterStep_fin_two_quadrant_preserved`, `qrIterStep_fin_two_unstable_repulsion`, `qrIterStep_fin_two_stable_attraction`, `tendsto_qrIterStep_fin_two_near_circle`, `exists_qr_lr_nonDiag_witnesses` |
| [HigherDimAndDeflation.lean](Papers/arxiv_2204_00383/HigherDimAndDeflation.lean) | Sec. 2 (L194–236, L284–287), Sec. 3 (L298–330) | `qrIterStep_fromBlocks_zero_of_posDef`, `lrCholeskyStep_fromBlocks_zero_of_posSemidef`, `exists_two_diag_orthogonallySimilar`, `exists_sorted_diag_orthogonallySimilar`, `eigenvector_instability_at_scalar_matrix`, `exists_eigenvector_instability_witness` |
| [OrbitTopology.lean](Papers/arxiv_2204_00383/OrbitTopology.lean) | Sec. 5 (L371–394, L398–401) | `orthogonalOrbit`, `OrthogonalOrbit`, `isCompact_orthogonalOrbit`, `pathConnectedSpace_specialOrthogonalGroup`, `connectedSpace_orthogonalOrbit`, `not_simplyConnectedSpace_orthogonalOrbit`, `not_contractibleSpace_orthogonalOrbit` |
| [AxiomaticDiscontinuity.lean](Papers/arxiv_2204_00383/AxiomaticDiscontinuity.lean) | Sec. 5 (L346–404) | `IsAttractiveFixedPointOnOrbit`, `IsLyapunovStableOnOrbit`, `IterativeEigenvalueAxioms`, `orbitBasinOfAttraction_isOpen`, `not_continuousOn_of_two_attractive_fixedPoints`, `not_continuousOn_of_axioms_with_diag_fixed`, `not_continuousOn_of_axioms_with_homotopic_id`, `exists_continuous_axiomsOneToFive_counterexample`, `exists_qr_lr_axioms_witnesses` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2204_00383'
```
