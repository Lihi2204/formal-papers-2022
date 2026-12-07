# Visualizing Attractors of the Three-Dimensional Generalized Hénon Map (`arXiv:2206.07855v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amanda E. Hampton and James D. Meiss, *Visualizing Attractors of the Three-Dimensional Generalized Hénon Map* (`arXiv:2206.07855v1`, *Chaos* 32(11): 113127, 2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map*
- **Author(s)**: Amanda E Hampton, James D Meiss
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.07855 (`arXiv:2206.07855v1`); DOI: https://doi.org/10.1063/5.0103436; Chaos 32(11): 113127 (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, algebraic identity, bifurcation classification, fixed-point stability theorem, bounded-orbit theorem, `(α, σ)` parameter conversion, Lyapunov diagnostic theorem, orthogonal `(u, v)` plane property, and `δ = 0` reduction from `3DBif.tex` (`arXiv:2206.07855v1`) is formalized in `namespace Papers.arxiv_2206_07855` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with concrete attracting-point and basin witnesses in the `(SC)` (`δ = 0.05`) and `(MC)` (`δ = 0.7`) regimes. Grid-search figures, phase portraits, and color-coded Arnold-tongue plots in Sections 4–6 of the preprint serve as numerical visualizations of these formalized objects and regimes.

An intermediate inequality and monotonicity claim inside the proof of `\Lem{BddOrbits}` (`3DBif.tex:661-678`) differs from `\Eq{BackwardMap}` and is refuted by explicit Lean counterexamples while `\Lem{BddOrbits}` itself is proved sharply; see [Formalization Notes](#formalization-notes).

## Module Map & Source Correspondence

| Module | Source Correspondence (`3DBif.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers/arxiv_2206_07855.lean`](Papers/arxiv_2206_07855/) | Root export module | Public re-export of all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2206_07855/Defs.lean) | §1 (`L273–318`), §3 (`L497–538`), §4 (`L628–633`) | `q3dMap`, `q3dInv`, `q3dEquiv`, `q3dJacobian`, `hasFDerivAt_q3dMap`, `exists_affine_conjugate_normalized`, `henon3dMap`, `IsSCParams`, `IsMCParams`, `alphaSN`, `xSN`, `xPlus`, `xMinus`, `fixedPtVec`, `kappa` |
| [`GeneralBifTheory.lean`](Papers/arxiv_2206_07855/GeneralBifTheory.lean) | §2 (`L333–488`), `\Tbl{Bifurcations}`, `\Fig{TSPlanes}` | `charpoly_eq_cubicBif`, `secondTrace_eq_half_trace_sq_sub`, `secondTrace_eq_det_mul_trace_inv`, `inv_cayley_hamilton`, `exists_vieta_multipliers`, `q3d_iterate_jacobian`, `q3d_periodic_charpoly_shift`, `sn_spectrum_iff`, `pd_spectrum_iff`, `ns_factor_and_angles`, `ns_converse_angles`, `ns_of_unit_nonreal_multiplier`, `codim2_r1_r2_r3_r4_snf`, `doubleMultiplier_loci`, `matrix_doubleMultiplier_of_factor`, `triangle_attracting_and_four_saddle_regions`, `exists_sc_mc_region_witnesses` |
| [`FixedPoints.lean`](Papers/arxiv_2206_07855/FixedPoints.lean) | §3 (`L494–620`), `\Eq{FixedPoints}`, `\Eq{alphaBif}`, `\Eq{x_pd}`, `\Eq{x_NS}` | `isFixedPt_q3dMap_normalized_iff`, `exists_isFixedPt_iff_le_alphaSN`, `fixedPt_ts_line`, `tSN`, `fixedPt_sn_offset`, `not_isDiscreteAttractingPt_xPlus`, `isDiscreteAttractingPt_fixedPt_eq_xMinus`, `isDiscreteAttractingPt_xMinus_iff`, `born_above_PD_iff`, `xPD`, `alphaPD`, `xNS`, `alphaNS`, `fixedPt_ns_multipliers`, `sc_witness_isDiscreteAttractingPt` |
| [`BoundedOrbits.lean`](Papers/arxiv_2206_07855/BoundedOrbits.lean) | §4 (`L622–680`), `\Lem{BddOrbits}`, `\Eq{ForwardMap}`, `\Eq{BackwardMap}`, `\Eq{kappa}` | `henon3d_biOrbit_coords`, `abs_xPlus_lt_kappa`, `abs_xMinus_lt_kappa`, `forward_escape_of_gt_kappa`, `case2_step_and_monotone_counterexample`, `case3_monotone_counterexample`, `backward_step_case3`, `backward_escape_of_gt_kappa`, `backward_escape_case3`, `lem_bddOrbits`, `lem_bddOrbits_norm`, `fixedPtVec_xMinus_mem_cube` |
| [`ParameterConversion.lean`](Papers/arxiv_2206_07855/ParameterConversion.lean) | App. A (`L1016–1061`), §1 (`L297, L320`) | `codim1_sn_curve`, `codim1_pd_curve`, `codim1_ns_curve`, `snf_fixedPt_and_spectrum`, `snf_henon3d`, `xSN_sub_xROmega`, `xROmega_branch`, `rOmega_fixedPt_and_spectrum`, `r3_henon3d`, `r4_henon3d`, `rGolden_henon3d`, `rSilver_henon3d`, `doubleRoot_fixedPt_and_charpoly`, `xSN_sub_xDoubleRoot`, `doubleRoot_branch_classification`, `gonchenkoHenon3dMap_eq_henon3dMap`, `gonchenko_r2_wild_hyperbolic_birth`, `zhao_henon3d_specialization`, `richter_henon3d_specialization` |
| [`AttractorsAndDiagnostics.lean`](Papers/arxiv_2206_07855/AttractorsAndDiagnostics.lean) | §5 (`L699–951`), `\Eq{FirstReturn}`, `\Eq{MLE}`, `\Eq{MLENumeric}`, `\Eq{GoldenSegment}`, `\Eq{SilverSegment}`, `\Eq{UVPlane}`, `\Eq{RotationNumber}` | `IsApproxReturn`, `isApproxReturn_of_periodic`, `tangentVec`, `v0Unit`, `mle`, `mleNumeric`, `mle_neg_of_tendsto_attractingPt`, `mle_eq_zero_of_isometric_tangent`, `limsup_mleNumeric_eq_mle`, `sc_witness_basin_mle_neg`, `uPlaneVec`, `vPlaneVec`, `uv_plane_orthogonal`, `orthogonal_uv_iff_fixedPtVec`, `rotationNumberApprox_const`, `goldenSegment_ns_basepoint`, `silverSegment_ns_basepoint`, `q3dMap_zero_det_semidirect`, `henon3d_classic_conjugate` |

## Shared Foundations Added to `PaperLib`

- [`PaperLib/Dynamics/DiscreteStability/CubicBifurcation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DiscreteStability/CubicBifurcation.lean): `3 × 3` matrix principal-minor trace identities, Cayley–Hamilton and inverse Cayley–Hamilton identities, Vieta root factorizations, orbit Jacobian product iteration and cyclic shift invariance, and the canonical cubic characteristic polynomial `Polynomial.cubicBifPoly` with `SN`, `PD`, `NS`, `R1`, `R2`, `R3`, `R4`, `SNf`, and double-root parameterizations.
- [`PaperLib/Dynamics/DiscreteStability/CubicSchurStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DiscreteStability/CubicSchurStability.lean): exact Schur stability triangle characterization for `Polynomial.cubicBifPoly`, `3 × 3` real matrices (`Matrix.isSchurStable_fin_three_iff_triangle`), and 3D discrete maps (`Dynamics.isDiscreteAttracting_fin_three_iff_triangle`), together with the five-region open root-count and saddle classification for `0 ≤ det < 1`.

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of:

- **Title**: *Visualizing Attractors of the Three-Dimensional Generalized Hénon Map*
- **Authors**: Amanda E. Hampton and James D. Meiss
- **Source**: `3DBif.tex` (`arXiv:2206.07855v1`)

All formalizations, counterexamples, and repaired proofs below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Intermediate backward-step inequality and monotonicity in Case (2) and Case (3) of `\Lem{BddOrbits}`

- **Source location**: Section 4 (`3DBif.tex:661-678`), proof of `\Lem{BddOrbits}`.
- **Compiled text**:
  - In Case (2) (`|x_{t-2}| \ge \max(|x_t|, |x_{t-1}|)` with `|x_{t-2}| > \kappa`), lines `663` and `668–669` write
    $$x_{t-3} \le \delta^{-1}\bigl(-x_{t-2}^2 + (1 + |\sigma|)|x_{t-2}| + |\alpha|\bigr) < -|x_{t-2}| < -\kappa,$$
    and line `671` concludes recursively that `x_{t-k}` is a monotone decreasing sequence.
  - In Case (3) (`|x_{t-1}| \ge \max(|x_t|, |x_{t-2}|)` with `|x_{t-1}| > \kappa`), line `677` derives `x_{t-3} < -|x_{t-1}| \le -|x_{t-2}|` and writes that this recursively yields the same monotone decreasing scenario as Case (2).
- **Discrepancy**: In the backward difference equation `\Eq{BackwardMap}` (`3DBif.tex:641`),
  $$x_{t-3} = \delta^{-1}\bigl(x_t - \alpha + \sigma x_{t-2} - x_{t-1}^2\bigr),$$
  the quadratic term is `-x_{t-1}^2` rather than `-x_{t-2}^2`. Consequently:
  1. Under the Case (2) assumptions alone (even assuming `0 < \delta < 1` and `\alpha \le \alpha_{SN}`), `|x_{t-1}|` can be strictly smaller than `|x_{t-2}|`, so `-x_{t-1}^2` need not dominate `(1 + |\sigma|)|x_{t-2}| + |\alpha|`. Neither `x_{t-3} < -|x_{t-2}|`, nor `x_{t-3} < -\kappa`, nor backward monotonicity `k \mapsto x_{t-3-k}` holds in general.
  2. Under the Case (3) assumptions, the first step `x_{t-3} < -|x_{t-1}| \le -|x_{t-2}|` does hold (because `-x_{t-1}^2` is indeed the dominant term), and puts `(x_{t-1}, x_{t-2}, x_{t-3})` into Case (2) shifted by one step (`|x_{t-3}| > |x_{t-1}| \ge |x_{t-2}|`), where `-x_{t-2}^2` rather than `-x_{t-3}^2` appears in `x_{t-4}`. Thus the backward sequence `k \mapsto x_{t-3-k}` need not remain monotone decreasing after `x_{t-3}`.
- **Verified Lean 4 counterexamples (`Papers/arxiv_2206_07855/BoundedOrbits.lean`)**:
  - `Papers.arxiv_2206_07855.case2_step_and_monotone_counterexample`: exhibits `(δ, α, σ) = (1/2, 0, 0)` (with `0 < δ < 1`, `α ≤ alphaSN δ σ`, and `κ = 3/2`) and a genuine bi-infinite orbit `ξ` of `henon3dMap` passing through `(x_0, x_{-1}, x_{-2}) = (0, 0, 3)` (`|x_{-2}| = 3 > 3/2`), for which `x_{-3} = 0 > -3/2 > -3`, `x_{-4} = -18`, and `x_{-5} = 6` (`x_{-4} < x_{-5}`), violating both the claimed one-step bound and monotonicity.
  - `Papers.arxiv_2206_07855.case3_monotone_counterexample`: exhibits `(δ, α, σ) = (1/2, 0, 0)` and a genuine bi-infinite orbit `ξ` passing through `(x_0, x_{-1}, x_{-2}) = (0, 3, 0)` (`|x_{-1}| = 3 > 3/2`), for which `x_{-3} = -18 < 6 = x_{-4}`, showing `k ↦ x_{t-3-k}` is not antitone.
- **Sharp formal repair and validity of `\Lem{BddOrbits}`**:
  - The lemma `\Lem{BddOrbits}` itself remains true as stated (`Papers.arxiv_2206_07855.lem_bddOrbits` and `lem_bddOrbits_norm`), as does the first backward step in Case (3) (`Papers.arxiv_2206_07855.backward_step_case3`) and unboundedness below of `k ↦ x_{t-k}` in both Case (2) (`Papers.arxiv_2206_07855.backward_escape_of_gt_kappa`) and Case (3) (`Papers.arxiv_2206_07855.backward_escape_case3`).
  - Rather than step-by-step monotonicity, the formal proof establishes backward escape directly: first, any backward sequence bounded in absolute value (`|x_{t-k}| \le B`) must have supremum `S \le \kappa` by solving `\Eq{ForwardMap}` for `x_{t-1-k}^2` (contradicting `\max(|x_{t-1}|, |x_{t-2}|) > \kappa`); second, combining unboundedness in modulus with an explicit a priori upper bound on `x_{t-k}` from `\Eq{BackwardMap}` shows that any orbit starting above `\kappa` in Case (2) or Case (3) is unbounded below (`\forall B, \exists k, x_{t-k} < B`), hence unbounded.
