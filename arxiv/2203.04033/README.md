# Formalization of Bridges & Ratliff (`arXiv:2203.04033v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas J. Bridges and Daniel J. Ratliff, *"Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water"*, `arXiv:2203.04033v1` (`r_W67_b_goode.tex`).

## Source & Attribution

- **Title**: *Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water*
- **Author(s)**: Thomas J. Bridges, Daniel J. Ratliff
- **Copyright**: Copyright © 2022 Thomas J. Bridges, Daniel J. Ratliff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04033 (`arXiv:2203.04033v1`); arXiv physics.flu-dyn (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper revisits Whitham's 1967 modulation equations for weakly nonlinear Stokes waves coupled to mean flow in finite-depth shallow water, proving:

1. **Averaged Lagrangian & Stokes reduction (Section 2)**: Reduction of Luke's variational principle under traveling-wave Fourier expansions, phase averaging over `[0, 2π]`, harmonic orthogonality, and expansion to leading order in `a` and `b`.
2. **Limiting uncoupled systems (Section 3)**: Derivation of the classical 1D shallow-water equations for pure mean flow and for the weakly nonlinear wave envelope with modified gravity `g' = |G_ω|^{-1} ω₀'' ω₂`, including the bordered-Hessian proof that `dV/dk = ω₀''(k)`.
3. **Coupled shallow-water modulation equations (Sections 1 & 4)**: Recasting of the coupled modulation equations for `(b, u, H, V)` into forced coupled shallow-water equations connected to the canonical `PDE.ShallowWater` conservative flux and balance laws (`PaperLib.Analysis.PDE.ShallowWater`), together with the linearized system around uniform flow.
4. **Independence of `a` and `b` (Section 4.1)**: Invertibility of the `2 × 2` amplitude system for `0 < T₁^2 ≤ 1`, elimination of `(a, b)` into `eliminatedLagrangian` (consistent with `classicalAveragedLagrangian` and `stokesD0Stokes`), and characterization of Whitham's `b`-`a` relation as a non-trivial constraint hypersurface `whithamConstraintF = 0`.
5. **Two-phase CNLS comparison (Section 5 & Appendix A)**: Verification of the two-phase wavetrain dispersion system, amplitude independence under `β₁₁ β₂₂ - β₁₂^2 ≠ 0`, phase-averaged CNLS Lagrangian, and equivalence with two coupled shallow-water systems.
6. **Coalescing characteristics & Benjamin–Feir threshold (Section 6 & `BF-eigs.pdf`)**: Exact quartic characteristic determinant, zero-amplitude double root at `C = c_g`, global physical dispersion inequalities (`0 < c_g < c₀ < √(g h₀)` and `ω₀''(k) < 0`), unfolding `C = c_g + Υ √H`, certified sign change of `ω₂^eff` and `Υ²` across `k h₀ ∈ (1.362, 1.363)` with an IVT critical root, and classification of the three linearized spectral regimes in `BF-eigs.pdf`.
7. **Nonlinear continuation & remodulation (Sections 7–8 & `kh-a-diagram.pdf`)**: Double-characteristic discriminant expansion, leading-order coalescing branch `C(H, b)`, amplitude continuation curve `kh0RectifiedCurve` showing rightward unadjusted drift (`ω₄^eff = 0`) vs. leftward bending (`ω₄^eff > -χ^2 / ω₀''`) as in `kh-a-diagram.pdf`, and slow-scale derivation and witnesses for the two-way Boussinesq and modified two-way Boussinesq remodulation equations.

## Module Map

- `Papers/arxiv_2203_04033.lean` — Root umbrella module exporting all submodules below.
- `Papers/arxiv_2203_04033/AveragedLagrangian.lean` — Section 2.
- `Papers/arxiv_2203_04033/UncoupledShallowWater.lean` — Section 3.
- `Papers/arxiv_2203_04033/AmplitudeIndependence.lean` — Section 4.1.
- `Papers/arxiv_2203_04033/CoupledShallowWater.lean` — Section 1 and Section 4.
- `Papers/arxiv_2203_04033/CoupledNLS.lean` — Section 5 and Appendix A.
- `Papers/arxiv_2203_04033/Characteristics.lean` — Section 6 and Figure  (`BF-eigs.pdf`).
- `Papers/arxiv_2203_04033/NonlinearContinuation.lean` — Section 7, Figure  (`kh-a-diagram.pdf`), and Section 8.
- `Papers/arxiv_2203_04033/ModulationWitnesses.lean` — Concrete unconditional space-time witnesses for the uncoupled and coupled PDE reduction theorems.

## Formalization Notes

Several minor typographical, factor, and sign discrepancies in `r_W67_b_goode.tex` (`arXiv:2203.04033v1`) were identified during formalization; each is documented with a counterexample theorem and its repaired form while preserving all main conclusions:

1. **Stokes coefficient denominator (`r_W67_b_goode.tex:297`, `(\ref{D0-def})`)**: `D₀` is printed with denominator `9 T₁³` instead of the classical Whitham (1967) denominator `8 T₁³` (`stokesD0Stokes`) required for the determinant and amplitude-eliminated Lagrangian `eliminatedLagrangian` (`classicalAveragedLagrangian`) in Section 4.1 and the Benjamin–Feir threshold `k h₀ ≈ 1.363` in Section 6. Documented in `stokesD0_ne_stokesD0Stokes`, `stokesD0_tex_erratum`, `amplitudeMatrix_det_tex_erratum`, `classicalAveragedLagrangian_eq_averagedLagrangian_add`, `eliminatedLagrangian_sub_averagedLagrangian`, `eliminatedLagrangian_stokes_consistency_witness`, and `BF_threshold_printed_D0_tex_erratum`.
2. **Missing factor `k` in `Γ` (`r_W67_b_goode.tex:408`)**: The quartic specialization is printed as `Γ = g k D₀ / (4 T₁)` rather than `Γ = g k² D₀ / (4 T₁)` (`stokesWaveGamma`). Documented in `stokesWaveGamma_tex_erratum`.
3. **Sign in `L_u` (`r_W67_b_goode.tex:629`, `(\ref{L-meanflow-derivs})`)**: Printed as `u (h₀ + b) - (ω + u k) E / (g T₁)` instead of `u (h₀ + b) + (ω - u k) E / (g T₁)`. Documented in `averagedLagrangian_deriv_u_tex_erratum` and repaired in `averagedLagrangian_deriv_u`.
4. **Doppler sign in `ω` (`r_W67_b_goode.tex:666`, `(\ref{omega-nonl})`)**: Printed as `ω₀ - u k + ...` instead of the positive branch `ω₀ + u k + ...` (`coupledDispersionFreq`). Documented in `coupledDispersionFreq_tex_erratum`.
5. **Constant background flow in `V` (`r_W67_b_goode.tex:720`, `(\ref{wmes-swes-Veqn})`)**: Differentiating `V = u + ω₀'(k)` matches the stated right-hand side for constant background `u₀` (consistent with `line 786`); the exact chain-rule discrepancy for space-time varying `u(t, x)` is recorded in `wave_coupled_varying_u_discrepancy`.
6. **CNLS amplitude system and ratio constraint (`r_W67_b_goode.tex:922, 933–934`, `(\ref{cnls-constraint})`)**: The matrix RHS prints `ω_j` instead of `2 ω_j` (`cnls_amplitude_matrix_tex_erratum`), and the ratio constraint prints `σ` instead of `σ²` alongside `ω_j` instead of `2 ω_j` (`cnls_constraint_tex_erratum`); repaired in `cnlsAmplitudeRHS`, `cnls_amplitude_matrix_iff`, and `cnls_amplitude_ratio_constraint`.
7. **Characteristic quartic polynomial (`r_W67_b_goode.tex:998–1002`, `(\ref{C-quartic})`)**: The `b`-coefficient prints `(c² - g h)` instead of `(C² - g h₀)`, and matching the `g (C - c_g)² b` term requires the full depth `(0, 1)` entry `h₀ + b` (`charMatrixFullDepth`) rather than `h₀` (`charMatrix`). Documented in `charPoly_C_typo_tex_erratum`.
8. **Nonlinear continuation coefficients (`r_W67_b_goode.tex:1136, 1141, 1146, 1150`)**:
   - Line 1136 writes `(1 / 2) χ g a²` omitting `1 / ω₀` from `H = E / ω₀ = (1 / 2) g a² / ω₀` (`C_curve_energy_scale_tex_erratum`).
   - Line 1141 omits the `g h₀ a²` factor present at line 1158 (`kh0_curve_missing_amp_tex_erratum`).
   - Line 1146 prints `χ` missing a factor `2` on the `ω₀''` term (`chi_tex_erratum`, repaired in `chiRepaired`).
   - Line 1150 prints `ξ` with an extra `h₀` in `2 h₀ ω₀''` and an opposite `+` sign on the second bracketed term relative to the exact `H b` discriminant coefficient of `charMatrixFullDepth` (`xi_tex_erratum`, repaired in `xiRepaired` and `coalescing_discriminant_to_kh0_curve`).
