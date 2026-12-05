# Monolithic Parabolic Regularization of the MHD Equations and Entropy Principles (`arXiv:2206.09568`)

Lean 4 formalization of the analytical theory in:

- **Authors**: Tuan Anh Dao and Murtazo Nazarov
- **Title**: *Monolithic parabolic regularization of the MHD equations and entropy principles*
- **Journal / Identifier**: *Computer Methods in Applied Mechanics and Engineering* 398 (2022), 115269 (`arXiv:2206.09568v1`; staged source in `manuscript.tex`, with `arxiv_metadata.json` recording `submitted_date: 2022-06-20`, `updated_date: 2022-08-09`, and latest arXiv version `v1`).

## Source & Attribution

- **Title**: *Monolithic parabolic regularization of the MHD equations and entropy principles*
- **Author(s)**: Tuan Anh Dao, Murtazo Nazarov
- **Copyright**: Copyright © 2022 Tuan Anh Dao, Murtazo Nazarov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09568 (`arXiv:2206.09568v1`); DOI: https://doi.org/10.1016/j.cma.2022.115269; Computer Methods in Applied Mechanics and Engineering 398 (2022): 115269
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2206_09568/` live inside `namespace Papers.arxiv_2206_09568` and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized scope**: All analytical definitions, PDE reformulations, lemmas, theorems, remarks, and appendix proofs of **Sections 2, 3, 3.1–3.3, 4.3, 4.5, 4.5.1, and Appendices A–B**, together with concrete multidimensional intended-domain witnesses (`Papers.arxiv_2206_09568.gaussianPulseMhd_joint_witness`, `Papers.arxiv_2206_09568.gaussianPulseMhd_3d_concrete_witness`). General equation-of-state thermodynamic convexity, specific heat `c_p`, and `2 × 2` metric/error matrix infrastructure live in `PaperLib/Analysis/ThermodynamicEntropy.lean` (`Thermodynamics` namespace).
- **Statement repairs documented in [Formalization Notes](#formalization-notes)**:
  - *Theorem 1 (Positivity of density, Section 3.1)*: The compiled theorem omits initial nonnegativity `ρ(·, 0) ≥ 0`. We ship a compiling classical solution counterexample (`Papers.arxiv_2206_09568.positivityCounterexampleDensity`) satisfying all stated assumptions (i)–(iii) whose essential infimum at `t = 1/4` is strictly negative, and prove the repaired positivity theorem under `0 ≤ ρ 0 x` and classical `C⁰([0, ∞) × ℝ^d) ∩ C^{1,2}_{t,x}((0, ∞) × ℝ^d)` regularity (`Papers.arxiv_2206_09568.positivity_density_of_nonneg_initial`, `Papers.arxiv_2206_09568.positivity_density_global`).
  - *Lemma 4 (Negative definiteness of the Guermond–Popov error matrix, Section 3.3)*: The displayed `2 × 2` matrix is rank-1 singular at every admissible convex thermodynamic state (`Papers.arxiv_2206_09568.not_posDef_neg_gpErrorMatrix_paper`, exemplified on a monatomic ideal gas in `Papers.arxiv_2206_09568.monatomicIdealGas_gpErrorMatrix_counterexample`). We prove the sharp repaired result that its negation is positive semidefinite (`Papers.arxiv_2206_09568.posSemidef_neg_gpErrorMatrix_repaired`), which suffices for `J₂ ≤ 0` and Theorem 4.
- **Omitted computational experiments**: The finite-element (CG) mesh/function-space setup, SSP-RK CFL time-stepping formulas, and empirical FEniCS benchmark simulations/tables/figures (Sections 4.1–4.2, 4.4, 4.5.2–4.5.3, and 4.6 including 4.6.1–4.6.5: Brio–Wu, smooth vortex accuracy, Orszag–Tang, MHD rotor, and MHD blast) are numerical experiments and are not formalized.

## Source-to-Module Map

All paper-local symbols below are in `namespace Papers.arxiv_2206_09568` (except `IsConvexThermoState` in `Thermodynamics`).

| Source Section / Result | Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (The ideal MHD equations, EOS, fluxes) | [`Defs.lean`](Papers/arxiv_2206_09568/Defs.lean) & [`ThermodynamicEntropy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ThermodynamicEntropy.lean) | `Vec`, `MhdState`, `mhdAdmissibleSet`, `maxwellStress`, `IsIdealMhdOn`, `IsMonolithicMhdOn`, `IsResistiveMhdOn`, `Thermodynamics.IsConvexThermoState` |
| Section 3 (FD consistency, Lax–Friedrichs / upwind) & Section 3.2 (nonconservative PDEs, energy balance) | [`Nonconservative.lean`](Papers/arxiv_2206_09568/Nonconservative.lean) | `laxFriedrichsStep_eq_rewritten`, `upwindStep_eq`, `laxFriedrichsVisc_cfl_tendsto`, `monolithicMassFDStep_spatial_tendsto`, `noncon_{rho,m,E,B}_of_isMonolithicMhdOn`, `poynting_maxwell_cancellation`, `internal_energy_balance_expanded_of_isMonolithicMhdOn` |
| Section 3.1 (Theorem 1: Positivity of density — counterexample, repair, witness) | [`Positivity.lean`](Papers/arxiv_2206_09568/Positivity.lean) | `positivityCounterexampleDensity`, `positivityCounterexample_hyp_{i,ii,iii}`, `positivityCounterexample_neg_essInf`, `nonneg_density_of_nonneg_initial`, `positivity_density_of_nonneg_initial`, `essInfOnReal_pos_of_nonneg_initial`, `positivity_density_global`, `positivityWitness_essInf_pos` |
| Section 3.2 (Lemmas 1–3, Theorem 2: Minimum entropy principle, Remark on positivity of internal energy) | [`MinimumEntropy.lean`](Papers/arxiv_2206_09568/MinimumEntropy.lean) | `mhdHeatFluxL_eq`, `entropy_equation_of_isMonolithicMhdOn`, `entropy_equation_with_j1`, `mhdJ1_eq_j1CoeffMat`, `mhdJ1_nonpos`, `mhdJ1_neg`, `entropy_dissipation_nonneg`, `minimum_entropy_principle_of_uniform_tendsto`, `minimum_entropy_principle_compact_const`, `inverse_entropy_strictMono`, `specificInternalEnergy_pos_of_minimum_entropy`, `idealGas_specificInternalEnergy_and_pressure_pos_of_minimum_entropy`, `idealGas_specificInternalEnergy_pos_of_entropy_ge`, `idealGas_pressure_pos_of_entropy_ge` |
| Appendices A–B, Theorem 3 (Strictly convex generalized entropies), Lemma 4 (Guermond–Popov error matrix) | [`ConvexEntropy.lean`](Papers/arxiv_2206_09568/ConvexEntropy.lean) | `convexThermoInequalities_iff_hessian_pos`, `hartenTangentCLE`, `mhdGeneralizedEntropy_hessian_congr`, `strictPosDef_hessian_mhdGeneralizedEntropy_iff`, `mhdHessianMatrix_mhdGeneralizedEntropy_posDef_iff`, `strictConvexOn_mhdGeneralizedEntropy`, `idealGas_strictConvexOn_{id,negExp}`, `not_posDef_neg_gpErrorMatrix_paper`, `monatomicIdealGas_gpErrorMatrix_counterexample`, `posSemidef_neg_gpErrorMatrix_repaired` |
| Section 3.3 (`J₂ ≤ 0`, Theorem 4: generalized entropy inequalities), combined Theorems 1 and 2, joint witnesses | [`GeneralizedEntropy.lean`](Papers/arxiv_2206_09568/GeneralizedEntropy.lean) | `mhdJ2_eq_sum_gpErrorMatrix`, `mhdJ2_nonpos`, `generalized_entropy_balance_of_isMonolithicMhdOn`, `generalized_entropy_inequality_of_isMonolithicMhdOn`, `mhdGeneralizedEntropy_dissipation_le_zero`, `posSemidef_hessian_mhdGeneralizedEntropy_iff`, `minimum_entropy_principle_of_nonneg_initial`, `gaussianPulseMhd_joint_witness`, `gaussianPulseMhd_3d_concrete_witness` |
| Section 4.3 (Divergence cleaning) & Sections 4.5–4.5.1 (Comparison with the resistive MHD flux, contact waves) | [`ContactAndNumerical.lean`](Papers/arxiv_2206_09568/ContactAndNumerical.lean) | `divergenceCleaning_div_zero`, `contactWaveState`, `contactWave_isMonolithicMhdOn`, `contactWave_isResistiveMhdOn_iff`, `contactWave_resistive_forces_kappa_zero`, `gaussianPulseDensity_solves_contact`, `gaussianPulseMhd_isMonolithicMhdOn` |

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2206_09568
```

## Formalization Notes

Source: Tuan Anh Dao and Murtazo Nazarov, *Monolithic parabolic regularization of the MHD equations and entropy principles* (`arXiv:2206.09568v1`, CMAME 398 (2022) 115269; `manuscript.tex`, with `arxiv_metadata.json` recording `submitted_date: 2022-06-20`, `updated_date: 2022-08-09`, and latest arXiv version `v1`).

All line numbers and theorem/equation numbers below refer strictly to the compiled text of `manuscript.tex`.

### Statement Discrepancies

### 1. Theorem 1 (Positivity of density, Section 3.1, lines 237–248)

- **Compiled statement**: Theorem 1 asserts that under assumptions (i)–(iii) (`u, ∇·u ∈ L¹(D)`, `∫₀^∞ (∂_t ρ + ∇·m) dt, ∫₀^∞ ε ∇ρ dt ∈ L¹(ℝ^d)`, and an exterior lower bound `ρ(x, t) ≥ ρ_min > 0` for `t ∈ (0, t̂)` outside a ball together with `∫₀^{t̂} (∇·u(x, t̂))⁺ dt ∈ L^∞(ℝ^d)`), any density solution of the regularized mass equation `∂_t ρ + ∇·m = ε Δρ` (`ε > 0`, Eq. (13)) satisfies `essinf_{x ∈ ℝ^d} ρ(x, t) > 0` for all `t > 0`.
- **Discrepancies**:
  1. Initial nonnegativity `ρ(x, 0) ≥ 0` is omitted from the theorem hypotheses. Without `ρ(·, 0) ≥ 0`, the 1D classical solution (`d = 1`, `u = 0`, `ε = 1`)
     `ρ(t, x) = 1 + 50 (1 + 4 t)^(-3/2) (4 x₀² / (1 + 4 t) - 2) exp(-x₀² / (1 + 4 t))`
     satisfies the monolithic mass equation `∂_t ρ + ∇·(ρ u) = ε Δρ` pointwise on `(0, ∞) × ℝ` as well as all stated hypotheses (i)–(iii), yet attains `essinf_{x ∈ ℝ} ρ(x, 1/4) < 0`.
  2. In assumption (iii) (`manuscript.tex`, line 242), the integrand is written `(∇·u(x, t̂))⁺` with the endpoint `t̂` in place of the integration variable `t`.
- **Lean counterexample** (`Papers/arxiv_2206_09568/Positivity.lean`):
  - `Papers.arxiv_2206_09568.positivityCounterexampleDensity`
  - `Papers.arxiv_2206_09568.positivityCounterexample_isMassConserving`
  - `Papers.arxiv_2206_09568.positivityCounterexample_hyp_i`
  - `Papers.arxiv_2206_09568.positivityCounterexample_hyp_ii`
  - `Papers.arxiv_2206_09568.positivityCounterexample_hyp_iii`
  - `Papers.arxiv_2206_09568.positivityCounterexample_neg_essInf`
- **Repaired formalization** (`Papers/arxiv_2206_09568/Positivity.lean`):
  - `Papers.arxiv_2206_09568.nonneg_density_of_nonneg_initial`, `Papers.arxiv_2206_09568.positivity_density_of_nonneg_initial`, `Papers.arxiv_2206_09568.essInfOnReal_pos_of_nonneg_initial`, and `Papers.arxiv_2206_09568.positivity_density_global` establish uniform positivity on `(0, t̂]` and `essinf > 0` for all `t > 0` under explicit initial nonnegativity `0 ≤ ρ 0 x` and classical `C⁰([0, ∞) × ℝ^d) ∩ C^{1,2}_{t,x}((0, ∞) × ℝ^d)` regularity.

### 2. Lemma 4 (Guermond–Popov error matrix, Section 3.3, lines 435–445)

- **Compiled statement**: Lemma 4 states that the `2 × 2` matrix
  ```
  [ c_p⁻¹ ρ s_ρ² + ρ⁻¹ ∂_ρ(ρ² s_ρ),   c_p⁻¹ ρ s_ρ s_e + ρ s_{ρe} ]
  [ c_p⁻¹ ρ s_ρ s_e + ρ s_{ρe},         c_p⁻¹ ρ s_e² + ρ s_{ee}     ]
  ```
  is negative definite under the standing convexity assumption on `-s(ρ⁻¹, e)` and the thermodynamic identity.
- **Discrepancy**: Using the metric representation `c_p = ρ gᵀ K_M⁻¹ g > 0` (`Thermodynamics.specificHeatCp_eq_rho_mul_inv_dot`), this matrix equals `E_GP = -(K_M - c_p⁻¹ ρ g gᵀ)` where `g = (s_ρ, s_e)ᵀ`. At **every** admissible convex thermodynamic state (`Thermodynamics.IsConvexThermoState s ρ e`), `E_GP` has rank `1` and annihilates the nonzero vector `w = K_M⁻¹ g`:
  `(-E_GP) *ᵥ w = K_M *ᵥ (K_M⁻¹ g) - (c_p⁻¹ ρ (gᵀ K_M⁻¹ g)) g = g - g = 0`.
  Hence `E_GP` is never negative definite (its negation is never positive definite).
- **Lean counterexample** (`PaperLib/Analysis/ThermodynamicEntropy.lean` and `Papers/arxiv_2206_09568/ConvexEntropy.lean`):
  - `Papers.arxiv_2206_09568.gpErrorMatrix_paper_eq` verifies entry-for-entry agreement with the matrix displayed in `manuscript.tex`.
  - `Papers.arxiv_2206_09568.not_posDef_neg_gpErrorMatrix_paper` shows `¬(-Thermodynamics.gpErrorMatrix s ρ e).PosDef` and constructs the explicit nonzero null vector at every convex thermodynamic state.
  - `Papers.arxiv_2206_09568.monatomicIdealGas_gpErrorMatrix_counterexample` exhibits the explicit monatomic ideal-gas instance (`c_v = 1`, `γ = 5/3`, `ρ = 1`, `e = 1`), where `-gpErrorMatrix = (2 / 5) • !![1, 1; 1, 1]` and `(-gpErrorMatrix) *ᵥ ![1, -1] = 0`.
- **Repaired formalization** (`Papers/arxiv_2206_09568/ConvexEntropy.lean` and `Papers/arxiv_2206_09568/GeneralizedEntropy.lean`):
  - `Papers.arxiv_2206_09568.posSemidef_neg_gpErrorMatrix_repaired` and `Papers.arxiv_2206_09568.gpErrorMatrix_quad_nonpos_repaired` prove the sharp property that `-gpErrorMatrix s ρ e` is positive semidefinite (i.e., the matrix is negative semidefinite), which suffices to establish `J₂ ≤ 0` (`Papers.arxiv_2206_09568.mhdJ2_nonpos`) and the generalized entropy inequality (`Papers.arxiv_2206_09568.generalized_entropy_inequality_of_isMonolithicMhdOn`).

### Proof and Typographical Notes

- **Section 3 (line 226)**: Following Eq. (19), the text states that under the CFL scaling `δt = O(δx)`, the Lax–Friedrichs viscosity `ε_LF = δx² / (2 δt)` vanishes as `δx → ∞`; it vanishes as `δx → 0⁺` (`Papers.arxiv_2206_09568.laxFriedrichsVisc_cfl_tendsto` in `Papers/arxiv_2206_09568/Nonconservative.lean`).
- **Section 3.2 (proof of Lemma 2, line 333)**: The displayed intermediate identity writes `-∇·l` (where `l := ε ∇(ρ e)` already includes `ε`) on the right-hand side after factoring out `ε` from the left-hand side; the exact unfactored/factored identity uses `-Δ(ρ e)` (`Papers.arxiv_2206_09568.laplacian_internal_energy_decomp` in `Papers/arxiv_2206_09568/Nonconservative.lean`).
- **Section 3.2 (lines 410 and 412)**: Eq. (32) writes `-a ∇ρ · ∇s` with an undefined symbol `a` in place of `ε` (expanding `-∇·(ε ρ ∇s) - ε ∇ρ · ∇s = -ε ρ Δs - 2 ε ∇ρ · ∇s`, verified in `Papers.arxiv_2206_09568.entropy_equation_with_j1`). In the proof of Theorem 2 (Minimum entropy principle, line 412), `Δs(x̄(t), t) > 0` is stated at a spatial minimum `x̄(t)`, whereas smoothness yields `Δs(x̄(t), t) ≥ 0`; the formalized proof (`Papers.arxiv_2206_09568.minimum_entropy_principle_of_uniform_tendsto` in `Papers/arxiv_2206_09568/MinimumEntropy.lean`) applies the weak parabolic minimum principle directly without assuming strict positivity of `Δs`.
- **Section 3.3 (proof of Theorem 4, lines 462 and 469)**: Line 462 writes "Multiplying the density equation (13) with `ρ`" in place of multiplying by `f(s)` (the subsequent display uses the factor `f(s)`). Line 469 writes `< f'(s) J₂` for the upper bound `ε ρ f''(s) |∇s|² + f'(s) J₁`, whereas equality holds whenever `∇s = 0` (`∇ρ = ∇e = 0` or critical points of `s`), so the valid inequality is `≤ f'(s) J₂` (`Papers.arxiv_2206_09568.generalized_entropy_inequality_of_isMonolithicMhdOn`).
- **Appendix B (display for `e_{UU}`, line 1164)**: The `(1, 1)` entry writes `2 e / ρ³` instead of `2 E / ρ³`; the subsequent congruence matrices `C` and `P S_{UU} Pᵀ` are unaffected.
