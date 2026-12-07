# Gauge-Invariant Semi-Discrete Wigner Theory (`arXiv:2208.09208v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v3`, Phys.
Rev. A 106, 052213 (2022)).

## Formalization Notes

All references below are to `main.tex` of Mihail Nedjalkov, Mauro
Ballicchia, Robert Kosik, and Josef Weinbub, *Gauge-Invariant Semi-Discrete Wigner Theory*
(`arXiv:2208.09208v3`, Phys. Rev. A 106, 052213 (2022)). All counterexamples compile under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers (`erratum1`–`erratum3` using
smooth compactly supported phase-space profiles and `erratum4` using an explicit discrete mode
profile), satisfying all standing assumptions of the paper.

### 1. Sign discrepancy in Eq. (20) and Appendix A Eq. (A1)

- **Source location**: Section III.A (`main.tex`, lines 638–648, Eq. (20)) and Appendix A
  (`main.tex`, lines 1122–1134, Eq. (A1)).
- **Note**: Substituting the kernel $D^F$ from Eq. (16) (line 534, which carries a
  leading minus sign) into Eq. (15) (line 522, which subtracts $e / (2 i \hbar) \dots D^F$)
  cancels the two minus signs and yields $+ e / (2 i \hbar)$ in $\mathcal{T}$ rather than the printed
  $- e / (2 i \hbar)$ in Eq. (20). Propagating the printed minus sign produces
  $- e E_x x$ and $- e E_y y$ in Eq. (A1) instead of $+ e E_x x$ and $+ e E_y y$. Notice
  that moving the repaired $+ e E_x x$ and $+ e E_y y$ terms from the right-hand side $\mathcal{T}$
  to the right-hand side of $\mathcal{D} = \mathcal{T}$ recovers the $- e E_x x$ and $- e E_y y$ signs
  printed in Eq. (18) (line 560) and Eq. (23) (lines 728 and 736).
- **Lean repair & counterexample (`Papers/arxiv_2208_09208/LinearFieldIntegrals.lean`)**:
  - Repaired derivation: `Papers.arxiv_2208_09208.mathcalTLinear_eq_tauendRepaired`.
  - Exact evaluation of the printed operators: `Papers.arxiv_2208_09208.mathcalTLinearPrinted_eq_tauendPrinted`.
  - Smooth compactly supported counterexample separating repaired and printed values for both
    Eq. (20) and Eq. (A1):
    `Papers.arxiv_2208_09208.erratum1_taulin_tauend_sign_counterexample`.

### 2. Swapped spatial derivatives and duplicated/unrestricted `B₁` terms in Eq. (23) and Appendix C

- **Source location**: Section III.A (`main.tex`, lines 741–766, Eq. (23)) and
  Appendix C (`main.tex`, lines 1198 and 1208–1236).
- **Note**: Evaluating the `s`-integrals of the first-order `B₁` term in Eq. (22)
  (lines 689–695, `-(B₁ e / (12 m)) (s_y² ∂_x - s_y s_x ∂_y) f_w`) on the centered box
  `[-L_x/2, L_x/2] × [-L_y/2, L_y/2]` yields three discrepancies relative to the printed displays:
  1. **Swapped `∂_x` and `∂_y` in all three `B₁` gradient terms**: the mixed `s_x s_y` Fourier
     term (`(-1)^{m_x}/(m_x ΔP_x) · (-1)^{m_y}/(m_y ΔP_y)`) acts on `∂_y f_w` rather than
     `∂_x f_w`, whereas the `s_y²` terms (`(m_y ΔP_y)^{-2}` and `L_y² / 12`) act on `∂_x f_w`
     rather than `∂_y f_w`.
  2. **Duplicated and missing-Kronecker `m_y ≠ 0` terms**: the `s_y²` integral over `s_x` vanishes
     whenever `m_x ≠ 0` (`δ_{m_x, 0}`), leaving only the zero-mode contribution
     `-(B₁ e L_y² / (144 m)) ∂_x f_w(P_M, x)` (`m_x = m_y = 0`) and the single 1D series
     `-(B₁ ℏ² e / (6 m)) ∑_{m_y ≠ 0} ((-1)^{m_y}/(m_y ΔP_y)²) ∂_x f_w(M_x ΔP_x, (M_y - m_y) ΔP_y, x)`.
     In Eq. (23) and Appendix C, the `2/12 = 1/6` `(m_y ≠ 0)` term is inaccurately
     duplicated inside the `(1 - δ_{m,0})` / `m_x, m_y ≠ 0` sum while omitting `δ_{m_x, 0}` on the
     separate `1/6` `m_y ≠ 0` term.
  3. **Momentum-step label slip in Appendix C (`main.tex` line 1198)**: the second Lorentz-force
     summand prints `f_w(M_x ΔP_x, (M_y - m_y) ΔP_x, x)` instead of `(M_y - m_y) ΔP_y`.
- **Lean repair & counterexamples (`Papers/arxiv_2208_09208/LinearFields.lean`)**:
  - Repaired derivation from Eqs. (21)–(22):
    `Papers.arxiv_2208_09208.linearEMTauOp_eq_discreteLinearEMOp` and
    `Papers.arxiv_2208_09208.discreteLinearEMOp_eq_discreteLinearEMRHS`.
  - Smooth compactly supported counterexamples under all standing assumptions:
    `Papers.arxiv_2208_09208.erratum2_eqdiscrete_counterexample` and
    `Papers.arxiv_2208_09208.erratum2_appendixC_counterexample`.

### 3. Leading sign discrepancy in Appendix D Eq. (D2) and canceling chain-rule sign

- **Source location**: Appendix D (`main.tex`, line 1307, Eq. (D2), and line 1333).
- **Note**: Integrating `ξ_y ↦ e^{-i ξ_y s_y / ħ} f_w(P_y - ξ_y, ·)` by parts in `ξ_y` and
  evaluating the damped `s_y` integral gives prefactor
  `-(ℏ C P_x / (-i 2 π ℏ)) · (i ℏ) = +(ℏ C P_x / (2 π))` multiplying
  `((ξ_y + i ℏ α)⁻¹ - (ξ_y - i ℏ α)⁻¹) ∂_{ξ_y}[f_w(P_y - ξ_y, ·)]`. Line 1307 prints an overall
  leading minus sign `-ℏ C P_x / (2 π)` instead of `+ℏ C P_x / (2 π)`. Subsequently, at line 1333,
  the paper omits the chain-rule minus sign in `∂_{ξ_y}[f_w(P_y - ξ_y, ·)] = -(∂_{P_y} f_w)(P_y - ξ_y, ·)`,
  so the two sign slips cancel and the final limit `I = (B(y) e / m) P_x ∂_{P_y} f_w` (line 1333 and
  Eq. (D5)) holds as stated.
- **Lean repair & counterexample (`Papers/arxiv_2208_09208/SokhotskiRegularization.lean`)**:
  - Amended identity and Poisson-kernel reduction:
    `Papers.arxiv_2208_09208.regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS` and
    `Papers.arxiv_2208_09208.regularizedFirstMagneticIntegral_eq_poisson`.
  - Smooth compactly supported nonnegative bump counterexample to the printed sign in
    Eq. (D2): `Papers.arxiv_2208_09208.erratum3_IbyParts_printed_sign_counterexample`.
  - Complete `α → 0⁺` limit recovery:
    `Papers.arxiv_2208_09208.tendsto_regularizedFirstMagneticIntegral_magneticCouplingConst`.

### 4. Index sign discrepancy in Section III.C.1 step (iv) Kronecker-delta identity

- **Source location**: Section III.C.1 (`main.tex`, line 955, step (iv)).
- **Note**: The printed identity
  `f_w(P_{M + Q}, x) = ∑_m δ_{m, Q} f_w(P_{M - m}, x)` evaluates on the right-hand side to
  `f_w(P_{M - Q}, x)` rather than `f_w(P_{M + Q}, x)`. Rewriting `+Q` shifts in the finite-difference
  stencils as convolution against `f_w(P_{M - m}, x)` requires `δ_{m, -Q}`, or equivalently
  replacing the left-hand side with `f_w(P_{M - Q}, x)`.
- **Lean repair & counterexample (`Papers/arxiv_2208_09208/IntegralRepresentation.lean`)**:
  - Explicit counterexample: `Papers.arxiv_2208_09208.erratum4_kronecker_shift_counterexample`.
  - Adjusted formulations and full 19-point stencil Kronecker expansion:
    `Papers.arxiv_2208_09208.kronecker_shift_repaired_neg`,
    `Papers.arxiv_2208_09208.kronecker_shift_repaired_sub`, and
    `Papers.arxiv_2208_09208.discreteSemiLocalOp_eq_kronecker_sum`.

### Analytical Domain Hypotheses

- **$\ell^1$-summable momentum slices (`LinearFieldIntegrals.lean`, `LinearFields.lean`)**:
  `mathcalTLinear_eq_tauendRepaired`, `mathcalTLinearPrinted_eq_tauendPrinted`, and
  `discreteLinearEMOp_eq_discreteLinearEMRHS` hold for any unconditionally ($\ell^1$-)summable
  momentum slice (`Summable fun K : Mode2 ↦ fw K x`, and likewise for `dx_fw`, `dy_fw`), without
  assuming finite momentum support.
- **Bounded-domain force hypothesis for Eq. (27) (`VolterraScattering.lean`)**:
  `isFreeVolterraSolutionOn_freeVolterraNeumannSolution`, `eq_of_isFreeVolterraSolutionOn`, and
  `im_eq_zero_of_isComplexFreeVolterraSolutionOn` assume a globally bounded continuous force
  `∀ M x i, |F M x i| ≤ M_F`. On unbounded $\mathbb{Z}^2 \times \mathbb{R}^2$, an untruncated
  `linearLorentzForce2D` grows linearly in $(M, x)$ (and quadratically along free-streaming
  characteristics when $B_1 \ne 0$), preventing global Neumann convergence for arbitrary $T > 0$.
  This matches the bounded computational domain $\Omega$ and finite momentum mesh of the paper
  (`main.tex:255-278, 1143-1146`; `not_bounded_linearLorentzForce2D` proves untruncated
  `linearLorentzForce2D` is globally unbounded on $\mathbb{Z}^2 \times \mathbb{R}^2$ whenever
  $e \ne 0$ and any field component is nonzero). `clampedLinearLorentzForce2D` models this cutoff
  while agreeing identically with `linearLorentzForce2D` on any box
  $[-R_P, R_P]^2 \times [-R_x, R_x]^2$ (`isFreeVolterraSolutionOn_clampedLinearLorentz`,
  `eq_of_isFreeVolterraSolutionOn_clampedLinearLorentz`,
  `im_eq_zero_of_isComplexFreeVolterraSolutionOn_clampedLinearLorentz`,
  `exists_nontrivial_freeVolterraSolution_witness`,
  `exists_nontrivial_complexFreeVolterraSolution_witness`).
- **Spatially uniform specialization of `volterra_resolvent_bridge` (`VolterraScattering.lean`)**:
  `PaperLib.Analysis.IntegralEquation.Volterra` requires operator-norm continuity in `E →L[ℝ] E`,
  whereas free-streaming spatial translations `x ↦ x - (t - s) P_M / m` (and the relative stencil
  shifts between neighboring momentum modes) are only strongly continuous on bounded continuous
  function spaces (`‖T_h - T_{h'}‖ = 2` for `h ≠ h'`). Thus `volterra_resolvent_bridge` and
  `volterraNeumannSolution_eq_isFreeVolterraSolutionOn` instantiate `PaperLib`'s Banach resolvent
  API for spatially uniform data and force on `Mode2 →ᵇ ℝ`, while Section 1 of
  `VolterraScattering.lean` proves global existence, uniqueness, and real-valuedness directly for
  the full spatially non-local $B_1 \ne 0$ equation.

### Minor Typographical Notes (Non-Blocking Display Slips)

The following minor typographical slips appear in `main.tex` and do
not affect the formalized statements:

- **Line 403 (Eq. (11))**: the left-hand side writes `I^F(x, m, τ)`, omitting `, η` (included on
  lines 413 and 449).
- **Line 496 (Eq. (14))**: prints `P_M Δp` in the exponent instead of `P_M`.
- **Line 723 (Eq. (23) left-hand side)**: prints `f_w(P_M, m)` instead of `f_w(P_M, x)`.
- **Line 801 (Eq. (24))**: prints `P_{M_x} s_y - P_{M_y} s_y` instead of
  `P_{M_x} s_y - P_{M_y} s_x` (correct in Eq. (22) line 685 and Eq. (D6)
  line 1361); line 825 also repeats `P_{M_x} = M_x ΔP_x → P_x` where the second entry should be
  `P_{M_y} = M_y ΔP_y → P_y`.

## Source & Attribution

- **Title**: *Gauge-Invariant Semi-Discrete Wigner Theory*
- **Author(s)**: Mihail Nedjalkov, Mauro Ballicchia, Robert Kosik, Josef Weinbub
- **Copyright**: Copyright © 2022 Mihail Nedjalkov, Mauro Ballicchia, Robert Kosik, Josef Weinbub (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09208 (`arXiv:2208.09208v3`); DOI: https://doi.org/10.1103/PhysRevA.106.052213; Phys. Rev. A 106, 052213 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, derivations, asymptotic limits, integral representations,
solvability theorems, and trajectory reductions in `main.tex`
(`arXiv:2208.09208v3`, submitted `2022-08-19`, updated `2022-11-23`), with **every theorem proved under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` placeholders. All paper
declarations reside inside `namespace Papers.arxiv_2208_09208`, built on canonical `Mathlib`
spaces (`Fin 3 → ℝ`, `Fin 3 → ℤ`, `Fin 2 → ℝ`, `Fin 2 → ℤ`, `BoundedContinuousFunction`,
`ContDiffBump`) and reusable `PaperLib` Fourier, Sokhotski--Plemelj, and Volterra modules.

Scope notes:
- **Exact formal coverage**: Sections II–IV and Appendices A–E (Eqs. (1)–(27), the unnumbered
  scalar-potential line integral identity following Eq. (14), Appendices A–E including Eqs. (A1),
  (D1)–(D6), and (E1), Section IV accelerated-trajectory formulation, and concrete smooth
  non-vacuity witnesses).
- **Physical heuristic remarks and numerical scale tables**: Appendix B order-of-magnitude
  estimates are formalized as exact algebraic suppression bounds and SI electron inequalities in
  `LinearFields.lean`; the Monte Carlo stochastic particle heuristic of Section III.C.2 is
  mathematically grounded by the normalized `scatteringDensity` measure and expectation
  representation in `VolterraScattering.lean`.
- **Statement discrepancies**: Four verified sign, derivative, or index discrepancies in
  `arXiv:2208.09208v3` are documented with compiling genuine-carrier counterexamples and sharp
  repairs in `## Formalization Notes`.

## Module Overview

| Module | Source Coverage | Key Formalized Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2208_09208/Defs.lean) | Sec. I–II.A (Eqs. (1)–(4), (6)–(7)) | `continuousWigner`, `discreteWigner`, gauge invariance, Hermitian reality, $L^\infty$ bound, marginal completeness, box scaling, kernels `kernelHF`/`IF`/`DF`, `discreteWignerPotential`, `exists_nontrivial_discreteWigner_witness` |
| [SokhotskiRegularization.lean](Papers/arxiv_2208_09208/SokhotskiRegularization.lean) | Appendix D (Eq. (D2)) | `regularizedFirstMagneticIntegral`, `regularizedFirstMagneticIntegral_eq_repairedIbyPartsRHS`, `regularizedFirstMagneticIntegral_eq_poisson`, `erratum3_IbyParts_printed_sign_counterexample`, `tendsto_regularizedFirstMagneticIntegral_magneticCouplingConst` |
| [EvolutionOperator.lean](Papers/arxiv_2208_09208/EvolutionOperator.lean) | Sec. II.B (Eq. (8), Wilson-line gradients) | `curl3D_add_grad_eq_self`, `minimalCouplingKineticLHS_eq_twoPoint_commutator`, `vonNeumannComEq`, `partialReal_wilsonLineIntegral_pos`, `partialReal_wilsonLineIntegral_rel` |
| [KineticConjugation.lean](Papers/arxiv_2208_09208/KineticConjugation.lean) | Sec. II.B (Eq. (9)) | `wilsonLineFullPhase`, `dressedRhoCom`, `partialReal_posFieldResidual_eq_partialReal_relFieldResidual`, `wilsonLineFullPhase_mul_minimalCouplingKineticLHS`, `kineticIntegral_eq_De` |
| [EvolutionEquation.lean](Papers/arxiv_2208_09208/EvolutionEquation.lean) | Sec. II.B–C (Eqs. (11)–(19)) | `kernelIF_eq_sum_discreteConvolution`, `kineticDriftIntegralDe_eq_discreteSum`, `calPIntegral_eq_tsum_discreteWignerPotential`, `wignerEvolutionEqIWE_of_vonNeumannComEq`, `wignerEvolutionEqIWE_gauge_invariant`, `not_summable_norm_harmonic_axis`, `wignerEvolutionEqIWE_homogeneous_magnetic_iff`, `exists_nontrivial_wignerEvolutionEqIWE_witness` |
| [LinearFieldIntegrals.lean](Papers/arxiv_2208_09208/LinearFieldIntegrals.lean) | Sec. III.A (Eqs. (20)–(22)), App. A (Eq. (A1)) | `tauIntegral_linearElectric_eq`, `tauIntegral_linearMagnetic_first_eq`, `tauIntegral_linearMagnetic_second_eq`, `tauEtaIntegral_linearMagnetic_quad_eq`, `mathcalTLinear_eq_tauendRepaired`, `erratum1_taulin_tauend_sign_counterexample` |
| [LinearFields.lean](Papers/arxiv_2208_09208/LinearFields.lean) | Sec. III.A (Eq. (23)), App. B, App. C | `appendixB_nanoscale_hierarchy`, `linearEMTauOp_eq_discreteLinearEMOp`, `discreteLinearEMOp_eq_discreteLinearEMRHS`, `erratum2_eqdiscrete_counterexample`, `erratum2_appendixC_counterexample`, `exists_nontrivial_discreteLinearEM_witness` |
| [LongCoherenceLimit.lean](Papers/arxiv_2208_09208/LongCoherenceLimit.lean) | Sec. III.B.1 (Eq. (24)), App. D (Eqs. (D5)–(D6)) | `tendsto_firstMagneticI`, `tendsto_firstMagneticII`, `tendsto_discreteFirstMagneticTerm2D`, `tendsto_double_alt_sample_sum` |
| [LongCoherenceContinuum.lean](Papers/arxiv_2208_09208/LongCoherenceContinuum.lean) | Sec. III.B.2–3 (Eq. (25)), App. E (Eq. (E1)) | `tendsto_discreteSecondMagneticTerm2D`, `tendsto_discreteElectricTerm2D`, `continuousLinearEMEq_iff_lorentzForceWignerEq`, `lorentzForceWignerEq_homogeneousMagneticField_iff`, `exists_nontrivial_longCoherenceLimit_witness` |
| [IntegralRepresentation.lean](Papers/arxiv_2208_09208/IntegralRepresentation.lean) | Sec. III.C (Eqs. (26)–(27)) | `tendsto_fdMomentumX`, `tendsto_fdThirdPyyX`, `tendsto_fdThirdPxPyY`, `erratum4_kronecker_shift_counterexample`, `discreteSemiLocalOp_eq_kronecker_sum`, `isFreeVolterraSolutionOn_iff_pde` |
| [VolterraScattering.lean](Papers/arxiv_2208_09208/VolterraScattering.lean) | Sec. III.C.2 (after Eq. (27), Neumann series & scattering expectation) | `isFreeVolterraSolutionOn_freeVolterraNeumannSolution`, `eq_of_isFreeVolterraSolutionOn`, `im_eq_zero_of_isComplexFreeVolterraSolutionOn`, `volterra_resolvent_bridge`, `integral_scatteringDensity_eq_one_sub_dampingFactor`, `isFreeVolterraSolutionOn_iff_scattering_expectation` |
| [LinearLorentzVolterra.lean](Papers/arxiv_2208_09208/LinearLorentzVolterra.lean) | Sec. III.C.2 (bounded-domain `Ω` cutoff for Eq. (27)) | `eq_freeVolterraNeumannSolution_of_isFreeVolterraSolutionOn`, `clampedLinearLorentzForce2D`, `clampedLinearLorentzForce2D_eq_linearLorentzForce2D`, `isFreeVolterraSolutionOn_clampedLinearLorentz`, `eq_of_isFreeVolterraSolutionOn_clampedLinearLorentz`, `im_eq_zero_of_isComplexFreeVolterraSolutionOn_clampedLinearLorentz`, `not_bounded_linearLorentzForce2D`, `exists_nontrivial_freeVolterraSolution_witness`, `exists_nontrivial_complexFreeVolterraSolution_witness` |
| [AcceleratedTrajectories.lean](Papers/arxiv_2208_09208/AcceleratedTrajectories.lean) | Sec. IV (accelerated Newtonian trajectories & quantum-only Volterra form) | `eq_of_isAccelTrajectory`, `isAcceleratedVolterraSolutionOn_iff_pde`, `isAcceleratedVolterraSolutionOn_homogeneousMagnetic`, `isAccelTrajectory_cyclotron`, `cyclotron_speed_sq_preserved`, `exists_nontrivial_cyclotron_witness` |

Upstream reusable infrastructure developed or reused under `PaperLib/`:
- `PaperLib.Analysis.Fourier.BoxFourier`: normalized anisotropic box Fourier analysis,
  unit-torus bridge, Parseval decoupling, convolution, and inversion.
- `PaperLib.Analysis.Fourier.BoxMomentLimits`: 1D polynomial box Fourier moments and
  `L → ∞` continuum derivative limits.
- `PaperLib.Analysis.Complex.SokhotskiLimit`: Sokhotski--Plemelj regularization limits.
- `PaperLib.Analysis.IntegralEquation.Volterra.{Defs,Bounds,Resolvent}`: Volterra equations of
  the second kind, Neumann series, and resolvent kernels.

## Verification

- Build target: `lake build`
- Environment linter: `lake exe runLinter --no-build`
- Module-system check: `lake exe module-system Papers.arxiv_2208_09208`
- Axiom audit: `lake exe axioms --module Papers.arxiv_2208_09208` (depends only on
  `propext`, `Classical.choice`, `Quot.sound`)
