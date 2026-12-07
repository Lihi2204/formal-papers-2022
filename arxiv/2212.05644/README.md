# Energy-recurrence Breakdown and Chaos in Disordered Fermi–Pasta–Ulam–Tsingou Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to the compiled LaTeX source `fput_csf_arXiv.tex` (`arXiv:2212.05644v1`). The first two items below identify analytical discrepancies in Section 4.2 under the paper's standing assumptions, witnessed by compiling counterexamples in `Papers.arxiv_2212_05644` and paired with sharp amended formulations proved under standard Lean axioms; the remaining items document modeling conventions, cross-reference slips, and numerical rounding observations.

### 1. Section 4.2 (`lines 447, 453, 455`): Boundary Strictness and Degenerate Slopes in the Well-Defined Domain

- **Compiled source claim (`fput_csf_arXiv.tex`, `arXiv:2212.05644v1`, lines 435, 444–456)**: The well-defined domain of the polar transformation Eq. (19) is defined by the inequalities `P - Δ > 0` and `P + Δ ≥ 0` (`r₂ > 0` and `r₁ ≥ 0`). Lines 447 and 455 then state strict inequalities `Δ > max {Δ_crit^1, Δ_crit^2}` when `(Atilde - Btilde) / (Atilde + Btilde) ≥ 1` and `Δ < min {Δ_crit^1, Δ_crit^2}` when `(Atilde - Btilde) / (Atilde + Btilde) < -1`, while grouping the boundary slope `(Atilde - Btilde) / (Atilde + Btilde) = 1` (`Btilde = 0`, where `2 * Btilde = 0` renders `Δ_crit^1 = C (Atilde + Btilde) / (2 Btilde)` singular) into the `≥ 1` branch (and similarly `(Atilde - Btilde) / (Atilde + Btilde) = -1` corresponds to `Atilde = 0`, where `2 * Atilde = 0` in `Δ_crit^2`).
- **Counterexamples (`PolarReduction.lean`)**: Under the paper's defining condition `Δ ∈ reducedDomain e C ↔ 0 < P(Δ) - Δ ∧ 0 ≤ P(Δ) + Δ`, the boundary `r₁ = 0` (`Δ = deltaCrit2 e C`) satisfies `P(Δ) - Δ = 2 r₂² > 0` and `P(Δ) + Δ = 0` whenever `r₂ > 0`:
  - `reducedDomain_boundary_counterexample`: for `e = ⟨2, -1⟩` (`slope = 3 > 1`) and `(q₁, q₂) = (0, 1)`, `Δ = polarDelta 0 1 = deltaCrit2 e C` belongs to `reducedDomain e C` (`P - Δ = 2 > 0`, `P + Δ = 0 ≥ 0`), yet `¬ max (deltaCrit1 e C) (deltaCrit2 e C) < Δ`.
  - `reducedDomain_boundary_counterexample_neg_slope`: for `e = ⟨1, -2⟩` (`slope = -3 < -1`) and `(q₁, q₂) = (0, 1)`, `Δ = polarDelta 0 1 = deltaCrit2 e C ∈ reducedDomain e C`, yet `¬ Δ < min (deltaCrit1 e C) (deltaCrit2 e C)`.
- **Adjusted formulations (`PolarReduction.lean`)**:
  - For generic nonzero slopes (`Atilde ≠ 0`, `Btilde ≠ 0`, `Atilde + Btilde ≠ 0`), `mem_reducedDomain_iff_of_slope_gt_one` (`deltaCrit1 < Δ ∧ deltaCrit2 ≤ Δ`), `mem_reducedDomain_iff_of_slope_abs_lt_one` (`deltaCrit2 ≤ Δ ∧ Δ < deltaCrit1`), and `mem_reducedDomain_iff_of_slope_lt_neg_one` (`Δ < deltaCrit1 ∧ Δ ≤ deltaCrit2`) close the `Δ_crit^2` endpoint, while the strict `max`/`min` intervals characterize the open interior `reducedOpenDomain` (`r₁ > 0` and `r₂ > 0`; `mem_reducedOpenDomain_iff_of_*`).
  - Degenerate slopes `1` (`Btilde = 0`) and `-1` (`Atilde = 0`) are characterized without dividing by zero in `mem_reducedDomain_iff_of_B_zero` (`0 < C ∧ deltaCrit2 ≤ Δ`) and `mem_reducedDomain_iff_of_A_zero` (`0 ≤ C ∧ Δ < deltaCrit1`).

### 2. Section 4.2 (`lines 461–464`, Eq. (21)): Phase Coordinate `θ₂` for `Atilde < 0`

- **Compiled source claim (`fput_csf_arXiv.tex`, `arXiv:2212.05644v1`, lines 329, 460–464, Eq. (21))**: Under general real couplings `A_i, B_i ∈ ℝ`, Eq. (21) writes unconditionally `θ₂ = π / 2` for the second equilibrium `(θ₂, Δ₂)` of Eqs. (20a)–(20c) (while splitting `θ₁ = 0` for `Btilde > 0` and `θ₁ = π / 2` for `Btilde < 0`). Because Eq. (20c) takes the positive branch `s = √(2 (P - Δ)) > 0` in the term `-s` of `θ̇`, flipping the sign of `Atilde` flips the sign needed for `cos (2 θ₂)` to cancel `-s`.
- **Counterexample (`Bifurcation.lean`)**:
  - `reducedThetaRHS_eqDelta2_pi_div_two_eq_one_of_Atilde_neg` proves that for *every* `e` with `e.Atilde < 0`, `e.Btilde ≠ 0`, `e.Atilde + e.Btilde ≠ 0`, and `0 ≤ eqDisc e C`, evaluating `reducedThetaRHS` at `(eqDelta2 e C, π / 2)` yields `1 ≠ 0` identically.
  - `theta2_pi_div_two_counterexample_neg_Atilde` instantiates this on a genuine interior point `e = ⟨-1, 2⟩`, `C = 0`, where `eqDelta2 e 0 = -1 / 18 ∈ reducedOpenDomain e 0` and `(eqDelta2 e 0, 0)` satisfies `reducedVectorField e 0 = 0`, whereas `reducedThetaRHS e 0 (eqDelta2 e 0) (π / 2) = 1` and `reducedVectorField e 0 (eqDelta2 e 0, π / 2) ≠ 0`.
- **Adjusted formulations (`Equilibrium.lean`)**:
  - `eqTheta2 e := if 0 ≤ e.Atilde then Real.pi / 2 else 0` solves `reducedVectorField e C (eqDelta2 e C, eqTheta2 e) = 0` for all `Atilde ≠ 0` (`reducedVectorField_eqDelta2_eq_zero`), matching `θ₂ = π / 2` whenever `0 < Atilde` (`reducedVectorField_eqDelta2_pi_div_two_eq_zero`).
  - `eqTheta1 e C := if 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde then 0 else Real.pi / 2` solves `reducedVectorField e C (eqDelta1 e C, eqTheta1 e C) = 0` for all `Atilde ≠ 0` (`eqDisc ≠ 1`, `reducedVectorField_eqDelta1_eq_zero`), and `eqTheta1_of_mem_reducedOpenDomain` proves this coincides with `if 0 < e.Btilde then 0 else π / 2` whenever `eqDelta1 e C ∈ reducedOpenDomain e C`.

### 3. Section 3 (`lines 197, 200`, Eq. (10)): Non-Vanishing Tolerances and Deterministic Interval Support

- **Kinetic index and `v_j ≠ 0` guard (`Disorder.lean`)**: In Eq. (10), the kinetic sum is indexed from `j = 0` to `N` with `p_0 = 0` (`line 101`), leaving interior momenta `p_1, …, p_N`, and each term `p_j² / v_j` requires `v_j ≠ 0`. `Disorder.lean` sums kinetic energy over `j : Fin N`, guards general-profile Hamiltonian theorems (`isSymDisorderHamSol_iff_second_order`, `symDisorderHamiltonian_const_of_isSymDisorderHamSol`) by `∀ j, v j ≠ 0`, and provides direct tolerance-interval corollaries `isSymDisorderHamSol_iff_second_order_of_tolerance` and `symDisorderHamiltonian_const_of_tolerance` for `τ < 100` (where `IsToleranceProfile.ne_zero` proves `v_j > 0` and hence `v_j ≠ 0`, with `τ < 100` proved sharp by `exists_isToleranceProfile_nonpos_of_ge_100`).
- **Deterministic tolerance interval (`Disorder.lean`)**: On `line 200`, variabilities drawn from a Gaussian distribution with mean `1` and standard deviation `σ = (1 / 3) * 0.01 τ` are stated to lie in `[1 - 0.01 τ, 1 + 0.01 τ]` (the standard `3σ`-truncation convention for numerical realizations). All analytical derivations in Sections 3–4 depend on this bounded support, which `IsToleranceProfile τ v` models directly.

### 4. Sections 2, 3, 4.1, 4.2, and 5: Index, Rotating-Frame, Cross-Reference, and Rounding Notes

- **Section 2 (`line 165`, Eq. (8), `InitialData.lean`)**: Eq. (8) prints `\sin(\pi i / (N + 1))` for `j = 1, …, N`, where `i` is a typographical slip for the particle index `j`.
- **Section 2 (`line 169`) vs. Section 5 (`line 582`) (`InitialData.lean`, `Chaos.lean`)**: For `N = 64`, `E = 65 * sin(π / 130)² ≈ 0.0379526` rounds to `0.03795` (`line 169`) and is printed as `0.0379` by truncation (`line 582`); `fputHamiltonian_fputSineInit_bounds_table` and `fputPhaseH_sineInit_bounds_table` prove `0.03795 < E 64 < 0.03796`.
- **Section 3 (`line 243`, `NonlinearDisorder.lean`)**: The prose phrase "applying a two normal-mode approximation to Eqs. (2)" refers to the disordered nonlinear-only system Eqs. (11)–(12).
- **Section 4.1 (`lines 344–356`, Eqs. (15)–(16), `MultipleScale.lean`)**: `msMode1Leading` and `msMode2Leading` adopt the rotating-frame shift `q_j(ε t) * exp(i (ω_j + ε) t)` (`(q_j(T) * exp(i T)) * exp(i ω_j t)`) so that secular cancellations produce the autonomous form `i q_j' = q_j + ...` in Eqs. (16a)–(16b).
- **Section 4.2 (`line 520`, `Bifurcation.lean`)**: Exact arithmetic at the printed 2-decimal rounded `τ = 10%` parameters `(Atilde, Btilde) = (4.97, 0.05)` gives `Δ₁ ≈ 6.2978 ∈ (6.29, 6.31)` and `Δ₂ ≈ 4.0294 ∈ (4.02, 4.04)` (`equilibrium_witness_tau10`), whereas the paper prints `(6.27, 4.08)` from unrounded realization values; for `τ = 0%` (`(3.63, 0.91)`) and `τ ≈ 10.0833%` (`(5.3932, -0.0015)`), exact enclosures match all reported digits.

## Source & Attribution

- **Title**: *Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices*
- **Author(s)**: Zulkarnain, H. Susanto, C. G. Antonopoulos
- **Copyright**: Copyright © 2022 Zulkarnain, H. Susanto, C. G. Antonopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05644 (`arXiv:2212.05644v1`, compiled source `fput_csf_arXiv.tex`); DOI: https://doi.org/10.1016/j.chaos.2022.112850; *Chaos, Solitons, and Fractals*, 2022, 165(1):112850
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the analytical definitions, equations of motion, algebraic and analytic proofs, bifurcation structure, chaos diagnostics, and concrete parameter witnesses of `arXiv:2212.05644v1` (`fput_csf_arXiv.tex`, stopping at `\end{document}` on line 905). Figures 1–6 and 11–14 report long-time numerical ODE integrations (`t = 10^8` via Yoshida's 4th-order symplectic integrator and DOP853), polynomial regression fits, and finite-sample Monte Carlo statistics rather than analytical theorems.

All declarations across all 14 modules reside inside `namespace Papers.arxiv_2212_05644` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Map

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Lattice.lean`](Papers/arxiv_2212_05644/Lattice.lean) | Sec. 2 (Eqs. (1)–(2)) | Fixed-boundary FPUT-`α` displacements, bond stretches, Dirichlet Laplacian quadratic identity (`Matrix.poissonTridiag`), Fréchet gradient, Newtonian/Hamiltonian equivalence, energy conservation |
| [`NormalModes.lean`](Papers/arxiv_2212_05644/NormalModes.lean) | Sec. 2 (Eqs. (3)–(7)) | Orthonormal DST-I transform (`Matrix.dstOneMatrix`), dispersion frequencies `ω_k = 2 sin(kπ / (2(N+1)))`, 1:2 detuning `ω₂ < 2 ω₁`, modal energy decomposition, linear harmonic solutions |
| [`InitialData.lean`](Papers/arxiv_2212_05644/InitialData.lean) | Sec. 2 (Eq. (8), lines 163–189, 582) | Lowest-mode sinusoidal datum, DST-I representation, palindrome anti-symmetric vanishing of `H₃`, `α`-independent energy formula, strict decrease in `N`, certified enclosures for `N = 4, 8, 16, 32, 64` |
| [`Disorder.lean`](Papers/arxiv_2212_05644/Disorder.lean) | Sec. 3 (Eqs. (9)–(10)) | Tolerance intervals `IsToleranceProfile`, sharpness of `τ < 100`, symmetric disordered Hamiltonian lattice, ODE equivalence, energy conservation (including direct `IsToleranceProfile` corollaries) |
| [`NonlinearDisorder.lean`](Papers/arxiv_2212_05644/NonlinearDisorder.lean) | Sec. 3 (Eqs. (11)–(12)) | Nonlinear-only disordered ODEs in real and normal-mode coordinates; Schwarz cross-partial theorem proving non-existence of any `C²` diagonal-weighted or unweighted potential when `α ≠ 0` and `v_j ≠ v_{j+1}` |
| [`SymplecticFlow.lean`](Papers/arxiv_2212_05644/SymplecticFlow.lean) | Sec. 5 (`lines 554–570`, Eq. (27)) | Euclidean phase-space Hamiltonian vector field (`TauCeti.stdSymplecticForm`), integral curves, non-Hamiltonian phase vector field, general variational equation, global symplectic linearized flow |
| [`Chaos.lean`](Papers/arxiv_2212_05644/Chaos.lean) | Sec. 5 (Eq. (27), `lines 560–598`) | Finite-time and asymptotic mLE (`finiteTimeMLE`, `HasAsymptoticMLE`), `O(1/t)` regular vs. positive exponential criteria, SALI range `[0, √2]`, collinearity/orthogonality characterizations, `α = 0` FPUT harmonic regular witnesses, 2D hyperbolic saddle chaotic witness, phase-space initial-energy table |
| [`MultipleScale.lean`](Papers/arxiv_2212_05644/MultipleScale.lean) | Sec. 4.1 (Eqs. (13)–(18)) | Two normal-mode quadratic ODE, slow-time envelope ODE, `C¹`/`C²` bootstrap, multiple-scale secular cancellation residuals, initial-data correspondence |
| [`EnvelopeInvariants.lean`](Papers/arxiv_2212_05644/EnvelopeInvariants.lean) | Sec. 4.1 (`lines 364–405`) | Three exact conserved quantities (`invI1`, `invI2`, `invI3`), exact energy localization at `Btilde = 0`, uniform amplitude bounds for `Atilde * Btilde > 0`, localized and rotating-wave solutions |
| [`EnvelopeBlowUp.lean`](Papers/arxiv_2212_05644/EnvelopeBlowUp.lean) | Secs. 4.1–4.2 (`lines 364–405`) | Local ODE existence, scalar second-order ODE for `‖q₂‖²`, boundedness criterion `1 + 16 Atilde Btilde r₁² ≥ 0`, Riccati lifespan upper bound, global forward continuation vs. maximal finite-time blow-up (`‖q₁‖, ‖q₂‖ → ∞`) |
| [`TwoModeProjection.lean`](Papers/arxiv_2212_05644/TwoModeProjection.lean) | Sec. 4.1 (Eqs. (12)–(13), (16)) | Explicit DST-I projection of Eq. (12) onto `(Q₁, Q₂)`, homogeneous sign positivity `Atilde, Btilde > 0`, concrete `N = 3, τ = 20%` disordered sign-reversal (`Btilde < 0`) and blow-up witnesses |
| [`PolarReduction.lean`](Papers/arxiv_2212_05644/PolarReduction.lean) | Sec. 4.2 (Eqs. (19)–(20), `lines 406–459, 521–524`) | Polar transformation `(P, Δ, θ)`, conserved constant `C`, forward reduction and reverse phase reconstruction, well-defined domain boundaries `deltaCrit1`/`deltaCrit2`, `Btilde → 0` limits, boundary witnesses |
| [`Equilibrium.lean`](Papers/arxiv_2212_05644/Equilibrium.lean) | Sec. 4.2 (Eqs. (21)–(24)) | Equilibrium coordinates `(Δ_j, θ_j)` and eigenvalues `eqEigSq1`/`eqEigSq2` across all nonzero couplings `Atilde ≠ 0`, necessity of `eqDisc ≥ 0`, `C¹` Fréchet derivative, trace/determinant/charpoly formulas |
| [`Bifurcation.lean`](Papers/arxiv_2212_05644/Bifurcation.lean) | Sec. 4.2 (`lines 460–553`, Fig. 7) | Initial-data discriminant, `Δ > 0 ↔ ‖q₂‖ < ‖q₁‖`, `Atilde < 0` phase counterexample, complete analytical classification of all curves and regions in Fig. 7, Lyapunov saddle instability, certified `τ = 0%, 10%, 10.0833%` witnesses |
