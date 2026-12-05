# Energy-recurrence Breakdown and Chaos in Disordered Fermi–Pasta–Ulam–Tsingou Lattices

## Formalization Notes

All citations refer to the compiled LaTeX source `fput_csf_arXiv.tex` (`arXiv:2212.05644v1`). Both discrepancies below arise under the paper's standing assumptions, are witnessed by compiling counterexamples in `Papers.arxiv_2212_05644`, and have sharp amended formulations proved under standard Lean axioms.

### 1. Section 4.2 (`lines 447, 453, 455`): Boundary Strictness and Degenerate Slopes in the Well-Defined Domain

- **Compiled source claim (`fput_csf_arXiv.tex`, `arXiv:2212.05644v1`, lines 435, 444–456)**: The well-defined domain of the polar transformation `\eqref{transf}` is defined by the inequalities `P - Δ > 0` and `P + Δ ≥ 0` (`r₂ > 0` and `r₁ ≥ 0`). Lines 447 and 455 then state strict inequalities `Δ > max {Δ_crit^1, Δ_crit^2}` when `(Atilde - Btilde) / (Atilde + Btilde) ≥ 1` and `Δ < min {Δ_crit^1, Δ_crit^2}` when `(Atilde - Btilde) / (Atilde + Btilde) < -1`, while grouping the boundary slope `(Atilde - Btilde) / (Atilde + Btilde) = 1` (`Btilde = 0`, where `2 * Btilde = 0` renders `Δ_crit^1 = C (Atilde + Btilde) / (2 Btilde)` singular) into the `≥ 1` branch (and similarly `(Atilde - Btilde) / (Atilde + Btilde) = -1` corresponds to `Atilde = 0`, where `2 * Atilde = 0` in `Δ_crit^2`).
- **Counterexamples (`PolarReduction.lean`)**: Under the paper's defining condition `Δ ∈ reducedDomain e C ↔ 0 < P(Δ) - Δ ∧ 0 ≤ P(Δ) + Δ`, the boundary `r₁ = 0` (`Δ = deltaCrit2 e C`) satisfies `P(Δ) - Δ = 2 r₂² > 0` and `P(Δ) + Δ = 0` whenever `r₂ > 0`:
  - `reducedDomain_boundary_counterexample`: for `e = ⟨2, -1⟩` (`slope = 3 > 1`) and `(q₁, q₂) = (0, 1)`, `Δ = polarDelta 0 1 = deltaCrit2 e C` belongs to `reducedDomain e C` (`P - Δ = 2 > 0`, `P + Δ = 0 ≥ 0`), yet `¬ max (deltaCrit1 e C) (deltaCrit2 e C) < Δ`.
  - `reducedDomain_boundary_counterexample_neg_slope`: for `e = ⟨1, -2⟩` (`slope = -3 < -1`) and `(q₁, q₂) = (0, 1)`, `Δ = deltaCrit2 e C ∈ reducedDomain e C`, yet `¬ Δ < min (deltaCrit1 e C) (deltaCrit2 e C)`.
- **Adjusted formulations (`PolarReduction.lean`)**:
  - For generic nonzero slopes (`Atilde ≠ 0`, `Btilde ≠ 0`, `Atilde + Btilde ≠ 0`), `mem_reducedDomain_iff_of_slope_gt_one` (`deltaCrit1 < Δ ∧ deltaCrit2 ≤ Δ`), `mem_reducedDomain_iff_of_slope_abs_lt_one` (`deltaCrit2 ≤ Δ ∧ Δ < deltaCrit1`), and `mem_reducedDomain_iff_of_slope_lt_neg_one` (`Δ < deltaCrit1 ∧ Δ ≤ deltaCrit2`) close the `Δ_crit^2` endpoint, while the strict `max`/`min` intervals characterize the open interior `reducedOpenDomain` (`r₁ > 0` and `r₂ > 0`; `mem_reducedOpenDomain_iff_of_*`).
  - Degenerate slopes `1` (`Btilde = 0`) and `-1` (`Atilde = 0`) are characterized without dividing by zero in `mem_reducedDomain_iff_of_B_zero` (`0 < C ∧ deltaCrit2 ≤ Δ`) and `mem_reducedDomain_iff_of_A_zero` (`0 ≤ C ∧ Δ < deltaCrit1`).

### 2. Section 4.2 (`lines 461–464`, `\eqref{theta_1_2}`): Phase Coordinate `θ₂` for `Atilde < 0`

- **Compiled source claim (`fput_csf_arXiv.tex`, `arXiv:2212.05644v1`, lines 329, 460–464, `\eqref{theta_1_2}`)**: Under general real couplings `A_i, B_i ∈ ℝ`, equation `\eqref{theta_1_2}` writes unconditionally `θ₂ = π / 2` for the second equilibrium `(θ₂, Δ₂)` of system `\eqref{reduced}` (while splitting `θ₁ = 0` for `Btilde > 0` and `θ₁ = π / 2` for `Btilde < 0`). Because `\eqref{theta3}` takes the positive branch `s = √(2 (P - Δ)) > 0` in the term `-s` of `θ̇`, flipping the sign of `Atilde` flips the sign needed for `cos (2 θ₂)` to cancel `-s`.
- **Counterexample (`Bifurcation.lean`)**:
  - `reducedThetaRHS_eqDelta2_pi_div_two_eq_one_of_Atilde_neg` proves that for *every* `e` with `e.Atilde < 0`, `e.Btilde ≠ 0`, `e.Atilde + e.Btilde ≠ 0`, and `0 ≤ eqDisc e C`, evaluating `reducedThetaRHS` at `(eqDelta2 e C, π / 2)` yields `1 ≠ 0` identically.
  - `theta2_pi_div_two_counterexample_neg_Atilde` instantiates this on a genuine interior point `e = ⟨-1, 2⟩`, `C = 0`, where `eqDelta2 e 0 = -1 / 18 ∈ reducedOpenDomain e 0` and `(eqDelta2 e 0, 0)` satisfies `reducedVectorField e 0 = 0`, whereas `reducedThetaRHS e 0 (eqDelta2 e 0) (π / 2) = 1` and `reducedVectorField e 0 (eqDelta2 e 0, π / 2) ≠ 0`.
- **Adjusted formulations (`Equilibrium.lean`)**:
  - `eqTheta2 e := if 0 ≤ e.Atilde then Real.pi / 2 else 0` solves `reducedVectorField e C (eqDelta2 e C, eqTheta2 e) = 0` for all `Atilde ≠ 0` (`reducedVectorField_eqDelta2_eq_zero`), matching `θ₂ = π / 2` whenever `0 < Atilde` (`reducedVectorField_eqDelta2_pi_div_two_eq_zero`).
  - `eqTheta1 e C := if 0 < (Real.sqrt (eqDisc e C) - 1) / e.Atilde then 0 else Real.pi / 2` solves `reducedVectorField e C (eqDelta1 e C, eqTheta1 e C) = 0` for all `Atilde ≠ 0` (`eqDisc ≠ 1`, `reducedVectorField_eqDelta1_eq_zero`), and `eqTheta1_of_mem_reducedOpenDomain` proves this coincides with `if 0 < e.Btilde then 0 else π / 2` whenever `eqDelta1 e C ∈ reducedOpenDomain e C`.

## Source & Attribution

- **Title**: *Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices*
- **Author(s)**: Zulkarnain, H. Susanto, C. G. Antonopoulos
- **Copyright**: Copyright © 2022 Zulkarnain, H. Susanto, C. G. Antonopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05644 (`arXiv:2212.05644v1`, compiled source `fput_csf_arXiv.tex`); DOI: https://doi.org/10.1016/j.chaos.2022.112850; *Chaos, Solitons, and Fractals*, 2022, 165(1):112850 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the analytical definitions, equations of motion, algebraic and analytic proofs, bifurcation structure, chaos diagnostics, and concrete parameter witnesses of `arXiv:2212.05644v1` (`fput_csf_arXiv.tex`, stopping at `\end{document}` on line 905; ignoring the uncompiled `2022-12-12 CSF accepted [proofs] arXiv/` duplicate).

All declarations across all 14 modules reside inside `namespace Papers.arxiv_2212_05644` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatizations and zero `sorry`s.

### Scope Boundaries

- **Analytical scope vs. numerical experiments**: Every analytical equation, conservation law, ODE reduction, blow-up criterion, bifurcation curve/region, stability criterion, mLE/SALI theorem, and exact real-number parameter witness in Sections 2–5 is formally proved. By contrast, long-time numerical ODE integrations (`t = 10^8` via Yoshida's 4th-order symplectic integrator and DOP853), random Gaussian realization sampling (100 realizations in Fig. 5, 30 realizations in Figs. 11–14), polynomial regression fits in Fig. 5, and empirical chaotic trajectory percentages (Fig. 14) are computational experiments outside the analytical scope.
- **Tacit modeling conventions**: The symmetric Hamiltonian model (`SymDisorder`, `Disorder.lean`) sums interior kinetic energies over `j = 1, …, N` (using the fixed boundary `p_0 = 0`) and explicitly guards Hamiltonian/conservation statements with `∀ j, v_j ≠ 0`; tolerance variability `v_j ∈ [1 - 0.01 τ, 1 + 0.01 τ]` is modeled directly via `IsToleranceProfile` (sharp for `τ < 100`). For the `τ = 10%` prose summary in Section 4.2 (`line 520`), exact arithmetic at the 2-decimal rounded parameters `(4.97, 0.05)` gives `Δ₁ ∈ (6.29, 6.31)` and `Δ₂ ∈ (4.02, 4.04)`, whereas the paper's `(6.27, 4.08)` reflects unrounded realization values; for `τ = 0%` and `τ ≈ 10.0833%`, exact enclosures match all reported digits.
- **Statement discrepancies**: Two analytical statement discrepancies in Section 4.2 (`lines 447–455` and `\eqref{theta_1_2}`, `lines 461–464`) have compiling counterexamples and adjusted formulations documented in `## Formalization Notes`.

## Module Map

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Lattice.lean`](Papers/arxiv_2212_05644/Lattice.lean) | Sec. 2 (`\eqref{Hamilt}`, `\eqref{eqnmotions}`) | Fixed-boundary FPUT-`α` displacements, bond stretches, Dirichlet Laplacian quadratic identity (`Matrix.poissonTridiag`), Fréchet gradient, Newtonian/Hamiltonian equivalence, energy conservation |
| [`NormalModes.lean`](Papers/arxiv_2212_05644/NormalModes.lean) | Sec. 2 (`\eqref{Pk}`–`\eqref{eqnmotionsnmcoord}`) | Orthonormal DST-I transform (`Matrix.dstOneMatrix`), dispersion frequencies `ω_k = 2 sin(kπ / (2(N+1)))`, 1:2 detuning `ω₂ < 2 ω₁`, modal energy decomposition, linear harmonic solutions |
| [`InitialData.lean`](Papers/arxiv_2212_05644/InitialData.lean) | Sec. 2 (`\eqref{initxi}`, lines 163–189, 582) | Lowest-mode sinusoidal datum, DST-I representation, palindrome anti-symmetric vanishing of `H₃`, `α`-independent energy formula, strict decrease in `N`, certified enclosures for `N = 4, 8, 16, 32, 64` |
| [`Disorder.lean`](Papers/arxiv_2212_05644/Disorder.lean) | Sec. 3 (`\eqref{dis1}`, `\eqref{Hamilt2mod}`) | Tolerance intervals `IsToleranceProfile`, sharpness of `τ < 100`, symmetric disordered Hamiltonian lattice, ODE equivalence, energy conservation |
| [`NonlinearDisorder.lean`](Papers/arxiv_2212_05644/NonlinearDisorder.lean) | Sec. 3 (`\eqref{varnonlin}`, `\eqref{eqnmfsvarnonlin}`) | Nonlinear-only disordered ODEs in real and normal-mode coordinates; Schwarz cross-partial theorem proving non-existence of any `C²` diagonal-weighted or unweighted potential when `α ≠ 0` and `v_j ≠ v_{j+1}` |
| [`SymplecticFlow.lean`](Papers/arxiv_2212_05644/SymplecticFlow.lean) | Sec. 5 (`lines 554–570`, `\eqref{wode}`) | Euclidean phase-space Hamiltonian vector field (`TauCeti.stdSymplecticForm`), integral curves, non-Hamiltonian phase vector field, general variational equation, global symplectic linearized flow |
| [`Chaos.lean`](Papers/arxiv_2212_05644/Chaos.lean) | Sec. 5 (`\eqref{wode}`, `lines 560–598`) | Finite-time and asymptotic mLE (`finiteTimeMLE`, `HasAsymptoticMLE`), `O(1/t)` regular vs. positive exponential criteria, SALI range `[0, √2]`, collinearity/orthogonality characterizations, regular/chaotic tangent witnesses, phase-space initial-energy table |
| [`MultipleScale.lean`](Papers/arxiv_2212_05644/MultipleScale.lean) | Sec. 4.1 (`\eqref{msvar}`–`\eqref{ic-q2}`) | Two normal-mode quadratic ODE, slow-time envelope ODE, `C¹`/`C²` bootstrap, multiple-scale secular cancellation residuals, initial-data correspondence |
| [`EnvelopeInvariants.lean`](Papers/arxiv_2212_05644/EnvelopeInvariants.lean) | Sec. 4.1 (`lines 364–405`) | Three exact conserved quantities (`invI1`, `invI2`, `invI3`), exact energy localization at `Btilde = 0`, uniform amplitude bounds for `Atilde * Btilde > 0`, localized and rotating-wave solutions |
| [`EnvelopeBlowUp.lean`](Papers/arxiv_2212_05644/EnvelopeBlowUp.lean) | Secs. 4.1–4.2 (`lines 364–405`) | Local ODE existence, scalar second-order ODE for `‖q₂‖²`, boundedness criterion `1 + 16 Atilde Btilde r₁² ≥ 0`, Riccati lifespan upper bound, global forward continuation vs. maximal finite-time blow-up (`‖q₁‖, ‖q₂‖ → ∞`) |
| [`TwoModeProjection.lean`](Papers/arxiv_2212_05644/TwoModeProjection.lean) | Sec. 4.1 (`\eqref{eqnmfsvarnonlin}`, `\eqref{msvar}`) | Explicit DST-I projection of `\eqref{eqnmfsvarnonlin}` onto `(Q₁, Q₂)`, homogeneous sign positivity `Atilde, Btilde > 0`, concrete `N = 3, τ = 20%` disordered sign-reversal (`Btilde < 0`) and blow-up witnesses |
| [`PolarReduction.lean`](Papers/arxiv_2212_05644/PolarReduction.lean) | Sec. 4.2 (`\eqref{transf}`–`\eqref{reduced}`, `lines 406–459, 521–524`) | Polar transformation `(P, Δ, θ)`, conserved constant `C`, forward reduction and reverse phase reconstruction, well-defined domain boundaries `deltaCrit1`/`deltaCrit2`, `Btilde → 0` limits, boundary witnesses |
| [`Equilibrium.lean`](Papers/arxiv_2212_05644/Equilibrium.lean) | Sec. 4.2 (`\eqref{theta_1_2}`–`\eqref{equicrit}`) | Equilibrium coordinates `(Δ_j, θ_j)` and eigenvalues `eqEigSq1`/`eqEigSq2` across all nonzero couplings `Atilde ≠ 0`, necessity of `eqDisc ≥ 0`, `C¹` Fréchet derivative, trace/determinant/charpoly formulas |
| [`Bifurcation.lean`](Papers/arxiv_2212_05644/Bifurcation.lean) | Sec. 4.2 (`lines 460–553`, Fig. 7) | Initial-data discriminant, `Δ > 0 ↔ ‖q₂‖ < ‖q₁‖`, `Atilde < 0` phase counterexample, complete analytical classification of all curves and regions in Fig. 7, Lyapunov saddle instability, certified `τ = 0%, 10%, 10.0833%` witnesses |
