# Robust Controllers for a Flexible Satellite Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Robust Controllers for a Flexible Satellite Model* (`arXiv:2204.03292v2`,
compiled source `GovHum22-updated.tex`).

## Source & Attribution

- **Title**: *Robust Controllers for a Flexible Satellite Model*
- **Author(s)**: Thavamani Govindaraj, Jukka-Pekka Humaloja, Lassi Paunonen
- **Copyright**: Copyright © 2022 Thavamani Govindaraj, Jukka-Pekka Humaloja, Lassi Paunonen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03292 (`arXiv:2204.03292v2`); DOI: https://doi.org/10.3934/mcrf.2023007; *Mathematical Control and Related Fields*, published online, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: Every formalized definition, lemma, theorem, and corollary across
  `Papers.arxiv_2204_03292` and `PaperLib.Analysis.OperatorSemigroup.BoundaryControl` is proved
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero conjecture assumptions. All mathematical definitions, remarks, lemmas, and
  theorems in Sections 2, 3, 4.1, 4.2, and the analytical setup of Section 4.3 are formalized in
  Lean 4:
  - **Section 2**: Euler–Bernoulli beam boundary control and observation systems `(A_l, B_l, C_l)`,
    `(A_r, B_r, C_r)`, `(A_b, B_b, C_b)`, rigid body `(A_c, B_c, C_c)`, impedance passivity of the
    combined beams (Lemma 2.4) and coupled PDE–ODE satellite model (Remark 2.6), and generation of a
    `C₀`-semigroup of contractions `T(t)`.
  - **Section 3**: Exponential stability of the clamped beam semigroups (Lemma 3.2), explicit
    Schur-complement formula for `(iω - A)⁻¹` (Lemma 3.3 and Remark 3.4), transfer growth bound
    `‖P_b(iω)‖ ≤ M (|ω| + 1)` (Lemma 3.5), resolvent/observation bounds
    `‖R(iω, A_{b_{-1}}) B_b‖ ≤ C' √(|ω| + 1)` and `‖C_b R(iω, A_b)‖ ≤ C'' √(|ω| + 1)`
    (Lemmas 3.6–3.7), high-frequency uniform invertibility of `I + P_b(iω) P_c(iω)` (Lemma 3.8),
    and uniform exponential stability of the satellite semigroup `T(t)` (Theorem 3.1).
  - **Section 4**: Multi-harmonic reference and disturbance signals, the Robust Output Regulation
    Problem (`SolvesRobustOutputRegulation`, quantifying over all exponentially stabilizing Hilbert
    plant perturbations, hence covering RORP condition (c) even without restricting perturbations to
    preserve passivity), nonsingularity of `P(iω) = C_c S(iω) B_c` along `iℝ` (Lemma 4.2), the
    passive internal-model controller for general `c₁, c₂ > 0` and its transfer-function realization
    matching `\eqref{minrea}` at `c₁ = √2` (Theorem 4.3), the infinite-dimensional observer-based
    internal-model controller with real skew-adjoint block-diagonal internal model `obsG1` (whose
    complexification is unitarily equivalent to `diag(iω_{-q} I_Y, ..., iω_q I_Y)`) and constructive
    gain `K₁ = -B₁^*` (Theorem 4.4), closed-loop bounded perturbation margins `‖Δ‖ < α₁ / M_e`
    (Section 4.2), and concrete Section 4.3 simulation parameters, nonzero domain-admissible initial
    state `x₀`, signals, and exponential regulation proofs for both controllers.
- **Numerical simulations (Section 4.3)**: Section 4.3's MATLAB Legendre spectral Galerkin
  approximations (`N = 10`) and empirical numerical plots (Figures 4–10) are numerical experiments
  rather than mathematical theorems and are not formalized.

## Module Structure

- `PaperLib/Analysis/OperatorSemigroup/BoundaryControl.lean`: paper-independent real Hilbert
  Gearhart–Prüss criterion, abstract boundary control nodes, extrapolation control operators,
  complexified elliptic transfer maps, and impedance passivity.
- `Papers/arxiv_2204_03292.lean`: umbrella entry module re-exporting all 13 paper modules.
- `Papers/arxiv_2204_03292/Defs.lean`: standing constants `SatelliteConstants`, simulation constants
  `simSatelliteConstants`, input/output/disturbance spaces, and center rigid-body system.
- `Papers/arxiv_2204_03292/BeamSpaces.lean`: energy beam `L²` spaces, `H²` regularity spaces,
  boundary trace functionals, Green's identities, and left/right reflection symmetry.
- `Papers/arxiv_2204_03292/BeamOperators.lean`: right Euler–Bernoulli beam operators and clamped
  semigroup `T_r(t)`.
- `Papers/arxiv_2204_03292/BeamCombined.lean`: left and combined two-panel beam operators and
  clamped semigroups `T_l(t)`, `T_b(t)`.
- `Papers/arxiv_2204_03292/FrequencyAsymptotics.lean`: boundary-value transfer function `P_b(iω)`
  along `iℝ` and high-frequency asymptotic bounds on `(I + P_b(iω) P_c(iω))⁻¹`.
- `Papers/arxiv_2204_03292/SatelliteSystem.lean`: beam and rigid-body impedance passivity
  (Lemma 2.4), extrapolation control operators (Remark 2.5), and the coupled satellite contraction
  semigroup `T(t)` (Remark 2.6).
- `Papers/arxiv_2204_03292/BeamObservability.lean`: exponential stability of `T_r(t)`, `T_l(t)`, and
  `T_b(t)` and uniform boundedness of `R(iω, A_b)` on `iℝ` (Lemma 3.2).
- `Papers/arxiv_2204_03292/BeamResolventBounds.lean`: BVP-to-BCS transfer bridge and linear
  frequency growth of `‖P_b(iω)‖` with nonsingular `P_b(0)` (Lemma 3.5).
- `Papers/arxiv_2204_03292/BeamSensitivityBounds.lean`: `O(√(|ω| + 1))` input/output resolvent
  bounds and high-frequency sensitivity bound for `(I + P_b(iω) P_c(iω))⁻¹` (Lemmas 3.6–3.8).
- `Papers/arxiv_2204_03292/SatelliteStability.lean`: coupled resolvent formula `R(iω, A)` (Lemma
  3.3 and Remark 3.4), exponential stability of `T(t)` (Theorem 3.1), and nonsingularity of `P(iω)`
  (Lemma 4.2).
- `Papers/arxiv_2204_03292/InternalModel.lean`: exogenous multi-harmonic signals, closed-loop
  semigroup, Robust Output Regulation Problem, abstract passive controller, and bounded-perturbation
  margins.
- `Papers/arxiv_2204_03292/ObserverController.lean`: observer-based internal-model controller,
  Sylvester equation `G₁ H = H A + G₂ C`, stabilizing gain `K₁ = -B₁^*`, and closed-loop stability.
- `Papers/arxiv_2204_03292/Controllers.lean`: passive and observer-based satellite controllers
  (Theorems 4.3–4.4), Section 4.2 perturbation margins, and Section 4.3 simulation instantiation.

## Formalization Notes

None.

## Verification

Verified under Lean `v4.36.0` (`Mathlib` and `TauCeti`) across
`PaperLib.Analysis.OperatorSemigroup.BoundaryControl` and `'Papers.arxiv_2204_03292'` with
zero `sorry`s, zero linter warnings, and standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
