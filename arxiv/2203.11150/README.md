# On the Growth Rates for a Three-Layer Flow in Porous Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gelu I. Pașa, *On the growth rates for a three-layer flow in porous media*
(`arXiv:2203.11150v1`, 2022-03-18).

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled LaTeX source
(`main.tex`, `arXiv:2203.11150v1`) during formalization, along with
explicit compiling Lean counterexamples and the sharp amended statements proved in
`Papers/arxiv_2203_11150/`.

### 1. Joint Boundary-Limit Assumption in Proposition 2 (Eqs. (24)–(26))

- **Source location**: `main.tex`, Section 3, Proposition 2, lines
  467–546 (specifically lines 512–524, Eqs. (22), (23), and (24),
  with the typographical print `F(b) = 1, F(b) = -1` on line 516 for `F(b) = 1, F(a) = -1`; see also
  Proposition 1, lines 376–381, where `E_b(k)/σ(k)` is printed in both limits).
- **Note**: Combining the contrapositive implications Eq. (22)
  (`F(b) ≠ 1 ⇒ lim_{k→∞} E_b(k)/σ(k) ≠ μ + μ_R`) and Eq. (23)
  (`F(a) ≠ -1 ⇒ lim_{k→∞} E_a(k)/σ(k) ≠ μ_L + μ`) with the two dispersion-quadratic branches
  Eq. (19) (`lim_{k→∞} E_b(k)/σ(k) = μ_R + μ`) and Eq. (20)
  (`lim_{k→∞} E_a(k)/σ(k) = μ_L + μ`) yields the disjunction `F(b) = 1 ∨ F(a) = -1` for a given
  growth-rate branch `σ(k)`, rather than the conjunction `F(b) = 1 ∧ F(a) = -1`. Along the branch
  Eq. (19), `F(k, b) → 1` while `F(k, a) → (μ_L - (μ_R + μ) T(a)/T(b)) / μ`, which equals `-1`
  if and only if `T(b)/T(a) = (μ + μ_R)/(μ_L + μ)` already holds.
- **Lean counterexample**: `Papers.arxiv_2203_11150.erratum1_prop2_counterexample` in
  `Papers/arxiv_2203_11150/Counterexamples.lean` instantiates the admissible physical parameters
  `(μ_L, μ, μ_R, T(a), T(b), U, a, b) = (1, 2, 3, 1, 2, 1, -1, 0)` and constructs explicit
  wavenumber-dependent `(A(k), B(k)) ≠ (0, 0)` and `σ(k) ≠ 0` satisfying Eqs. (14), (15),
  (21), and (12) for all sufficiently large `k`, with `F(k, b) → 1` and
  `F(k, a) → -3/4 ≠ -1`, while `T(b)/T(a) = 2 ≠ 5/3 = (μ + μ_R)/(μ_L + μ)`.
- **Amended statements**:
  - `proposition1_asymptotic_dichotomy` and `proposition1_exists_both_branches` (`Dispersion.lean`)
    separate the two quadratic branches Eqs. (19) and (20).
  - `proposition2_boundary_limit_disjunction` (`Compatibility.lean`) proves `F(b) = 1 ∨ F(a) = -1`
    unconditionally for any continuous dispersion-root branch satisfying Eq. (21).
  - `proposition2_surfaceTensionRatio` (`Compatibility.lean`) proves Eq. (24) under the explicit
    joint limit hypothesis `F(b) = 1` and `F(a) = -1`, and `proposition2_viscosityBounds_of_lt`
    makes explicit the regime `T(a) < T(b)` required for Eq. (26) (contrasted with
    `proposition2_contradiction_of_gt` for `T(b) < T(a)` and `proposition2_impossible_of_eq` for
    `T(b) = T(a)`).

### 2. Numerator Factor Between Eqs. (7)–(8) and Eq. (10)

- **Source location**: `main.tex`, Section 3, lines 239–269
  (Eqs. (7), (8), and (10)) and lines 309–323.
- **Note**: Solving the interfacial boundary conditions Eq. (7)
  (`f_x(a) = [-E_a(k)/σ + μ_L k / μ] f(a)`) and Eq. (8)
  (`f_x(b) = [E_b(k)/σ - μ_R k / μ] f(b)`) for `σ` yields
  `σ(k) = μ E_b(k) f(b) / (μ f_x^-(b) + μ_R k f(b)) = μ E_a(k) f(a) / (μ_L k f(a) - μ f_x^+(a))`
  with numerator factor `μ`, whereas Eq. (10) prints `k` in place of `μ` in both
  numerators (corresponding to rescaling `σ` by `k/μ`, which leaves the ratio
  `E_b(k)/E_a(k)` in Eq. (12) and all high-wavenumber limits invariant).
- **Lean counterexample**: `Papers.arxiv_2203_11150.erratum2_comp_normalization_counterexample` in
  `Papers/arxiv_2203_11150/Counterexamples.lean` exhibits admissible parameters with `μ = 2` at
  `k = 1`, `σ = 1` satisfying Eqs. (7) and (8) (`DirectBoundaryCompatibility`)
  while violating Eq. (10) (`CompatibilityCond`).
- **Amended statements**: `directBoundaryCompatibility_iff_boundaryEqs` (`Model.lean`) proves
  the exact equivalence with Eqs. (7)–(8), and
  `compatibilityCond_expAmplitude_iff_ratioCompatibility` (`Model.lean`) proves the equivalence of
  Eq. (10) with Eqs. (12)–(13).

## Source & Attribution

- **Title**: *On the growth rates for a three-layer flow in porous media*
- **Author(s)**: Gelu I. Pașa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.11150 (`arXiv:2203.11150v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2203_11150/` are proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, and no
unproven conjecture hypotheses:

- **Three-layer Hele-Shaw stability model and ODE classification (`Model.lean`)**:
  physical parameter admissibility (`0 < μ_L < μ < μ_R`, `T(a), T(b) > 0`, `a < b ≤ 0`),
  interfacial coefficients `E_a(k)`, `E_b(k)`, `q(k)`, `s(k)`, continuous far-field exponential
  extension `outerAmplitude` and its `x → ±∞` decay, complete `C^2` general solution
  classification `f(x) = A e^{k x} + B e^{-k x}` for `f_{xx} - k^2 f = 0` on `(a, b)`, uniform
  boundedness on `[a, b]`, and algebraic equivalence between Eq. (10) and the ratio
  compatibility condition Eqs. (12)–(13).
- **Dispersion determinant and high-wavenumber asymptotics (`Dispersion.lean`)**:
  equivalence between nontrivial solutions `(A, B) ≠ (0, 0)` of the homogeneous linear system
  Eq. (14) and vanishing of the dispersion determinant Eq. (15), automatic satisfaction of
  Eq. (21) and Eq. (12) by nontrivial solutions of Eq. (14), quadratic dispersion
  reduction Eqs. (16)–(17), high-wavenumber exponential damping `e^{2 k (a - b)} k^n → 0`,
  the branch-wise asymptotic dichotomy of Proposition 1 (Eqs. (19) and (20)), and
  unconditional construction of both distinct quadratic root branches.
- **Boundary-ratio compatibility, viscosity constraints, and constant-coefficient obstruction
  (`Compatibility.lean`)**:
  contrapositive boundary-limit implications Eqs. (22)–(23), the sharp disjunctive
  boundary limit `F(b) = 1 ∨ F(a) = -1`, the surface-tension ratio relation
  `T(b)/T(a) = (μ + μ_R)/(μ_L + μ)` (Eq. (24)) under joint boundary limits `F(b) = 1` and
  `F(a) = -1`, the algebraic viscosity equivalence Eq. (25), the viscosity ordering
  `0 < μ_L < μ < μ_R` for `T(a) < T(b)` (Eq. (26)), the impossibility of Eq. (24) when
  `T(b) ≤ T(a)`, and the Remark 1 obstruction for wavenumber-independent coefficients `(A, B)`
  for all `a < b ≤ 0`.
- **Intended-domain witnesses and formalization notes counterexamples (`Counterexamples.lean`)**:
  concrete non-degenerate parameter witnesses for Propositions 1 and 2 and compiling Lean
  counterexamples for the two statement discrepancies in `## Formalization Notes`.

Physical derivation of Darcy's law by gap-averaging the three-dimensional Stokes equations in
Section 2 and external numerical results cited from earlier fluid-mechanics literature lie outside
formal theorem scope.

## Module Organization

- `Papers/arxiv_2203_11150/Model.lean`: physical admissibility, interfacial coefficients, far-field
  extension, ODE classification, and boundary compatibility equivalences.
- `Papers/arxiv_2203_11150/Dispersion.lean`: linear system Eq. (14), dispersion determinant
  Eq. (15), quadratic reduction Eqs. (16)–(17), and Proposition 1 asymptotics.
- `Papers/arxiv_2203_11150/Compatibility.lean`: Proposition 2 boundary-ratio limits, viscosity
  identities/inequalities, and Remark 1 constant-coefficient obstruction.
- `Papers/arxiv_2203_11150/Counterexamples.lean`: intended-domain non-vacuity witnesses and
  compiling counterexamples for `## Formalization Notes`.

## Source Correspondence

| Source location (`main.tex`) | Lean declarations |
|:--- |:--- |
| Section 2 (Eqs. (1)–(3), lines 122–170) | `AdmissibleLayerParams` (`Model.lean`) |
| Section 3 (Eqs. (4), (5), (6)–(9), (11), lines 181–290) | `outerAmplitude`, `Ea`, `Eb`, `qCoeff`, `sCoeff`, `expAmplitude`, `existsUnique_expAmplitude_of_ode`, `isBounded_expAmplitude_Icc` (`Model.lean`) |
| Section 3 (Eqs. (10), (12), (13), lines 259–305) | `ratioF`, `DirectBoundaryCompatibility`, `CompatibilityCond`, `RatioCompatibility`, `compatibilityCond_expAmplitude_iff_ratioCompatibility` (`Model.lean`) |
| Section 3 (Eqs. (14), (15), lines 333–369) | `coeffC`, `coeffD`, `coeffG`, `coeffH`, `LinearSystemF3A`, `charDet`, `exists_nontrivial_linearSystemF3A_iff_charDet`, `linearSystemF3A_implies_ratioCompatibility` (`Dispersion.lean`) |
| Section 3 Proposition 1 (Eqs. (16)–(20), lines 372–462) | `dispQuadA`, `dispQuadB`, `dispQuadC`, `dispDiscr`, `charDet_eq_zero_iff_dispQuad`, `proposition1_asymptotic_min`, `proposition1_asymptotic_dichotomy`, `proposition1_exists_both_branches` (`Dispersion.lean`) |
| Section 3 Proposition 2 (Eqs. (21)–(26), lines 467–547) | `proposition2_R9A`, `proposition2_R9B`, `proposition2_boundary_limit_disjunction`, `proposition2_surfaceTensionRatio`, `proposition2_viscosityFormula_iff`, `proposition2_viscosityBounds_of_lt`, `proposition2_contradiction_of_gt`, `proposition2_impossible_of_eq` (`Compatibility.lean`) |
| Section 3 Remark 1 (lines 552–584) | `tendsto_ratioF_of_ne_zero`, `remark1_constant_coeffs_incompatible` (`Compatibility.lean`) |
