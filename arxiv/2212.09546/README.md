# Formalization of `arXiv:2212.09546v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 (`v4.36.0`, `module` system) formalization of
Giannis Polychrou, *Solutions of the Sinh-Gordon and sine-Gordon equations and applications*,
`arXiv:2212.09546v1` (Section 1–4; `main.tex`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live strictly
inside `namespace Papers.arxiv_2212_09546`.

## Formalization Notes

Mathematical discrepancies identified during Lean 4 formalization of Giannis Polychrou,
*Solutions of the Sinh-Gordon and sine-Gordon equations and applications*, `arXiv:2212.09546v1`
(`main.tex`), together with Lean counterexamples and adjusted formulations
inside `namespace Papers.arxiv_2212_09546`:

1. **Section 1, Eq. (2) parameter `l = -2` (`main.tex:65–69`)**:
   - Line 66 writes `\Delta \theta = -l \sin(2 \theta)` and line 69 sets `k = 2` and `l = -2`,
     which gives `\Delta \theta = +2 \sin(2 \theta)`. However, every downstream sine-Gordon
     Bäcklund computation in Sections 2 and 4 uses `l = 2`, i.e., `\Delta \theta = -2 \sin(2 \theta)`
     (explicitly written in Eq. (46), `main.tex:434`).
   - Disproof: `Papers.arxiv_2212_09546.not_isSineGordonSolOn_neg_two_ex2Theta`
     (`SineGordonProductExamples.lean`) proves `¬ IsSineGordonSolOn (-2) ex2Domain ex2Theta` (while
     `isSineGordonSolOn_ex2Theta` proves `IsSineGordonSolOn 2 ex2Domain ex2Theta`).

2. **Section 2, Proposition 3 (`main.tex:166–180`)**:
   - The proposition states that `u = R + i S` defined by integrals `I₁`–`I₄` is a harmonic map
     corresponding to `w` whenever `w` solves sinh-Gordon and `θ` solves sine-Gordon, without
     repeating the Bäcklund coupling (Eqs. (6)–(7)) or requiring `S(0, 0) > 0`.
   - Disproof: `Papers.arxiv_2212_09546.not_correspondsToSinhGordonOn_backlundHarmonicMap_without_backlund`
     (`Preliminaries.lean`) constructs genuine uncoupled solutions `w(z) = 2 artanh(e^{-2 (z.re + 1)})`
     of sinh-Gordon and `θ(z) = 0` of sine-Gordon on `openComplexRect (Ioi (-1 / 2)) univ` where
     `backlundHarmonicMap` fails to correspond to `w` (tested at `z = I`).
   - Repair: `Papers.arxiv_2212_09546.backlundHarmonicMap_corresponds_and_isIsothermalHarmonicMapOn`
     establishes correspondence and harmonicity into the Poincaré upper half-plane under
     `IsSinhSineBacklundPairOn` and `0 < S₀`.

3. **Section 4, Proposition 8 (Eq. (35), `main.tex:345–384`)**:
   - Line 375 writes `w_x = sin θ (H'(y)/H(y) - 2 sinh w)` (sign typo `+K` instead of `-K`,
     since `∂_y θ = -K sin θ` from `tan(θ/2) = F(x) / H(y)`), and Eq. (35) (`main.tex:348–351`)
     displays numerator `2 - K tan(Y) + √(K² + 4) tanh(...)` instead of
     `-√(K² + 4) tan(Y) + (-K + 2 tan(Y)) tanh(...)`. At `X = 0` (`x = 0`), the printed formula
     gives `(2 - K tan Y) / √(K² + 4) ≠ -tan Y = tanh(w(0, y) / 2)`.
   - Disproof: `Papers.arxiv_2212_09546.not_eq_printed_sinhGordon1_of_backlund`
     (`SineGordonProduct.lean`) exhibits an explicit Bäcklund pair satisfying all standing
     hypotheses (`F'(0) = 0`, `w(0, 0) = 0`, `K ≠ 0`) that violates printed Eq. (35).
   - Repair: `Papers.arxiv_2212_09546.tanh_half_eq_sharp_of_backlund` and
     `Papers.arxiv_2212_09546.isSinhSineBacklundPairOn_product_ansatz_sharp` prove the exact
     sharp formula `sinhGordonProductTanhHalfSharp`.

4. **Section 4, Example 9 (`main.tex:386–396`)**:
   - `F = G = 1` gives `θ = +π / 2`, whose Bäcklund partner on `{z.re > 0}` is
     `w₊(z) = 2 artanh(e^{-2x})`, whereas Eq. (39) prints `w₋(z) = 2 artanh(e^{2x})`,
     which is real on `{z.re < 0}` and pairs with `-π / 2` rather than `+π / 2`.
   - Disproof & repair: `Papers.arxiv_2212_09546.not_isSinhSineBacklundPairOn_ex1_neg_pi_div_two`
     disproves `(ex1SinhGordonSolNeg, +π / 2)` on `{z.re < 0}`, while
     `isSinhSineBacklundPairOn_ex1_pos` and `isSinhSineBacklundPairOn_ex1_neg` verify both signed
     branches, and `isIsothermalHarmonicMapOn_ex1HarmonicMap` verifies the Li–Tam upper-half-plane
     map on `{z.re > 0}`.

5. **Section 4, Corollary 12 (Eqs. (53)–(54), `main.tex:496–504`)**:
   - From Proposition 11's `16 + 4 c₄ = c₆ - c₅` with `c₅ = 16 γ²` and `c₆ = 16 δ²`, one obtains
     `c₄ = 4 (δ² - γ² - 1)` (the text prints `4 (γ² - δ² - 1)`), and Eqs. (53)–(54)
     print `+4 (1 + δ² - γ²) c² + 4 γ²` and `+4 (1 + γ² - δ²) d² + 4 δ²` instead of
     `-4 (1 + γ² - δ²) c² + 16 γ²` and `-4 (1 + δ² - γ²) d² + 16 δ²`.
   - Disproof & repair: `Papers.arxiv_2212_09546.not_eq_printed_ceq_of_initial_conditions` and
     `Papers.arxiv_2212_09546.sineGordon_tanh_ansatz_initial_conditions` (`SineGordonTanh.lean`).

6. **Section 4, Proposition 13 (Eq. (55), `main.tex:509–546`)**:
   - The trigonometric `tan` formula in Eq. (55) solves the separated Riccati ODE along `y`
     only in the subcritical regime `|c(x)| < 2` (away from tangent poles). In the supercritical
     regime `|c(x)| > 2`, integration yields hyperbolic `tanh` instead of `tan`.
   - Disproof & repair: `Papers.arxiv_2212_09546.not_eq_printed_Sol3_of_supercritical` exhibits a
     full 2D supercritical `(w, θ)` Bäcklund-pair witness (`c(0) = 5 > 2`, `w(0, 0) = 0`,
     `d(0) = 0`) violating printed Eq. (55), while
     `isSinhSineBacklundPairOn_tanh_ansatz_subcritical` and
     `isSinhSineBacklundPairOn_tanh_ansatz_supercritical` prove both sharp branches.

7. **Section 4, Example 14 (`main.tex:548–612`)**:
   - Line 549 prints `γ = δ = 1`, whereas `c(x) = √2 tanh(√2 x)` and `d(y) = -√2 tanh(√2 y)`
     correspond to `γ = δ = 1 / 2` (`c'(0) = 2`, `ex4_cor2_parameters` in
     `SineGordonTanhExample.lean`).
   - Line 562 prints `S(0, 0) = 1 / 2`, whereas Eqs. (57)–(58) (`main.tex:600–609`) satisfy
     `S(0, 0) = 1` (`ex4S_zero`), matching `backlundHarmonicS` and `backlundHarmonicR` with
     `S₀ = 1` (`ex4S_eq_backlundHarmonicS`, `ex4R_eq_backlundHarmonicR`).
   - Line 576 prints `x` instead of dummy variable `t` in the integrand of `I₃(x)`, and line 586
     prints the factor `(2 g² + 2) / f²` in `I₄` instead of `e^{2 I₁(x)} = e^{2 x} f² / (2 g² + 2)`
     multiplied by `√2 (2 g² + 2) / f` from `sinh w`, while the evaluated expressions
     (`main.tex:581–582, 591–597`) match `backlundIntegralI3_ex4_eq` and `backlundIntegralI4_ex4_eq`.
   - Line 611 states that `u` maps into the upper half-plane globally; `ex4Map` maps `ex4Domain`
     into `poincareUpperHalfPlaneSet` (`mapsTo_ex4Map_poincareUpperHalfPlaneSet`) and fails on
     `ℂ` (`not_mapsTo_ex4Map_poincareUpperHalfPlaneSet_univ`), and is harmonic corresponding to `w`
     on `{z ∈ ex4Domain | z.im ≠ 0}` (`isIsothermalHarmonicMapOn_ex4Map`).

## Source & Attribution

- **Title**: *Solutions of the Sinh-Gordon and Sine-Gordon equations and applications*
- **Author(s)**: Giannis Polychrou
- **Copyright**: Copyright © 2022 Giannis Polychrou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09546 (`arXiv:2212.09546v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2212_09546.lean` | Umbrella export | Public re-export of all `Papers.arxiv_2212_09546` modules |
| `Papers/arxiv_2212_09546/Defs.lean` | Section 1–2 | Complex–Euclidean Laplacian transport, `partialX`/`partialY`, `planarWirtingerDeriv`/`Bar`, `IsSinhGordonSolOn`, `IsSineGordonSolOn`, `IsSinhSineBacklundPairOn`, Bäcklund integrability |
| `Papers/arxiv_2212_09546/IsothermalDefs.lean` | Section 2 | Isothermal tension field, `IsIsothermalHarmonicMapOn`, `isothermalHopfDiff`, `CorrespondsToSinhGordonOn`, `SolvesCharacteristicPDEOn`, `poincareUpperHalfPlaneMetric` (curvature `-1`), `orthogonalCurvature2D` |
| `Papers/arxiv_2212_09546/Preliminaries.lean` | Section 2 | Characteristic PDE equivalence (Prop. 2), Bäcklund integral harmonic map `backlundHarmonicMap` (Prop. 3), and coupling counterexample |
| `Papers/arxiv_2212_09546/SinhGordonTan.lean` | Section 3 | Tangent ansatz ODEs (Thm. 4, Cor. 5), special solution Eq. (23), Example 6 harmonic map and curvature `-1` target metric |
| `Papers/arxiv_2212_09546/SineGordonProduct.lean` | Section 4 (Part 1) | Product ansatz ODEs (Prop. 7), Bäcklund integration sharp formula and counterexample (Prop. 8) |
| `Papers/arxiv_2212_09546/SineGordonProductExamples.lean` | Section 4 (Ex. 9–10) | Example 9 one-soliton Li–Tam map and sign disproof, Example 10 rational-trigonometric map and curvature `-1` metric, Eq. (2) `l = -2` disproof |
| `Papers/arxiv_2212_09546/SineGordonTanh.lean` | Section 4 (Part 2) | Hyperbolic-tangent ansatz ODEs (Prop. 11), Corollary 12 adjusted formulation and counterexample, Proposition 13 subcritical/supercritical integration and 2D supercritical counterexample |
| `Papers/arxiv_2212_09546/SineGordonTanhExample.lean` | Section 4 (Ex. 14) | Example 14 Bäcklund pair, closed-form integrals `backlundIntegralI1`–`backlundIntegralI4`, harmonic map into Poincaré upper half-plane, parameter/normalization clarifications |

## Scope

- The entire `main.tex` paper (`arXiv:2212.09546v1`, Sections 1–4; zero
  figures in the source) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses.
- All compiled mathematical claims are proved either directly as stated or, where the source
  preprint contains sign, factor, or missing-coupling typos, accompanied by explicit disproof
  counterexamples and proved adjusted formulations documented in `## Formalization Notes`.
- Domain/regularity assumptions implicit in the classical PDE exposition (convex open product
  domains, nonvanishing derivatives/denominators, Bäcklund coupling in Proposition 3, nondegenerate
  pullback metrics) are stated explicitly on the corresponding Lean theorems.
