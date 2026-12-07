# Formalization of *Nonlocal Superposed Solutions II: Coupled Nonlinear Equations* (`arXiv:2209.06976v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *Nonlocal Superposed Solutions II: Coupled Nonlinear Equations* (`arXiv:2209.06976v1`) by Avinash Khare and Avadh Saxena. All declarations live inside `namespace Papers.arxiv_2209_06976` and every proof is verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or megatheorems.

Every formalizable PDE solution family, traveling-wave/standing-wave reduction, proportionality lift, superposition rewrite, hyperbolic limit (`k → 1⁻`), rational/breather solution, and parameter non-vacuity witness from `main.tex` (`arXiv:2209.06976v1`) is formalized in full. Compiled typographical and algebraic discrepancies in the source formulas are repaired to exact PDE/superposition consistency in the main solution modules and documented 1-to-1 with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Nonlocal Superposed Solutions II: Coupled Nonlinear Equations*
- **Author(s)**: Avinash Khare, Avadh Saxena
- **Copyright**: Copyright © 2022 Avinash Khare, Avadh Saxena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06976 (`arXiv:2209.06976v1`); arXiv nlin.PS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Conventions and Upstream Reuse

- **Elliptic modulus convention**: `TauCeti.Analysis.SpecialFunctions.JacobiElliptic` parameterizes `jacobiSn k u`, `jacobiCn k u`, `jacobiDn k u`, and `legendreK k` by the elliptic modulus `k : ℝ` with parameter `m = k ^ 2` (`0 < k ^ 2 < 1` corresponds to `0 < m < 1`). The hyperbolic limit `m → 1⁻` is formalized via `Filter.Tendsto ... (𝓝[<] (1 : ℝ))`.
- **Hyperbolic and superposition identities**: Hyperbolic functions use Mathlib's `Real.cosh`, `Real.sinh`, and `Real.tanh` (with `sech y = (cosh y)⁻¹`), together with `TauCeti.Analysis.SpecialFunctions.Hyperbolic` and `TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration`. The six elliptic and four hyperbolic superposition identities (Eqs. `(6)`–`(11)` and `(13)`–`(16)`), quarter-period shift identities (Eq. `(4.17)`), and half-quarter-period values at `legendreK k / 2` are imported from `PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod`.

## Module Map

- `Papers/arxiv_2209_06976/Defs.lean`: Coupled and uncoupled nonlocal Ablowitz–Musslimani NLS (`IsCoupledNonlocalNLS`, `IsUncoupledNonlocalNLS`, `IsStationaryNonlocalNLS`) and nonlocal mKdV (`IsCoupledNonlocalMKdV`, `IsUncoupledNonlocalMKdV`) PDE predicates (bundling global time and two-/three-times spatial differentiability with the pointwise PDEs), standing-wave/traveling-wave/parity reductions, proportionality lifts (`(3.1)`–`(3.2)`, `(4.3)`–`(4.4)`), and basic derivative helpers.
- `Papers/arxiv_2209_06976/HyperbolicCalculus.lean`: Spatial profiles (`hypInvProfile`, `hypSinhProfile`, `hypCoshProfile`, `hypCoshSinhProfile`), parity symmetries, differentiability, and second-order derivatives.
- `Papers/arxiv_2209_06976/EllipticCalculus.lean`: Differentiability and second/third derivatives for `jacobiSn`, `jacobiCn`, `jacobiDn`, reciprocal/quotient profiles (`1/dn`, `sn/dn`, `cn/dn`), rational profiles over `1 + B cn(ξ, k)²`, and complex quarter-half-period shift identities for `JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2` (`complexSn_quarterHalfShift`, `complexSn_add_sub_sub_quarterHalfShift`, `complexSn_add_add_sub_quarterHalfShift`).
- `Papers/arxiv_2209_06976/CoupledNLSHyperbolic.lean`: Section 2.1 Hyperbolic Solutions I–VII (Eqs. `(1.4)`–`(1.26)`), exact PDE verification, kink/pulse superposition rewrites (`B = sinh Δ ^ 2`), and real non-vacuity witnesses.
- `Papers/arxiv_2209_06976/CoupledNLSPeriodicA.lean`: Section 2.2 Periodic Solutions VIII–XIV (Eqs. `(2.22)`–`(2.36a)`), rational elliptic profile APIs, superposition rewrites, `k → 1⁻` hyperbolic limits (including full `Tendsto` parameter collapses `solutionsVIII_to_XI_hyperbolic_params_tendsto` and `solutionsXII_to_XIII_hyperbolic_params_tendsto` and profile limit `solutionXIV_tendsto_hyperbolicIII`), and witnesses.
- `Papers/arxiv_2209_06976/CoupledNLSPeriodicB.lean`: Section 2.2 Periodic Solutions XV–XXII (Eqs. `(2.60)`–`(2.27a)`), superposition rewrites, `k → 1⁻` hyperbolic limits for XV–XX, `m = 1` parameter and PDE ansatz obstruction theorems for XXI–XXII (`solutionXXI_hyperbolic_ansatz_not_nls`, `solutionXXII_hyperbolic_ansatz_not_nls`), and witnesses.
- `Papers/arxiv_2209_06976/CoupledMKdV.lean`: Section 3.1 Coupled Nonlocal mKdV Solutions I–VIII (Eqs. `(5.1)`–`(5.29)`), `k → 1⁻` hyperbolic limit of Solutions I–II, kink–antikink superpositions for VII–VIII, and witnesses.
- `Papers/arxiv_2209_06976/AppendixNLSBreathers.lean`: Appendix A proportionality reduction (`appendixA_proportional_lift`) and Solutions I–IV (Eqs. `(3.3)`–`(3.7)`: quarter-period `dn + √(1-m)/dn` superposition, Peregrine soliton, Akhmediev–Eleonskii–Kulagin breather, and Kuznetsov–Ma soliton).
- `Papers/arxiv_2209_06976/AppendixNLSPeriodic.lean`: Appendix A complex PT-invariant Solutions V–X (Eqs. `(3.8)`–`(3.16)` with `k → 1⁻` limits) and superposed periodic Solutions XI–XIV (Eqs. `(3.17)`–`(3.29)`), including proportional coupled lifts, real-shift superpositions, pointwise complex-shift superposition identities (`appendixASolutionXI_complexShift_superposition`, `appendixASolutionXII_complexShift_superposition`), complex-shift squared prefactor verification (`solutionXI_XII_complexShift_prefactor_sq`), and witnesses.
- `Papers/arxiv_2209_06976/AppendixMKdVPeriodic.lean`: Appendix B proportionality reduction (`appendixB_proportional_lift`) and Solutions I–X (Eqs. `(4.5)`–`(4.25)`), including coupled lifts, `k → 1⁻` limits (`I, II, III → IV` and `V → VI`), quarter-period rewrite (`(4.17)`), and witnesses.
- `Papers/arxiv_2209_06976/AppendixMKdVBions.lean`: Appendix B Solutions XI–XVI (Eqs. `(4.27)`–`(4.38)`: bion, periodic bion + `(k₁, k₂) → (0, 1⁻)` limit to bion, rational solution, `arctan`-product periodic solutions XIV and XVI, and repaired `artanh`-product periodic solution XV under Eq. `(4.35)` verbatim, with nontrivial witnesses).
- `Papers/arxiv_2209_06976/AppendixMKdVSuperposed.lean`: Appendix B Solutions XVII–XXI (Eqs. `(4.39)`–`(4.53)`: superposed periodic Solutions XVII–XX with real-shift superpositions, pointwise complex-shift superpositions `appendixBSolutionXVII_complexShift_superposition` and `appendixBSolutionXVIII_complexShift_superposition` and coefficient checks, and hyperbolic Solution XXI with kink–antikink superposition and witnesses).
- `Papers/arxiv_2209_06976/ErrataExamplesNLS.lean`: 31 compiling counterexamples on genuine PDE and special-function carriers for all compiled nonlocal NLS mathematical discrepancies (`main.tex` Eqs. `(1)`–`(2)`, Sec. 2.1, Sec. 2.2, and Appendix A).
- `Papers/arxiv_2209_06976/ErrataExamplesMKdV.lean`: 13 compiling counterexamples on genuine PDE and special-function carriers for all compiled nonlocal mKdV mathematical discrepancies (`main.tex` Sec. 3.1 and Appendix B).

## Source Notes and Benign Typographical Quirks

In addition to the mathematical discrepancies repaired and disproved in [Formalization Notes](#formalization-notes), the following minor notational or cross-reference typos appear in `main.tex` (`arXiv:2209.06976v1`) without affecting the underlying mathematical claims:

- **Unsimplified `(1 - m)` term under explicit `m = 1` limit**: Sec. 3.1 Eq. `(5.8)` (`main.tex:1145–1154`) explicitly takes `"In the limit m = 1"`, under which its residual `(1 - m) g₁₁ A²` term vanishes identically, yielding `c = β² - 6 g₁₂ B²` (`mkdvSolutionII_hyperbolic_isCoupledNonlocalMKdV`).
- **Stricter sufficient bound (`g > 1` vs. `g > 0`)**: Appendix B Eqs. `(4.8)` (`main.tex:1674`) and `(4.12)` (`main.tex:1699–1700`) write `g > 1`, whereas `g > 0` suffices (`appendixBSolutionII_isUncoupledNonlocalMKdV`, `appendixBSolutionIV_isUncoupledNonlocalMKdV`).
- **Wave speed symbol (`v` for `c`)**: Appendix B Eqs. `(4.12)` (`main.tex:1700`), `(4.25)` (`main.tex:1794`), and `(4.40)` (`main.tex:1912`) write `v` in place of the wave speed `c`.
- **Coupling symbol & equation cross-reference typos**:
  - Sec. 2.2 Eq. `(2.17)` (`main.tex:612`) prints `b₂₁` for `g₂₁`.
  - Sec. 2.1 prose cites `(2.26)` for `(1.16)` (`main.tex:448`) and `(16)` for `(14)` (`main.tex:513`); Sec. 3.1 prose cites `(7)` for `(14)` (`main.tex:1242`, `1273`).
  - Sec. 2.2 Eq. `(2.37)` (`main.tex:718`) has a stray `β²` after the `g₁₁ A²` formula.
  - Sec. 3.1 prose (`main.tex:1145`) refers to Coupled mKdV Solutions I and II as "solutions XXIII and XXIV", and Eq. `(5.27)` (`main.tex:1267, 1270`) prints doubled `= =`.
  - Appendix A prose (`main.tex:1361`) refers to Eq. `(3.2)` as "nonlocal mKdV Eq. (3.2)", and Eqs. `(3.15)` (`main.tex:1482`) and `(3.21)` (`main.tex:1542`) cite `Eq. (1)` instead of `Eq. (3.2)`.
  - Appendix B prose (`main.tex:1949–1951`) refers to Solutions "XVIII and XIX" as sharing `B = √m / (1 - √m)` and `g < 0`, whereas Eqs. `(4.40)` and `(4.43)` are Solutions XVII and XVIII (`appendixBSolutionXVII_isUncoupledNonlocalMKdV`, `appendixBSolutionXVIII_isUncoupledNonlocalMKdV`).
- **Summary & Open Problems**: Section 4 (`main.tex:1286–1332`) consists of a prose recap of the paper's solutions (noting that the "19 periodic solutions" count at `main.tex:244` combines the 15 distinct-field periodic solutions VIII–XXII of Section 2.2 with the 4 proportional superposed periodic solutions XI–XIV of Appendix A) together with open research directions.

## Verification

All Lean modules compile cleanly with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and pass scoped `lake build`, `runLinter --no-build`, and `module-system` checks.

## Formalization Notes

This document records the compiled mathematical and typographical discrepancies identified during the formalization of Avinash Khare and Avadh Saxena, *Nonlocal Superposed Solutions II: Coupled Nonlinear Equations* (`arXiv:2209.06976v1`, `main.tex`). Every item below corresponds 1-to-1 to a compiling counterexample `theorem` on the paper's genuine PDE and special-function carriers (in [`ErrataExamplesNLS.lean`](Papers/arxiv_2209_06976/ErrataExamplesNLS.lean) and [`ErrataExamplesMKdV.lean`](Papers/arxiv_2209_06976/ErrataExamplesMKdV.lean)) and a sharp repaired theorem proved under standard Lean axioms in the main formalization modules.

Throughout, `m = k ^ 2` denotes the elliptic parameter (`0 < m < 1` corresponds to `0 < k ^ 2 < 1`), and all line numbers refer to `main.tex` (`arXiv:2209.06976v1`).

---

### 1. Governing Nonlocal NLS Equations (`(1)`–`(2)` and `(3.2)`)

### 1.1 Printed Mixed Space-Time Derivative `i u_{x,t}`, `i v_{x,t}`
- **Source location**: Eqs. `(1)`–`(2)` (`main.tex:139–146`) and Eq. `(3.2)` (`main.tex:1350–1353`).
- **Printed statement**: The time-evolution terms are printed as `i u_{x,t}` and `i v_{x,t}`.
- **Repaired statement**: Standard Ablowitz–Musslimani first-order time derivatives `i u_t` and `i v_t` (matching Eq. `(1.1)` and the standing-wave reductions `(1.2)`–`(1.3)`).
- **Counterexamples**:
  - `Papers.arxiv_2209_06976.erratum_coupled_nls_mixed_deriv_counterexample` (Hyperbolic Solution III at `B = 1, β = 1, A = 1, D = 1` satisfies `∂_x ∂_t u (0, 0) = 0` and violates the printed mixed-derivative equation).
  - `Papers.arxiv_2209_06976.erratum_uncoupled_nls_mixed_deriv_counterexample` (Peregrine soliton at `g = 1` violates the printed mixed-derivative equation at `(0, 0)`).
- **Repaired definitions**: `Papers.arxiv_2209_06976.IsCoupledNonlocalNLS`, `Papers.arxiv_2209_06976.IsUncoupledNonlocalNLS`.

---

### 2. Section 2.1: Coupled Nonlocal NLS Hyperbolic Solutions

### 2.1 Hyperbolic Solution I — Coupling Coefficient in Eq. `(1.5)`
- **Source location**: Eq. `(1.5)` (`main.tex:298–303`).
- **Printed statement**: `g₁₁ A² = -2 B (2B + 1) β²`.
- **Repaired statement**: `g₁₁ A² = -2 B (B + 1) β²` (required by PDE `(1.2)` and matching `u`'s superposition prefactor `β / √(2 |g₁₁|)` in Eq. `(1.6)`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_hyp_sol_I_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.hyperbolicSolutionI_isCoupledNonlocalNLS`.

### 2.2 Hyperbolic Solution III — Superposition Prefactor of `v` in Eq. `(1.12)`
- **Source location**: Eq. `(1.12)` (`main.tex:376–384`).
- **Printed statement**: `v(x,t) = e^{i ω₂ t} (√3 tanh(Δ) β / √(2 |g₂₁|)) [sech(β x + Δ) + sech(β x - Δ)]`.
- **Repaired statement**: From Eq. `(1.11)` (`g₁₂ D² = 6 (1 + 2 B) β²`) and `B = sinh² Δ`, the prefactor of `v` is `√(3 (2 B + 1)) β / √(2 g₁₂ (B + 1))`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_hyp_sol_III_superposition_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.hyperbolicSolutionIII_superposition`.

### 2.3 Hyperbolic Solution IV — Superposition Prefactor of `u` in Eq. `(1.15)`
- **Source location**: Eq. `(1.15)` (`main.tex:413–420`).
- **Printed statement**: `u(x,t) = e^{i ω₁ t} (β / √(2 |g₁₁|)) [sech(β x - Δ) - sech(β x + Δ)]`.
- **Repaired statement**: From Eq. `(1.14)` (`(1 + B) g₁₁ A² = -2 B (1 + 4 B) β²`) and `B = sinh² Δ`, the prefactor of `u` is `√(1 + 4 B) β / √(2 (1 + B) |g₁₁|)`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_hyp_sol_IV_superposition_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.hyperbolicSolutionIV_superposition`.

### 2.4 Hyperbolic Solution VII — Sign of `g₁₂ D²` in Eq. `(1.23)`
- **Source location**: Eq. `(1.23)` (`main.tex:502–509`).
- **Printed statement**: `g₁₂ D² = -[√(8 + (2B + 1)²) - (2B + 1)] (3 A β² / 2)` (so `g₁₂ < 0`).
- **Repaired statement**: `g₁₂ D² = +[√(8 + (2B + 1)²) - (2B + 1)] (3 A β² / 2)` (so `g₁₂ > 0`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_hyp_sol_VII_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.hyperbolicSolutionVII_isCoupledNonlocalNLS`.

### 2.5 Hyperbolic Solution VII — Superposition Formula and `K₃` in Eqs. `(1.24)` and `(1.26)`
- **Source location**: Eqs. `(1.24)` and `(1.26)` (`main.tex:515–529`).
- **Printed statement**: Eq. `(1.24)` writes `u(x,t) = e^{i ω₁ t} [1 - K₁ β / (sinh(2Δ) √(2|g₁₁|))] [tanh(βx + Δ) - tanh(βx - Δ)]` (parenthesizing `1` inside the difference factor and omitting `2` in the denominator of `K₁ β / ...`), and Eq. `(1.26)` prints `K₃ = √(8 + cosh²(2Δ) - cosh(2Δ))`.
- **Repaired statement**: `u(x,t) = e^{i ω₁ t} (1 - (K₁ β / (2 sinh(2Δ) √(2|g₁₁|))) [tanh(βx + Δ) - tanh(βx - Δ)])`, with `K₃ = √(8 + cosh²(2Δ)) - cosh(2Δ)` (and `g₁₂ > 0` from repaired `(1.23)`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_hyp_sol_VII_superposition_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.hyperbolicSolutionVII_superposition`.

---

### 3. Section 2.2: Coupled Nonlocal NLS Periodic Solutions

### 3.1 Solution VIII — Swapped Coupling Indices in Eq. `(2.24)`
- **Source location**: Eq. `(2.24)` (`main.tex:562–567`).
- **Printed statement**: Uses `√(m / (2 g₂₁))` in `u` and `√(m / (2 |g₁₂|))` in `v`.
- **Repaired statement**: Uses `√(m / (2 g₁₁))` in `u` and `√(m / (2 |g₂₂|))` in `v` (from `(2.23)`, since `g₂₁ = 3 g₁₁` and `g₁₂ = 3 g₂₂`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_VIII_superposition_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionVIII_superposition`.

### 3.2 Solution IX — Misprinted Index `g₂₁ D²` in Eq. `(2.55)`
- **Source location**: Eq. `(2.55)` (`main.tex:580–584`).
- **Printed statement**: Prints `g₂₁ D² = 3 g₂₂ D² = -6 B [m - (1 - m) B] β²`, colliding with `g₂₁ A² = 6 (1 + B) β²` and leaving `g₁₂` unconstrained.
- **Repaired statement**: `g₁₂ D² = 3 g₂₂ D² = -6 B [m - (1 - m) B] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_IX_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionIX_isCoupledNonlocalNLS`.

### 3.3 Solution XI — Missing Factors and Coupling Polynomials in Eq. `(2.30)`
- **Source location**: Eq. `(2.30)` (`main.tex:638–647`).
- **Printed statement**: Omits `β²` in `g₁₁ A²`, places an extraneous factor `m` on the left-hand sides of `g₁₂ D²` and `g₂₂ D²`, and misprints the polynomials in `g₂₁ A²` and `g₂₂ D²`.
- **Repaired statement**:
  - `[m - (1 - m) B] g₁₁ A² = 2 (B + 1) [3 (1 - m) B² + 2 (1 - m) B + m] β²`,
  - `[m - (1 - m) B] g₁₂ D² = -6 B [m - 2 (1 - m) B - (1 - m) B²] β²`,
  - `[m - (1 - m) B] g₂₁ A² = 6 (B + 1) [m + (1 - m) B²] β²`,
  - `[m - (1 - m) B] g₂₂ D² = -2 B [m - 4 (1 - m) B - 3 (1 - m) B²] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XI_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXI_isCoupledNonlocalNLS`.

### 3.4 Solution XII — Omitted `β²` and Degree Typo in Eq. `(2.33a)`
- **Source location**: Eq. `(2.33a)` (`main.tex:680–687`).
- **Printed statement**: Omits `β²` on `B g₁₁ A²` and `B g₂₁ A²`, and writes `(1 - m) B` instead of `(1 - m) B²` in `B g₁₂ D²`.
- **Repaired statement**: `B g₁₁ A² = 2 (B + 1) [3 m + 4 m B - (1 - m) B²] β²`, `B g₁₂ D² = -6 [m + (1 - m) B²] β²`, and `B g₂₁ A² = 6 (B + 1) [m + 2 m B - (1 - m) B²] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XII_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXII_isCoupledNonlocalNLS`.

### 3.5 Solution XIII — Omitted `m` in `ω₁` and `B³ β²` in `g₂₂ D²` in Eq. `(2.37)`
- **Source location**: Eq. `(2.37)` (`main.tex:711–722`).
- **Printed statement**: Prints `B ω₁ = [(5m - 4) B + 6] β²` and `B g₂₂ D² = -2 [3 m² + m (9 m - 7) B + (4 - 9 m)(1 - m) B² + 3 (1 - m)²]`.
- **Repaired statement**: `B ω₁ = [(5 m - 4) B + 6 m] β²` and `B g₂₂ D² = -2 [3 m² + m (9 m - 7) B + (4 - 9 m)(1 - m) B² + 3 (1 - m)² B³] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XIII_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXIII_isCoupledNonlocalNLS`.

### 3.6 Solution XIV — Swapped `g₂₁ A² ↔ g₂₂ D²` and Polynomial Typos in Eq. `(2.34)`
- **Source location**: Eq. `(2.34)` (`main.tex:756–763`).
- **Printed statement**: Swaps `g₂₁ A²` and `g₂₂ D²`, flips signs in `g₁₁ A²` and `g₁₂ D²`, and omits `β²` in `g₁₁ A²`.
- **Repaired statement** (`m ≠ 0`):
  - `m g₁₁ A² = 2 [m² + m (5 m - 1) B - 7 m (1 - m) B² + 3 (1 - m)² B³] β²`,
  - `m g₁₂ D² = -6 B [m + (1 - m) B²] β²`,
  - `m g₂₁ A² = 6 [m² + m (3 m - 1) B - 3 m (1 - m) B² + (1 - m)² B³] β²`,
  - `m g₂₂ D² = 2 B [-3 (1 - m) B² + 2 m B - m] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XIV_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXIV_isCoupledNonlocalNLS`.

### 3.7 Solution XV — Swapped `A² ↔ D²` Labels and Coupling Typos in Eq. `(2.61)`
- **Source location**: Eq. `(2.61)` (`main.tex:788–798`).
- **Printed statement**: Swaps `g₂₂ A²` and `g₂₁ D²` and misprints the polynomials for `g₁₂ D²` and `g₂₂ D²`.
- **Repaired statement**:
  - `[m - (1 - m) B] g₁₂ D² = -6 B [m - 2 (1 - m) B - (1 - m) B²] β²`,
  - `[m - (1 - m) B] g₂₁ A² = 6 [m + 2 m B - (1 - m) B²] β²`,
  - `[m - (1 - m) B] g₂₂ D² = -2 B [m - 2 (2 - m) B - (1 - m) B²] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XV_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXV_isCoupledNonlocalNLS`.

### 3.8 Solution XVI — Coupling Polynomials and Superposition Sign in Eqs. `(2.41)`–`(2.42)`
- **Source location**: Eqs. `(2.41)` (`main.tex:832–841`) and `(2.42)` (`main.tex:845–848`).
- **Printed statement**: Misprints `g₁₂ D²`, `g₂₂ D²`, and `g₂₁ A²` in `(2.41)`, and prints `dn(β x + Δ, m) - dn(β x - Δ, m)` in `(2.42)`.
- **Repaired statement**:
  - `g₁₂ D² = 6 (B + 1) [m - 2 (1 - m) B - (1 - m) B²] β²`,
  - `g₂₂ D² = 2 (B + 1) [3 m - 2 (2 - 3 m) B - 3 (1 - m) B²] β²`,
  - `g₂₁ A² = -6 [m - (1 - m) B] [m + 2 m B - (1 - m) B²] β²`,
  - In `(2.42)`, `dn(β x - Δ, m) - dn(β x + Δ, m)`.
- **Counterexamples**: `Papers.arxiv_2209_06976.erratum_per_sol_XVI_coupling_counterexample`, `Papers.arxiv_2209_06976.erratum_per_sol_XVI_superposition_counterexample`.
- **Repaired theorems**: `Papers.arxiv_2209_06976.solutionXVI_isCoupledNonlocalNLS`, `Papers.arxiv_2209_06976.solutionXVI_superposition`.

### 3.9 Solution XVII — Coupling Polynomials for `g₁₁ A²` and `g₂₁ A²` in Eq. `(2.47)`
- **Source location**: Eq. `(2.47)` (`main.tex:867–877`).
- **Printed statement**: Misprints the polynomials for `[m - (1 - m) B] g₁₁ A²` and `[m - (1 - m) B] g₂₁ A²`.
- **Repaired statement**:
  - `[m - (1 - m) B] g₁₁ A² = 2 (B + 1) [3 m + 2 m B + (1 - m) B²] β²`,
  - `[m - (1 - m) B] g₂₁ A² = 6 (B + 1) [m + (1 - m) B²] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XVII_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXVII_isCoupledNonlocalNLS`.

### 3.10 Solution XVIII — Sign of `g₂₂ D²` in Eq. `(2.44)`
- **Source location**: Eq. `(2.44)` (`main.tex:910–920`).
- **Printed statement**: `m (1 + B) g₂₂ D² = +2 [m + 4 m B - 3 (1 - m) B²] B β²`.
- **Repaired statement**: `m (1 + B) g₂₂ D² = -2 B [m + 4 m B - 3 (1 - m) B²] β²` (with `m ≠ 0`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XVIII_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXVIII_isCoupledNonlocalNLS`.

### 3.11 Solution XXI — Missing `(1 - m)` Factor, Polynomial & Sign Typos in Eq. `(2.20)`
- **Source location**: Eq. `(2.20)` (`main.tex:1020–1028`).
- **Printed statement**: Omits `(1 - m)` on the LHS of `g₁₁ A²` and misprints the polynomials and signs in `g₁₁ A²`, `g₁₂ D²`, `g₂₁ A²`, and `g₂₂ D²`.
- **Repaired statement** (`0 < m < 1`):
  - `(1 - m) g₁₁ A² = -2 [m - (1 - m) B] [3 m / B - 4 (1 - m) - (1 - m) B] β²`,
  - `(1 - m) g₁₂ D² = 6 [m / B + (1 - m) B] β²`,
  - `(1 - m) g₂₁ A² = -6 [m - (1 - m) B] [m / B - 2 (1 - m) - (1 - m) B] β²`,
  - `(1 - m) g₂₂ D² = 2 [3 m / B - 2 (1 - m) + (1 - m) B] β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_per_sol_XXI_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionXXI_isCoupledNonlocalNLS`.

### 3.12 Solution XXII — Coupling Polynomials & Superposition Typo in Eqs. `(2.26)` and `(2.27a)`
- **Source location**: Eqs. `(2.26)` (`main.tex:1055–1064`) and `(2.27a)` (`main.tex:1073–1076`).
- **Printed statement**: Misprints `g₁₁ A²`, `g₂₁ A²`, and `g₂₂ D²` and flips the sign of `g₁₂ D²` in `(2.26)`; in `(2.27a)`, prints `cn(β x - Δ, m) - cn(β x - Δ, m)` (which vanishes identically).
- **Repaired statement**:
  - `(1 - m)(B + 1) g₁₁ A² = -2 [m - (1 - m) B] [3 m - 2 (1 - m) B + (1 - m) B²] β²`,
  - `(1 - m)(B + 1) g₁₂ D² = 6 [m - 2 (1 - m) B - (1 - m) B²] β²`,
  - `(1 - m)(B + 1) g₂₁ A² = -6 [m - (1 - m) B] [m + (1 - m) B²] β²`,
  - `(1 - m)(B + 1) g₂₂ D² = 2 [3 m - 4 (1 - m) B - (1 - m) B²] β²`,
  - In `(2.27a)`, `cn(β x - Δ, m) - cn(β x + Δ, m)`.
- **Counterexamples**: `Papers.arxiv_2209_06976.erratum_per_sol_XXII_coupling_counterexample`, `Papers.arxiv_2209_06976.erratum_per_sol_XXII_superposition_counterexample`.
- **Repaired theorems**: `Papers.arxiv_2209_06976.solutionXXII_isCoupledNonlocalNLS`, `Papers.arxiv_2209_06976.solutionXXII_superposition`.

---

### 4. Section 3.1: Coupled Nonlocal mKdV Solutions

### 4.1 Solution III — Wave Speed `c` in Eq. `(5.10)`
- **Source location**: Eq. `(5.10)` (`main.tex:1165–1167`).
- **Printed statement**: `c = (5 - 4 m) β² - 6 [g₁₂ B² + (1 - m) g₁₁ A²]` (copied from Eq. `(5.6)`).
- **Repaired statement**: `c = (5 m - 4) β² + 6 (1 - m) g₁₁ A²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_mkdv_sol_III_speed_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.mkdvSolutionIII_isCoupledNonlocalMKdV`.

### 4.2 Solution IV — Sign in Coupling Constraint Eq. `(5.14)`
- **Source location**: Eq. `(5.14)` (`main.tex:1186–1188`).
- **Printed statement**: `2 (g₂₂ - g₁₂) B² = (1 - m) β²`.
- **Repaired statement**: `2 (g₂₂ - g₁₂) B² = -(1 - m) β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_mkdv_sol_IV_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.mkdvSolutionIV_isCoupledNonlocalMKdV`.

### 4.3 Solution VI — Relative Sign in Coupling Constraint Eq. `(5.21)`
- **Source location**: Eq. `(5.21)` (`main.tex:1223–1225`).
- **Printed statement**: `2 (g₁₁ - g₂₁) A² - 2 (g₁₂ - g₂₂) B² = m β²`.
- **Repaired statement**: `2 (g₁₁ - g₂₁) A² + 2 (g₁₂ - g₂₂) B² = m β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_mkdv_sol_VI_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.mkdvSolutionVI_isCoupledNonlocalMKdV`.

### 4.4 Solution VIII — Missing Factors in Eq. `(5.27)` and Coupling Index in Eqs. `(5.28)`–`(5.29)`
- **Source location**: Eqs. `(5.27)` (`main.tex:1264–1271`) and `(5.28)`–`(5.29)` (`main.tex:1275–1283`).
- **Printed statement**: Eq. `(5.27)` writes `c - 4 β² = g₁₂ + b² g₂₂ = g₁₁ + b² g₁₂` (omitting factor `6` and printing `g₁₂ + b² g₂₂` instead of `g₂₁ + b² g₂₂`) and omits `A²` on `(g₂₁ + α² g₂₂) = -4 B (B + 1) β²`; Eqs. `(5.28)`–`(5.29)` print `√|g₁₁ + α² g₂₂|` instead of `√|g₁₁ + α² g₁₂|`.
- **Repaired statement**: `c - 4 β² = 6 (g₁₁ + b² g₁₂) = 6 (g₂₁ + b² g₂₂)`, `(g₁₁ + α² g₁₂) A² = (g₂₁ + α² g₂₂) A² = -4 B (B + 1) β²`, and prefactors in `(5.28)`–`(5.29)` use `√|g₁₁ + α² g₁₂|`.
- **Counterexamples**:
  - `Papers.arxiv_2209_06976.erratum_mkdv_sol_VIII_coupling_counterexample`,
  - `Papers.arxiv_2209_06976.erratum_mkdv_sol_VIII_superposition_counterexample`.
- **Repaired theorems**:
  - `Papers.arxiv_2209_06976.mkdvSolutionVIII_isCoupledNonlocalMKdV`,
  - `Papers.arxiv_2209_06976.mkdvSolutionVIII_superposition`.

---

### 5. Appendix A: Proportional / Uncoupled Nonlocal NLS Solutions

### 5.1 Solution I — Missing Factor of `2` in Eq. `(3.4)`
- **Source location**: Eq. `(3.4)` (`main.tex:1379–1382`).
- **Printed statement**: `g A² = β²`.
- **Repaired statement**: `g A² = 2 β²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appA_sol_I_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.solutionI_isUncoupledNonlocalNLS`.

### 5.2 Peregrine, Akhmediev, and Kuznetsov–Ma Solutions — Eqs. `(3.5)`–`(3.7)`
- **Source location**: Eqs. `(3.5)` (`main.tex:1391–1394`), `(3.6)` (`main.tex:1402–1406`), and `(3.7)` (`main.tex:1416–1420`).
- **Printed statements**:
  - Eq. `(3.5)` prints amplitude `1 / √(2 g)`.
  - Eq. `(3.6)` prints prefactor `√(a² / (2 g))` and `(b² cosh θ + i b √(2 - b²)) / (...)` (omitting `1 - √2[...]` and `sinh θ`) without explicitly stating the global smoothness range on `b`; `solutionIII_isUncoupledNonlocalNLS` and `solutionIII_isCoupledNonlocalNLS` impose the local domain guards `0 < b²` and `b² < 2` (`b = 0` creates a `0 / 0` singularity at `(0, 0)` since `√2 cosh 0 - √2 cos 0 = 0`, while `b² > 2` triggers Mathlib totalization `Real.sqrt (2 - b²) = 0`).
  - Eq. `(3.7)` prints amplitude `a / √(2 g)` and leaves `n² = 1 + m²` unsigned; `solutionIV_isUncoupledNonlocalNLS` and `solutionIV_isCoupledNonlocalNLS` impose the non-degeneracy / positive-branch guard `0 < m²` (`m ≠ 0`) and `0 < n` (`n = √(1 + m²) > 1`), which ensures `n cosh(√2 m a x) + cos(2 m n a² t) > 0` globally and avoids the singular `m = 0, n = -1` point.
- **Repaired statements**: Exact amplitudes for `i u_t + u_{xx} + g u² u*(-x,t) = 0` use `1 / √g` in `(3.5)`, `√(a² / g) e^{i a² t} [1 - √2 (b² cosh θ + i b √(2 - b²) sinh θ) / (√2 cosh θ - √(2 - b²) cos(a b x))]` in `(3.6)`, and `a / √g` in `(3.7)`.
- **Counterexamples**:
  - `Papers.arxiv_2209_06976.erratum_appA_peregrine_counterexample`,
  - `Papers.arxiv_2209_06976.erratum_appA_akhmediev_counterexample`,
  - `Papers.arxiv_2209_06976.erratum_appA_kuznetsov_counterexample`.
- **Repaired theorems**:
  - `Papers.arxiv_2209_06976.solutionII_isUncoupledNonlocalNLS`,
  - `Papers.arxiv_2209_06976.solutionIII_isUncoupledNonlocalNLS`,
  - `Papers.arxiv_2209_06976.solutionIV_isUncoupledNonlocalNLS`.

### 5.3 PT-Invariant Solutions V–X — Eqs. `(3.9)`, `(3.11)`, `(3.13)`
- **Source location**: Eqs. `(3.9)` (`main.tex:1437–1440`), `(3.11)` (`main.tex:1451–1454`), and `(3.13)` (`main.tex:1465–1468`).
- **Printed statement**: `A = β / (2 g)` (missing the square-root scaling `A² ∝ β² / g`).
- **Repaired statement**: `2 g A² = β²` (so `g > 0` and `A = ± β / √(2 g)`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appA_pt_coupling_counterexample`.
- **Repaired theorems**:
  - `Papers.arxiv_2209_06976.solutionV_isUncoupledNonlocalNLS` through
  - `Papers.arxiv_2209_06976.solutionX_isUncoupledNonlocalNLS`.

### 5.4 Solutions XI and XII — Eqs. `(3.18)`–`(3.19)` and `(3.22)`–`(3.23)`
- **Source location**: Eqs. `(3.18)`–`(3.19)` (`main.tex:1516–1535`) and `(3.22)`–`(3.23)` (`main.tex:1549–1564`).
- **Printed statements**:
  - Eqs. `(3.18)` and `(3.22)` print `|g| A² = 4 √m β² / (1 - √m)²` and `4 √m β²`, missing a factor of `2`.
  - Under the complex shift `Δ` defined by `sn(√m Δ, 1/m) = ± m^{1/4}`, Eqs. `(3.19)` and `(3.23)` print prefactors `√(m / (2 |g|)) β` and `i √(m / |g|) β`; also, no real `Δ` satisfies `B = m sn²(Δ, m) / dn²(Δ, m) = √m / (1 - √m)` for `0 < m < 1`.
- **Repaired statements**:
  - Exact PDE consistency requires `|g| A² = 8 √m β² / (1 - √m)²` in `(3.18)` and `|g| A² = 8 √m β²` in `(3.22)`.
  - At the explicit complex shift `Δ = K(k) + i K'(k) / 2` (`complexSn_quarterHalfShift`, where `sn(Δ, k) = 1 / √k` and `x ± Δ` are non-poles on `ℝ`), `appendixASolutionXI_complexShift_superposition` and `appendixASolutionXII_complexShift_superposition` prove the full pointwise identities on `JacobiElliptic.complexSn` at `B = k / (1 - k)` (under sign alignment `0 ≤ A β`) with prefactors `√(2 m / |g|) β` in `(3.19)` and `i √(2 m / |g|) β` in `(3.23)` (whose squares both equal `2 m β² / |g|`, rather than the printed `m / (2 |g|)` and `m / |g|`), while `appendixASolution{XI,XII}_superposition` prove the general real-shift `B = Real.jacobiShiftParam k Δ` superpositions.
- **Counterexamples**:
  - `Papers.arxiv_2209_06976.erratum_appA_sol_XI_coupling_counterexample`,
  - `Papers.arxiv_2209_06976.erratum_appA_sol_XII_coupling_counterexample`,
  - `Papers.arxiv_2209_06976.erratum_appA_sol_XI_XII_superposition_counterexample` (evaluates Eqs. `(3.19)` and `(3.23)` directly on `JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2` and proves no real `Δ₀` attains `B = k / (1 - k)`).
- **Repaired theorems**:
  - `Papers.arxiv_2209_06976.complexSn_quarterHalfShift`,
  - `Papers.arxiv_2209_06976.solutionXI_isUncoupledNonlocalNLS`,
  - `Papers.arxiv_2209_06976.solutionXII_isUncoupledNonlocalNLS`,
  - `Papers.arxiv_2209_06976.appendixASolutionXI_complexShift_superposition`,
  - `Papers.arxiv_2209_06976.appendixASolutionXII_complexShift_superposition`,
  - `Papers.arxiv_2209_06976.appendixASolutionXI_superposition`,
  - `Papers.arxiv_2209_06976.appendixASolutionXII_superposition`,
  - `Papers.arxiv_2209_06976.solutionXI_XII_complexShift_prefactor_sq`.

### 5.5 Solutions XIII and XIV — Eqs. `(3.25)`–`(3.26)` and `(3.28)`–`(3.29)`
- **Source location**: Eqs. `(3.25)`–`(3.26)` (`main.tex:1578–1595`) and `(3.28)`–`(3.29)` (`main.tex:1606–1621`).
- **Printed statements**:
  - `(3.25)` prints `A² = 2 (1 - √(1 - m))² β² / √(1 - m)` (omitting `|g|` on LHS and replacing `8` with `2`) and `(3.26)` prints `β √(1 / (2 |g|))`.
  - `(3.28)` prints `A² = 4 β² / √(1 - m)` (omitting `g` on LHS and replacing `8` with `4`) and `(3.29)` prints `β / √g`.
- **Repaired statements**:
  - `|g| A² = 8 (1 - √(1 - m))² β² / √(1 - m)` and superposition amplitude `√(2 / |g|) β` for Solution XIII.
  - `g A² = 8 β² / √(1 - m)` and superposition amplitude `√(2 / g) β` for Solution XIV.
- **Counterexamples**:
  - `Papers.arxiv_2209_06976.erratum_appA_sol_XIII_counterexample`,
  - `Papers.arxiv_2209_06976.erratum_appA_sol_XIV_counterexample`.
- **Repaired theorems**:
  - `Papers.arxiv_2209_06976.solutionXIII_isUncoupledNonlocalNLS`,
  - `Papers.arxiv_2209_06976.appendixASolutionXIII_superposition`,
  - `Papers.arxiv_2209_06976.solutionXIV_isUncoupledNonlocalNLS`,
  - `Papers.arxiv_2209_06976.appendixASolutionXIV_superposition`.

---

### 6. Appendix B: Proportional / Uncoupled Nonlocal mKdV Solutions

### 6.1 Solution X — Extraneous Phase Factor `e^{i ω t}` in Eq. `(4.24)`
- **Source location**: Eq. `(4.24)` (`main.tex:1785–1788`).
- **Printed statement**: `u(x,t) = e^{i ω t} (A dn[β(x - c t), m] + B √(1 - m) / dn[β(x - c t), m])`.
- **Repaired statement**: The nonlocal mKdV field `u(x,t)` is real-valued without the `e^{i ω t}` phase factor.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_X_phase_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.appendixBSolutionX_isUncoupledNonlocalMKdV`.

### 6.2 Solution XIII (Rational Solution) — Missing Exponent in Eq. `(4.31)`
- **Source location**: Eq. `(4.31)` (`main.tex:1843–1845`).
- **Printed statement**: `√g u(x,t) = c - 4 c / (4 c (x - 6 c² t)² + 1)`.
- **Repaired statement**: `√g u(x,t) = c - 4 c / (4 c² (x - 6 c² t)² + 1)`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_rational_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.appendixBSolutionXIII_isUncoupledNonlocalMKdV`.

### 6.3 Solution XIV — Sign of `α²` in Eq. `(4.33)`
- **Source location**: Eq. `(4.33)` (`main.tex:1857–1860`).
- **Printed statement**: `α² = -c / a` (which admits no real solution `α` when `a` and `c` have the same sign and still fails the PDE when `a` and `c` have opposite signs).
- **Repaired statement**: `α² = c² / a²` (matching the periodic-bion `α²` scaling up to `(1 - k₁²) a⁴ = (1 - k₂²) c⁴`), proved on the open non-singular locus `{(x, t) | cn(a x + b t, k₁) ≠ 0}`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_XIV_coupling_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.appendixBSolutionXIV_isUncoupledNonlocalMKdV`.

### 6.4 Solution XV — Inverse Trigonometric `tan⁻¹` vs. `tanh⁻¹` in Eq. `(4.34)`
- **Source location**: Eqs. `(4.34)`–`(4.35)` (`main.tex:1865–1873`).
- **Printed statement**: `u(x, t) = -(2 / √g) ∂_x tan⁻¹(α sn(a x + b t, k) sn(c x + d t, m))` under Eq. `(4.35)` (`g > 0`, `k a⁴ = m c⁴`, `α² = √(km)`, `b = a [a² (1 + k) + 3 c² (1 + m)]`, `d = c [3 a² (1 + k) + (1 + m) c²]`).
- **Repaired statement**: Replacing the printed `tan⁻¹` (`Real.arctan`) in Eq. `(4.34)` with `tanh⁻¹` (`Real.artanh`) yields a genuine nontrivial global real solution `u(x, t) = -(2 / √g) ∂_x artanh(α sn(a x + b t, k₁) sn(c x + d t, k₂))` of `IsUncoupledNonlocalMKdV g` on `ℝ²` under all of Eq. `(4.35)` verbatim (with `|α sn sn| ≤ |α| = (k₁² k₂²)^{1/4} < 1` globally for `k₁², k₂² < 1`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_XV_counterexample`.
- **Repaired theorems**: `Papers.arxiv_2209_06976.appendixBSolutionXV_isUncoupledNonlocalMKdV`, `Papers.arxiv_2209_06976.appendixBSolutionXV_exists`.

### 6.5 Solution XVI — Coupling Factor `α²` in Eq. `(4.38)`
- **Source location**: Eq. `(4.38)` (`main.tex:1884–1888`).
- **Printed statement**: `α² = m₁ m₂ / ((1 - m₁)(1 - m₂))` (written `k m / ((1 - k)(1 - m))` in the paper's `k, m` parameter notation).
- **Repaired statement**: With elliptic moduli `k₁, k₂` (`m₁ = k₁²`, `m₂ = k₂²`) and `m₁ (1 - m₁) a⁴ = m₂ (1 - m₂) c⁴`, exact PDE consistency requires `α² a² (1 - k₁²) = c² k₂²`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_XVI_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.appendixBSolutionXVI_isUncoupledNonlocalMKdV`.

### 6.6 Solution XVII (and XVIII) — Superposition Prefactor and Complex Shift in Eqs. `(4.41)`, `(4.44)`
- **Source location**: Eq. `(4.41)` (`main.tex:1917–1922`) and Eq. `(4.44)` (`main.tex:1942–1947`).
- **Printed statement**: Eq. `(4.41)` prints `u(x,t) = √(2 m / |g|) β [sn(ξ + Δ, m) - sn(ξ - Δ, m)]` with `sn(√m Δ, 1/m) = ± m^{1/4}`, and Eq. `(4.44)` prints `u(x,t) = i √(m / |g|) β [sn(ξ + Δ, m) + sn(ξ - Δ, m)]` with the same complex shift `Δ`.
- **Repaired statement**: At the explicit complex shift `Δ = K(k) + i K'(k) / 2` (`complexSn_quarterHalfShift`, where `sn(Δ, k) = 1 / √k` and `ξ ± Δ` are non-poles on `ℝ`) and `B = k / (1 - k)` (under sign alignment `0 ≤ A β`), `appendixBSolutionXVII_complexShift_superposition` proves the pointwise complex-shift identity for `(4.41)` on `JacobiElliptic.complexSn` with repaired prefactor `√(m / |g|) β` (not the printed `√(2 m / |g|) β`, whose square differs by a factor of `2` under `(4.40)`), and `appendixBSolutionXVIII_complexShift_superposition` proves **Eq. `(4.44)` verbatim as printed** (`i √(m / |g|) β [sn(ξ + Δ, m) + sn(ξ - Δ, m)]`) under `(4.43)`. Moreover, no real `Δ₀` satisfies `B = √m / (1 - √m)` for `0 < m < 1`; the general real-shift identities for `B = Real.jacobiShiftParam k Δ` are `appendixBSolutionXVII_superposition` and `appendixBSolutionXVIII_superposition`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_XVII_superposition_counterexample` (evaluates Eq. `(4.41)` directly on `JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2` and proves no real `Δ₀` attains `B = k / (1 - k)`).
- **Repaired theorems**: `Papers.arxiv_2209_06976.complexSn_quarterHalfShift`, `Papers.arxiv_2209_06976.appendixBSolutionXVII_complexShift_superposition`, `Papers.arxiv_2209_06976.appendixBSolutionXVIII_complexShift_superposition`, `Papers.arxiv_2209_06976.appendixBSolutionXVII_superposition`, `Papers.arxiv_2209_06976.appendixBSolutionXVII_complexShift_coeff`, `Papers.arxiv_2209_06976.appendixBSolutionXVIII_superposition`, `Papers.arxiv_2209_06976.appendixBSolutionXVIII_complexShift_coeff`.

### 6.7 Solution XX — Omitted `1 / √g` and Time Argument in Eq. `(4.50)`
- **Source location**: Eq. `(4.50)` (`main.tex:1994–1997`).
- **Printed statement**: `u(x,t) = β [dn(β x + K(m)/2, m) + dn(β x - K(m)/2, m)]`.
- **Repaired statement**: `u(x,t) = (β / √g) [dn(ξ + K(m)/2, m) + dn(ξ - K(m)/2, m)]` with traveling-wave variable `ξ = β (x - c t)`.
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_XX_superposition_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.appendixBSolutionXX_superposition`.

### 6.8 Solution XXI — `β²` Relation and `g`-Dependence of `c` in Eq. `(4.52)`
- **Source location**: Eq. `(4.52)` (`main.tex:2007–2010`).
- **Printed statement**: `β² = 4 (B + 1) / (B + 2)² < 1` and `c = 4 β² - 6` (which specializes to `g = -1` and misprints `β²` even for `g = -1`).
- **Repaired statement**: For general `g < 0`, `|g| A = (2 B + 1) β²`, `|g| A² = 4 B (B + 1) β²`, and `c = 4 β² + 6 g` (for `g = -1`, `β² = 4 B (B + 1) / (2 B + 1)²` and `c = 4 β² - 6`).
- **Counterexample**: `Papers.arxiv_2209_06976.erratum_appB_sol_XXI_beta_counterexample`.
- **Repaired theorem**: `Papers.arxiv_2209_06976.appendixBSolutionXXI_isUncoupledNonlocalMKdV`.
