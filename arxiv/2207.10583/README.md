# Correlated Boolean Operators for Uncertainty Logic (`arXiv:2207.10583`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Enrique Miralles-Dolz, Ander Gray, Edoardo Patelli, and Scott Ferson,
*"Correlated Boolean Operators for Uncertainty Logic"* (`arXiv:2207.10583`, IPMU 2022, DOI
`10.1007/978-3-031-08971-8_64`), built on `Mathlib`, `TauCeti`, and `PaperLib` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
megatheorems, and zero open-conjecture assumptions. All declarations reside in
`namespace Papers.arxiv_2207_10583`.

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source
(`samplepaper.tex`, `arXiv:2207.10583`, IPMU 2022 DOI
`10.1007/978-3-031-08971-8_64`) and the formal mathematical development in `Papers/arxiv_2207_10583/`.
Each discrepancy is **repairable**: the literal formula in the source is disproved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the amended formula is proved with
all downstream theorems intact.

### 1. Partial Derivative in the Clamped Regimes (`samplepaper.tex:204-210`, Section 2)

- **Source statement**: In Section 2 (`samplepaper.tex:204-210`), the partial derivative of the
  clamped conjunction operator `C_ρ(u, v)` with respect to `u` is displayed as
  - `0` when `ρ_{uv} ≤ \underline{ρ}_{uv}`,
  - `1` when `ρ_{uv} ≥ \overline{ρ}_{uv}`,
  - `v + ρ * (v(1-u)(1-v) - u v(1-v)) / (2 √(u v(1-u)(1-v)))` otherwise.
- **Note**:
  1. In the lower clamped region `ρ ≤ \underline{ρ}_{uv}`, `C_ρ(u, v) = W(u, v) = max(u + v - 1, 0)`,
     whose `u`-partial derivative is `1_{u + v > 1}` (namely `1` when `u + v > 1`, not `0`).
  2. In the upper clamped region `ρ ≥ \overline{ρ}_{uv}`, `C_ρ(u, v) = M(u, v) = min(u, v)`,
     whose `u`-partial derivative is `1_{u < v}` (namely `0` when `u > v`, not `1`).
  3. Because of these branch values, `v ↦ ∂C_ρ(u, v)/∂u` as displayed in the paper fails to be
     nondecreasing in `v` (contrary to the Durante–Jaworski monotonicity criterion in the surrounding
     paragraph). (The condition variables also print `ρ_{uv}` in place of `ρ`.)
- **Lean 4 counterexample and amended statement** (`Papers/arxiv_2207_10583/CopulaProperty.lean`):
  - `Papers.arxiv_2207_10583.paperPartialDeriv_discrepancy` proves under standard Lean axioms
    that:
    - at `(ρ, u, v) = (-9/10, 4/5, 4/5)` (`ρ < corrLower u v = -1/4`), `corrAnd` has exact
      `u`-derivative `1` while `paperPartialDeriv` returns `0`;
    - at `(ρ, u, v) = (9/10, 4/5, 1/5)` (`corrUpper u v = 1/4 < ρ`), `corrAnd` has exact
      `u`-derivative `0` while `paperPartialDeriv` returns `1`;
    - `paperPartialDeriv (9/10) (4/5) (4/5) < paperPartialDeriv (9/10) (4/5) (1/5)`,
      refuting monotonicity in `v`.
  - The repaired derivative `corrPartialDeriv` is proved exact away from clamping and diagonal
    boundaries in `corrAnd_hasDerivAt_left`, monotone in `v` in `corrPartialDeriv_mono`, and
    leads to full 2-increasingness (`corrAnd_rectVol_nonneg`) and the bundled `ProbabilityTheory.Copula`
    family `corrCopula`.

### 2. Copula-Coupled P-Box Convolution Endpoint Swap (`samplepaper.tex:331-334`, Section 4, Eqs. 7–8)

- **Source statement**: Under standard p-box notation `X = [\underline{F}_X, \overline{F}_X]`
  (satisfying `\underline{F}_X(x) ≤ F_X(x) ≤ \overline{F}_X(x)` pointwise), Eqs. (7)–(8) at
  `samplepaper.tex:331-334` write
  - `\underline{F}_Z(z) = ∫_{C_{\underline{ρ}}} dC_{XY}(\underline{F}_X(x), \underline{F}_Y(y))`,
  - `\overline{F}_Z(z) = ∫_{C_{\overline{ρ}}} dC_{XY}(\overline{F}_X(x), \overline{F}_Y(y))`.
- **Note**: Because `C_ρ(x, y)` is nondecreasing in `(ρ, x, y)`, decreasing `ρ` increases
  the sublevel probability `P(C_ρ(X, Y) ≤ z)` (and `P(C_ρ(X, Y) < z)`), whereas increasing `ρ`
  decreases it (`corrAndCdf_anti`). Consequently, minimizing the output CDF (computing `\underline{F}_Z`)
  requires the **upper** correlation `\overline{ρ}`, and maximizing the output CDF (computing
  `\overline{F}_Z`) requires the **lower** correlation `\underline{ρ}`. Pairing `\underline{ρ}` with
  `\underline{F}` and `\overline{ρ}` with `\overline{F}` can invert the bounds `\underline{F}_Z > \overline{F}_Z`.
- **Lean 4 counterexample and amended statement** (`Papers/arxiv_2207_10583/ProbBoxConvolution.lean`):
  - `Papers.arxiv_2207_10583.erratum2_paperPBox_disproof` proves under standard Lean axioms that
    for point-mass inputs `X = Y = δ_{1/2}`, `C_{XY} = Π`, `ρ = [1/2, 1]`, and `z = 2/5`, the literal
    formula `paperPBoxAnd` yields `lower (2/5) = 1 > 0 = upper (2/5)` (violating `IsProbBox`), and
    similarly for the `≤ z` CDF `corrAndCdf`.
  - The repaired p-box convolution `corrAndPBox` (`corrAndPBox_repaired`) swaps `ρLo` and `ρHi`,
    yielding a valid `IsUnitProbBox` that encloses and sharply attains both bounds across all
    enclosed marginals and `ρ ∈ [ρLo, ρHi]`.

### 3. Unknown Upper-Level Dependence Bounds (`samplepaper.tex:391-394`, Section 4.1, Eqs. 9–10)

- **Source statement**: For unknown upper-level copula `C_{XY}`, Eqs. (9)–(10) at
  `samplepaper.tex:391-394` display
  - `\underline{F}_Z(z) = inf_{C_{\underline{ρ}}(x, y) = z} W(\underline{F}_X(x), \underline{F}_Y(y))`,
  - `\overline{F}_Z(z) = sup_{C_{\overline{ρ}}(x, y) = z} W^d(\overline{F}_X(x), \overline{F}_Y(y))`.
- **Note**:
  1. For a nondecreasing binary operation `f`, the Fréchet–Makarov bounds under unknown dependence
     maximize `W(\underline{F}_X(x), \underline{F}_Y(y))` over `{f(x, y) ≤ z}` for the lower CDF
     `\underline{F}_Z(z)` and minimize `W^d(\overline{F}_X(x^-), \overline{F}_Y(y^-))` over
     `{f(x, y) > z}` (or `1` if empty) for the upper CDF `\overline{F}_Z(z)`. Displaying `inf`
     in Eq. (9) and `sup` in Eq. (10) (and restricting to the level set `= z` rather than sublevel
     and superlevel sets) flips the extremizers and violates soundness.
  2. Even after correcting `inf ↔ sup` and using `≤ z` / `> z`, Eq. (9) must use `\overline{ρ}`
     and Eq. (10) must use `\underline{ρ}` for the same antitonicity reason as in Section 4.
- **Lean 4 counterexample and amended statement** (`Papers/arxiv_2207_10583/UnknownDependence.lean`):
  - `Papers.arxiv_2207_10583.erratum3_paperUnknown_disproof` proves under standard Lean axioms
    that:
    - for `X = Y = Uniform[0, 1]`, `ρ = 0`, and `z = 1/4`, `paperUnknownLower` returns `0` while
      every coupling satisfies `P(C_0(X, Y) ≤ 1/4) ≥ 1/4 > 0`;
    - for `X = Y = Uniform[0, 1]`, `ρ = 0`, and `z = 1/16`, `paperUnknownUpper` returns `1` while
      every coupling satisfies `P(C_0(X, Y) ≤ 1/16) ≤ 1/2 < 1`;
    - retaining `ρLo` in the lower bound and `ρHi` in the upper bound with `sup`/`inf` yields
      `1 > 0` on `X = Y = δ_{1/2}` with `ρ = [1/2, 1]` at `z = 2/5`.
  - The amended definitions `corrAndUnknownLower` and `corrAndUnknownUpper` are proved sound for
    every coupling in `corrAndUnknown_sound` and best-possible (Makarov sharpness) in
    `corrAndUnknown_best_possible`.

## Source & Attribution

- **Title**: *Correlated Boolean Operators for Uncertainty Logic*
- **Author(s)**: Enrique Miralles-Dolz, Ander Gray, Edoardo Patelli, Scott Ferson
- **Copyright**: Copyright © 2022 Enrique Miralles-Dolz, Ander Gray, Edoardo Patelli, Scott Ferson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10583 (`arXiv:2207.10583v1`, compiled from `samplepaper.tex`; no version suffix in the staged metadata); DOI: https://doi.org/10.1007/978-3-031-08971-8_64; *Information Processing and Management of Uncertainty in Knowledge-Based Systems (IPMU 2022)*, Communications in Computer and Information Science.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes all mathematical constructions, identities, inequalities, examples,
  numerical tables (Tables 1–6), and the pressure-tank fault-tree interval and probability-box
  analyses in Sections 1–5 of `samplepaper.tex` under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 mentions an accompanying Julia
  library (`UncLogic.jl`), which is external software metadata outside the mathematical claims.
- **Discrepancies Repaired (`## Formalization Notes`)**: Three displayed formulas in `samplepaper.tex` contain
  repairable discrepancies (the clamped branches of the partial derivative `∂C_ρ/∂u` at lines
  204–210, the swapped `ρLo`/`ρHi` endpoints in the copula p-box convolution Eqs. 7–8 at lines
  331–334, and the swapped `inf`/`sup` + `ρLo`/`ρHi` + level-set condition in the unknown-dependence
  Eqs. 9–10 at lines 391–394). Each literal statement has a counterexample formalized in Lean and replaced by its
  sharp amended theorem with all downstream results proved; see
  [Formalization Notes](#formalization-notes).
- **In-text arithmetic notes**: Section 1 (`samplepaper.tex:115, 121`) informally writes `P(A) = P(B) = 0.5`
  and `"12 tosses"` with sample mean `~0.6` and sample correlation `~0.35` for the 13-bit vectors
  in Eq. (1), whose exact sample means are `8/13 ≈ 0.6154` and exact sample correlation is
  `7/20 = 0.35` (`sampleVecA_mean`, `sampleVecB_mean`, `sampleVec_sampleCorr`); the rounded
  counterexample `-0.123` (`samplepaper.tex:132`) is `0.06 - √0.0336 ≈ -0.12330`
  (`lucasModel_neg_counterexample`).

## Module Map

| File | Mathematical Contents |
|:--- |:--- |
| [Papers/arxiv_2207_10583.lean](Papers/arxiv_2207_10583/) | Root export importing all eleven leaf modules |
| [CorrelatedAnd.lean](Papers/arxiv_2207_10583/CorrelatedAnd.lean) | Table 1 completeness (`boolAndReal`, `boolNotReal`), Eq. (1) bit vectors, Lucas model (Eq. 2) & counterexample, Fréchet bounds (Eq. 3), feasible correlation bounds (Eq. 4), clamped `corrAnd` (Eq. 5) |
| [CopulaProperty.lean](Papers/arxiv_2207_10583/CopulaProperty.lean) | Monotonicity in `(u, v, ρ)`, `corrPartialDeriv`, Note 1 (`paperPartialDeriv_discrepancy`), full 2-increasingness proof (`corrAnd_rectVol_nonneg`), bundled `ProbabilityTheory.Copula` (`corrCopula`), completeness (`W, Π, M`), Durante–Jaworski integral characterization |
| [BernoulliModel.lean](Papers/arxiv_2207_10583/BernoulliModel.lean) | Bivariate Bernoulli measure `corrBernoulliMeasure` on `Bool × Bool`, Joe/Lucas uniqueness, Pearson correlation realization, complement correlation reversal laws |
| [IntervalOperations.lean](Papers/arxiv_2207_10583/IntervalOperations.lean) | Exact interval propagation for `corrAnd` and all 4 Bernoulli cells, Table 2 bounds, `corrOr` (Eq. 6) and all Table 1 correlated operators |
| [ProbBoxConvolution.lean](Papers/arxiv_2207_10583/ProbBoxConvolution.lean) | Unit-interval probability boxes (`IsUnitProbBox`), binomial `knCBox` via `TauCeti.regularizedIncompleteBeta`, Clopper–Pearson duality, copula-coupled `corrAndPBox`, Note 2 (`erratum2_paperPBox_disproof`), and `corrAndPBox_repaired` |
| [UnknownDependence.lean](Papers/arxiv_2207_10583/UnknownDependence.lean) | Unknown upper-level dependence convolution (`corrAndUnknownLower`, `corrAndUnknownUpper`), `corrAndUnknown_sound`, Makarov best-possibility (`corrAndUnknown_best_possible`), and Note 3 (`erratum3_paperUnknown_disproof`) |
| [PressureTankFaultTree.lean](Papers/arxiv_2207_10583/PressureTankFaultTree.lean) | Section 5 pressure-tank fault tree (Figure 4), Table 3–4 specs, Section 5.1 / Table 5 interval scenarios and strict nesting |
| [TankPBoxModel.lean](Papers/arxiv_2207_10583/TankPBoxModel.lean) | Computable rational binomial certificates, interval probability boxes, `IsTankPBoxModel`, and `IsTankIndepPBoxModel` |
| [TankRationalCerts.lean](Papers/arxiv_2207_10583/TankRationalCerts.lean) | Kernel-certified natural-number binomial tail bounds, Abel summation comparison, and the 22-knot Table 6 certificate (`mixed_knots_certified`) |
| [TankPBoxWitnesses.lean](Papers/arxiv_2207_10583/TankPBoxWitnesses.lean) | Fault-tree measurability, `k2_upper_bound`, analytic mixed-dependence cell bounds, and realizing witnesses (`upperWitnessP`, `antitheticWitnessP`) |
| [PressureTankPBox.lean](Papers/arxiv_2207_10583/PressureTankPBox.lean) | Section 5.2 / Table 6 p-box scenario bounds (`[0.969, 1]`, `[0.88, 1]` / `[0.70, 1]`, `[0, 1]`) |
| [Formalization Notes](#formalization-notes) | Detailed documentation of the three Case-1 repairable statement discrepancies |
