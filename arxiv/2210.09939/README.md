# Formalization of `arXiv:2210.09939v1` (*A Variant of Wilson's Functional Equation on Semigroups*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `youssef2.tex` (*"A variant of Wilson's functional equation on semigroups"*, Youssef Aserrar, Abdellatif Chahbi, and Elhoucien Elqorachi, `arXiv:2210.09939v1`).

Every statement discrepancy below is accompanied by a compiled Lean 4 counterexample on genuine mathematical carriers satisfying all standing assumptions of the preprint, together with the corresponding sharp amended Lean theorem. Non-breaking proof-step and typographical observations are listed separately in [Minor Proof & Exposition Notes](#minor-proof--exposition-notes).

---

### 1. Lemma 3.1(1) — Missing Nonvanishing Hypothesis `f ≠ 0`

1. **Source location**: `youssef2.tex` (`arXiv:2210.09939v1`), Section 3, Lemma 3.1 (part (1), line 136).
2. **Note**: The statement asserts without assuming `f ≠ 0` that for any solution `(f, g)` of Eq. (1.1), both `f_a` and `g` are abelian and central. When `f = 0`, the Wilson shift `f_a` vanishes identically for every `a ∈ S`, so Ebanks' theorem for nonzero solutions of the sine addition law does not apply to `g`, and `(0, g)` solves Eq. (1.1) for every function `g : S → ℂ`. On a non-commutative semigroup, `g` need not be central or abelian.
3. **Compiled Lean counterexample** (`Papers/arxiv_2210_09939/ErrataAlgebraic.lean`):
   - `Papers.arxiv_2210_09939.erratum1_lemma3_1_counterexample`: on the real `3 × 3` Heisenberg group `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` with `σ = MulEquiv.refl _` and `μ = 1` (satisfying `μ(x * σ(x)) = 1`), the `(0, 2)` corner entry `Papers.arxiv_2210_09939.heisenbergCorner` satisfies `Papers.arxiv_2210_09939.IsWilsonVariant _ 1 0 heisenbergCorner` and `heisenbergCorner ≠ 0`, yet `¬ Papers.arxiv_2210_09939.IsCentral heisenbergCorner` and `¬ Papers.arxiv_2210_09939.IsAbelian heisenbergCorner`.
   - `Papers.arxiv_2210_09939.erratum1_heisenbergCorner_eq_zero_left`: any `f` pairing with `heisenbergCorner` to solve `IsWilsonVariant` must satisfy `f = 0`.
4. **Sharp amended Lean theorems** (`Papers/arxiv_2210_09939/Basic.lean`, `Papers/arxiv_2210_09939/ErrataAlgebraic.lean`):
   - `Papers.arxiv_2210_09939.isAbelian_wilsonShift`: holds unconditionally for every `a : S`.
   - `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant` and `Papers.arxiv_2210_09939.erratum1_lemma3_1_repaired`: assume `(hf : f ≠ 0)` and prove `IsAbelian g` (and `IsCentral g`).

---

### 2. Theorem 3.3 (Topological Clause and Proof) — Omitted Continuity of `σ` and `μ`

1. **Source location**: `youssef2.tex` (`arXiv:2210.09939v1`), Section 3, Theorem 3.3 (line 252) and proof (lines 416–418).
2. **Note**: Section 2 (lines 115–117, 124) defines a topological semigroup without requiring `σ` or `μ` to be continuous, yet Theorem 3.3 (line 252) asserts that whenever `S` is a topological semigroup and `f ∈ C(S)` (off Case (1)), `g, χ, χ^* ∈ C(S)`. In the proof (line 417), choosing `y₀ ∈ S` with `f(y₀) ≠ 0`, the paper writes
   $$g(x) = \frac{f(x y_0) + \mu(y_0) f(\sigma(y_0) x)}{2 f(y_0)},$$
   which actually evaluates Eq. (1.1) at `(x, y₀)` (yielding `f(x) g(y₀) / f(y₀)`), whereas substituting `(y₀, x)` into Eq. (1.1) gives
   $$g(x) = \frac{f(y_0 x) + \mu(x) f(\sigma(x) y_0)}{2 f(y_0)},$$
   which depends on continuity of both `μ` and `σ`. Without `Continuous μ` (or `Continuous σ`), `g` and `χ^*` can be discontinuous everywhere even when `S` is a topological group and `σ` is continuous.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2210_09939/ErrataTopological.lean`):
   - `Papers.arxiv_2210_09939.erratum3_topological_counterexample`: on the topological group `ℚˣ ⊂ ℝ` (`Papers.arxiv_2210_09939.ratUnitsSubsemigroup` with the subspace topology from `ℝ`), taking `σ = MulEquiv.refl _`, `μ(q) = (-1) ^ padicValRat 2 q` (`Papers.arxiv_2210_09939.muParityTwo`), `f(q) = q` (`Papers.arxiv_2210_09939.ratIdFun`), and `g = Papers.arxiv_2210_09939.ratParityMean` gives a nonzero continuous solution `(f, g)` with `Continuous σ`, `Continuous f`, `f ≠ 0`, `g ≠ 0`, and `μ(x * σ(x)) = 1`, yet both `g` and `wilsonStar σ μ f` are discontinuous at `1` (along `1 + 2^{-(2n+1)} → 1`).
   - `Papers.arxiv_2210_09939.erratum3_line417_counterexample`: at `y₀ = 1` and `x = 2` on `ratUnitsSubsemigroup`, the line 417 quotient evaluates to `2 ≠ 0 = ratParityMean 2`.
4. **Sharp amended Lean theorems** (`Papers/arxiv_2210_09939/Classification.lean`, `Papers/arxiv_2210_09939/ErrataTopological.lean`):
   - `Papers.arxiv_2210_09939.continuous_right_of_isWilsonVariant`, `Papers.arxiv_2210_09939.continuous_classification_of_isWilsonVariant`, and `Papers.arxiv_2210_09939.erratum3_topological_repaired`: assume `(hσ : Continuous σ)` and `(hμ_cont : Continuous μ)` alongside `(hf_cont : Continuous f)`.
   - `Papers.arxiv_2210_09939.continuous_caseTwo_of_continuous` and `Papers.arxiv_2210_09939.continuous_caseThree_of_continuous`: establish continuity of `χ, χ^*, A, ρ` directly from continuity of `f` and `g` without extra hypotheses on `σ` or `μ`.

---

### 3. Example 4.2 — Missing Anti-Holomorphic Exponent Term on `(ℂ, +)`

1. **Source location**: `youssef2.tex` (`arXiv:2210.09939v1`), Section 4, Example 4.2 (lines 484–497).
2. **Note**: On `S = (ℂ, +)` with `σ(z) = 2z` and `μ = 1`, line 487 lists the continuous characters as $\chi(z) = e^{az}$ ($a \in \mathbb{C}$), and lines 489–496 list the nonzero continuous solutions of $f(z + z') + f(z + 2z') = 2 f(z) g(z')$ as $f(z) = \alpha e^{az}$, $g(z) = (e^{az} + e^{2az}) / 2$. Both formulas omit the anti-holomorphic term $b \overline{z}$ in the exponent (even though line 488 correctly lists $A(z) = \lambda_1 z + \lambda_2 \overline{z}$ for continuous additive maps).
3. **Compiled Lean counterexamples** (`Papers/arxiv_2210_09939/ErrataAlgebraic.lean`):
   - `Papers.arxiv_2210_09939.erratum2_character_counterexample`: `Papers.arxiv_2210_09939.conjExpChar` (`z ↦ exp (starRingEnd ℂ z)`) is continuous, multiplicative, and nonzero on `Multiplicative ℂ`, yet is not of the form `z ↦ exp (a * z)` for any `a : ℂ`.
   - `Papers.arxiv_2210_09939.erratum2_solution_counterexample`: `(Papers.arxiv_2210_09939.conjExpChar, Papers.arxiv_2210_09939.conjExpMean)` is a nonzero continuous solution of Example 4.2's equation whose first component `conjExpChar` is not of the form `z ↦ α * exp (a * z)` for any `α ≠ 0` and `a : ℂ`.
4. **Sharp amended Lean theorems** (`Papers/arxiv_2210_09939/ComplexHeisenbergCarriers.lean`, `Papers/arxiv_2210_09939/ErrataAlgebraic.lean`, `Papers/arxiv_2210_09939/GroupExamples.lean`):
   - `Papers.arxiv_2210_09939.multiplicativeℂ_isMultiplicative_iff_of_continuous` and `Papers.arxiv_2210_09939.erratum2_repaired_character`: classify nonzero continuous characters on `(ℂ, +)` as `z ↦ exp (a * z + b * starRingEnd ℂ z)` (`a, b : ℂ`).
   - `Papers.arxiv_2210_09939.erratum2_repaired_solution_family` and `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_iff_of_continuous`: establish the complete nonzero continuous solution family `f(z) = α * exp (a * z + b * starRingEnd ℂ z)`, `g(z) = (exp (a * z + b * starRingEnd ℂ z) + exp (2 * (a * z + b * starRingEnd ℂ z))) / 2` (`α ≠ 0`, `a, b ∈ ℂ`).

---

### Minor Proof & Exposition Notes

These localized proof-text and typographical observations do not affect the corresponding theorem statements and are handled directly in the Lean proofs:

- **Proof of Theorem 3.3, Case (1)/(i) (`youssef2.tex`, line 273)**: Ebanks' sine addition classification (Ebanks 2022, Theorem 3.1) is invoked for $(f^\circ, g)$ without separating the case $f^\circ = 0$ ($f = c g$, $g^* = g$). `Papers.arxiv_2210_09939.isWilsonVariant_classification_iff` splits on `wilsonOdd σ μ f = 0` and resolves that subcase by applying `isSineAddition_wilsonShift` to `(g, g)`.
- **Proof of Theorem 3.3, Case (i) with `α = 0, β ≠ 0` (`youssef2.tex`, line 286)**: the proof asserts `χ₁ = χ`, `χ₂ = χ^*`, and `χ ∘ σ² = χ` from `χ₂^* = χ₁`; when `σ` is not involutive, `χ₂^* = χ₁` need not force `χ₁^* = χ₂`. Instead, Case (2) holds by taking `χ := χ₂` with coefficients `(β, 0)`.
- **Proof of Theorem 3.3, Eq. (3.14) (`youssef2.tex`, line 314)**: the displayed equation $\chi(y)[c \chi(x) - f(x)] + \chi^*(y)[c \chi(x) - f^*(x)]$ omits $= 0$.
- **Proof of Theorem 3.3, Lemma references (`youssef2.tex`, lines 331, 394)**: line 331 cites Lemma 3.1(2) instead of Lemma 3.1(1) for `(f_a, g)`, and line 394 cites Lemma 3.1(5) instead of Lemma 3.1(6) for multiplicative `g`.
- **Proof of Theorem 3.3, Subcase B.1.1 (`youssef2.tex`, line 350)**: infers `χ₂ ≠ 0` from `g = (χ₁ + χ₂)/2 ≠ 0`; splitting on `χ₁ = 0`, `χ₂ = 0`, and `χ₁ ≠ 0 ∧ χ₂ ≠ 0` handles both single-character degenerate branches symmetrically.
- **Example 4.2 and Example 4.3 proof remarks (`youssef2.tex`, lines 489, 528)**: both examples note $\chi \circ \sigma^2 = \chi \implies \chi = 1$ (resp. $\chi = e^{ax}$), which in Case (2) contradicts $\chi^* \neq \chi$ and therefore forces $\beta = 0$, while $\chi = 1$ (resp. $b = 0$) arises from Case (3) with $A = 0$ and combines seamlessly into the single unified formula.

## Source & Attribution

- **Title**: *A variant of Wilson's functional equation on semigroups*
- **Authors**: Youssef Aserrar, Abdellatif Chahbi, Elhoucien Elqorachi
- **Copyright**: Copyright © 2022 Youssef Aserrar, Abdellatif Chahbi, and Elhoucien Elqorachi (retained under the source license; no explicit copyright line appears in `youssef2.tex`).
- **Source**: [`https://arxiv.org/abs/2210.09939`](https://arxiv.org/abs/2210.09939) (`arXiv:2210.09939v1`, category `math.FA`, submitted 2022-10-18; source files in the source archive).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), full legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind (see Section 5 of CC BY 4.0 in the legal code linked above).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2210_09939.lean`, `Papers/arxiv_2210_09939/*.lean`, and `Papers/arxiv_2210_09939/README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint, translating the mathematical definitions, theorem statements, and proofs into Lean 4 (licensed under Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This formalization covers all definitions, structural lemmas, algebraic and topological classification theorems, homogeneous-case constructions, and Section 4 topological semigroup examples (Sections 2–4) of `arXiv:2210.09939v1` (`youssef2.tex`) in Lean 4 (`v4.36.0`, `module` system) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Three statement discrepancies identified during formalization (omitted `f ≠ 0` in Lemma 3.1(1), omitted continuity of `σ` and `μ` in the topological clause of Theorem 3.3 together with a formula swap in its proof, and omitted anti-holomorphic `b * starRingEnd ℂ z` terms in Example 4.2) are refuted with compiled counterexamples on genuine groups and semigroups and repaired in [`ErrataAlgebraic.lean`](Papers/arxiv_2210_09939/ErrataAlgebraic.lean), [`ErrataTopological.lean`](Papers/arxiv_2210_09939/ErrataTopological.lean), and `## Formalization Notes`.

- **Umbrella module**: `Papers.arxiv_2210_09939` ([`Papers/arxiv_2210_09939.lean`](Papers/arxiv_2210_09939/))
- **Upstream libraries**:
  - `Mathlib`: complex exponentials and logarithms, `Matrix.GeneralLinearGroup`, `AddMonoidHom.toRealLinearMap`, `padicValRat`, `Real.sign`, and `LinearIndependent`.
  - `TauCeti`: `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic` for the upper-unitriangular matrix realization of the real Heisenberg group $H_3$.
  - `PaperLib`:
    - `PaperLib.Analysis.FunctionalEquation.ExponentialCauchy` (`Complex.IsExponentialCauchy`, `Complex.IsExponentialCauchy.eq_zero_or_exists_eq_exp_of_continuous`) for the continuous exponential Cauchy equation on $\mathbb{R}$.

---

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2210_09939`](Papers/arxiv_2210_09939/) | 187 | Top-level paper umbrella re-exporting all 13 submodules |
| [`SemigroupCharacters.lean`](Papers/arxiv_2210_09939/SemigroupCharacters.lean) | 486 | Central/abelian/additive/multiplicative maps, Dedekind independence, Stetkaer continuity, zero ideals, and prime layers |
| [`SineAddition.lean`](Papers/arxiv_2210_09939/SineAddition.lean) | 370 | Ebanks' algebraic classification and converse for the sine addition law on semigroups |
| [`Defs.lean`](Papers/arxiv_2210_09939/Defs.lean) | 499 | Section 2 operators ($f^*$, $f^e$, $f^\circ$, $f_a$, `IsWilsonVariant`), weight/involution lemmas, `IsWilsonCaseTwo`/`IsWilsonCaseThree`, and `ZeroMulTwo` |
| [`Basic.lean`](Papers/arxiv_2210_09939/Basic.lean) | 325 | Section 3 Lemma 3.1(1)–(6) and Lemma 3.2(1)–(2) |
| [`CaseAnalysis.lean`](Papers/arxiv_2210_09939/CaseAnalysis.lean) | 531 | Intermediate branch-reduction lemmas for Theorem 3.3 |
| [`Classification.lean`](Papers/arxiv_2210_09939/Classification.lean) | 612 | Theorem 3.3 (algebraic & topological classifications, abelianness) and Remark 3.4 (`g = 0` when `S² ≠ S`) |
| [`AffineCarrier.lean`](Papers/arxiv_2210_09939/AffineCarrier.lean) | 513 | Example 4.1 `(ax + b)` matrix subgroup, non-involutive `affPosSigma`, and continuous characters |
| [`ComplexHeisenbergCarriers.lean`](Papers/arxiv_2210_09939/ComplexHeisenbergCarriers.lean) | 649 | Examples 4.2 & 4.3 carriers (`Multiplicative ℂ`, `H₃` via `TauCeti`) and continuous character classifications |
| [`UnitIntervalCarrier.lean`](Papers/arxiv_2210_09939/UnitIntervalCarrier.lean) | 471 | Example 4.4 `((-1, 1), ·)` subsemigroup, non-square-generation, and three-branch character classification |
| [`GroupExamples.lean`](Papers/arxiv_2210_09939/GroupExamples.lean) | 480 | Automorphism continuity, monoid nonvanishing, and Section 4 solution classifications for Examples 4.1 & 4.2 |
| [`HeisenbergIntervalExamples.lean`](Papers/arxiv_2210_09939/HeisenbergIntervalExamples.lean) | 463 | Section 4 solution classifications for Examples 4.3 (`H₃`) and 4.4 (`((-1, 1), ·)`) |
| [`ErrataAlgebraic.lean`](Papers/arxiv_2210_09939/ErrataAlgebraic.lean) | 463 | Counterexamples and adjusted formulations for Lemma 3.1(1) and Example 4.2 |
| [`ErrataTopological.lean`](Papers/arxiv_2210_09939/ErrataTopological.lean) | 400 | Counterexamples (`ℚˣ ⊂ ℝ`) and adjusted formulation for Theorem 3.3 topological regularity and proof line 417 |

---

## Source-to-Lean Correspondence

| Source Location (`youssef2.tex`, `arXiv:2210.09939v1`) | Paper Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2 (lines 105–128) | Semigroup terminology, sine addition law, $I_\chi$, $P_\chi$, $f^*$, $f^e$, $f^\circ$, Eq. (1.1) | `SemigroupCharacters.lean`: `Papers.arxiv_2210_09939.IsCentral`, `IsAbelian`, `IsMulAdditive`, `IsMultiplicative`, `linearIndependent_mulHom_ne_zero`, `IsMultiplicative.continuous_of_continuous_add`, `zeroIdeal`, `nonZeroSubsemigroup`, `primeLayer`; `SineAddition.lean`: `Papers.arxiv_2210_09939.IsSineAddition`, `IsSineAddition.isAbelian`, `IsSineAddition.classification`, `isSineAddition_of_piecewise`; `Defs.lean`: `Papers.arxiv_2210_09939.wilsonStar`, `wilsonEven`, `wilsonOdd`, `wilsonShift`, `IsWilsonVariant` |
| Section 3, Lemma 3.1 (lines 132–146) | Parts (1)–(6): Wilson-shift sine addition law, $f^\circ(xy)$ formula, $f(xy)$ expansion, central dependence, independent decomposition, multiplicative `g` decomposition | `Basic.lean`: `Papers.arxiv_2210_09939.isSineAddition_wilsonShift`, `Papers.arxiv_2210_09939.isAbelian_wilsonShift`, `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant` (repaired), `Papers.arxiv_2210_09939.wilsonOdd_mul_eq`, `Papers.arxiv_2210_09939.mul_eq_wilsonEven_add_wilsonStar`, `Papers.arxiv_2210_09939.exists_eq_const_mul_of_isCentral`, `Papers.arxiv_2210_09939.linearDependent_wilsonEven_of_isCentral`, `Papers.arxiv_2210_09939.exists_mul_eq_add_of_linearIndependent`, `Papers.arxiv_2210_09939.exists_mul_eq_add_of_isMultiplicative` |
| Section 3, Lemma 3.2 (lines 223–230) | Automorphism invariance of $P_\chi$ and $I_\chi \setminus P_\chi$ | `Basic.lean`: `Papers.arxiv_2210_09939.aut_image_primeLayer_subset`, `Papers.arxiv_2210_09939.aut_image_zeroIdeal_sdiff_primeLayer_subset`; `Defs.lean`: `Papers.arxiv_2210_09939.mem_primeLayer_iff_of_wilsonStar_eq`, `Papers.arxiv_2210_09939.mem_zeroIdeal_sdiff_primeLayer_iff_of_wilsonStar_eq` |
| Section 3, Theorem 3.3 (lines 236–253) | Algebraic classification (`g ≠ 0`), abelianness off Case (1), and topological regularity off Case (1) | `Defs.lean`: `Papers.arxiv_2210_09939.IsWilsonCaseTwo`, `Papers.arxiv_2210_09939.IsWilsonCaseThree`; `CaseAnalysis.lean`: `Papers.arxiv_2210_09939.isWilsonCaseTwo_of_linear_comb`, `Papers.arxiv_2210_09939.isWilsonCaseThree_of_wilsonOdd_piecewise`; `Classification.lean`: `Papers.arxiv_2210_09939.isWilsonVariant_classification_iff`, `Papers.arxiv_2210_09939.isAbelian_of_isWilsonVariant`, `Papers.arxiv_2210_09939.continuous_right_of_isWilsonVariant`, `Papers.arxiv_2210_09939.continuous_caseTwo_of_continuous`, `Papers.arxiv_2210_09939.continuous_caseThree_of_continuous`, `Papers.arxiv_2210_09939.continuous_classification_of_isWilsonVariant` |
| Section 3, Remark 3.4 (Eq. (3.31), lines 423–435) | Nonzero solution of `g = 0` equation when $S^2 \neq S$ and `{0, 1}` witness | `Defs.lean`: `Papers.arxiv_2210_09939.ZeroMulTwo`; `Classification.lean`: `Papers.arxiv_2210_09939.exists_ne_zero_homog_of_mul_ne_univ`, `Papers.arxiv_2210_09939.zeroMulTwo_homog_witness` |
| Section 4, Example 4.1 (lines 438–483) | The $(ax + b)$ group with `σ(a, b) = (a, 2b)`, characters, and solutions | `AffineCarrier.lean`: `Papers.arxiv_2210_09939.affPosSubgroup`, `Papers.arxiv_2210_09939.affPosSigma`, `Papers.arxiv_2210_09939.affPosSigma_not_involutive`, `Papers.arxiv_2210_09939.affPos_isMulAdditive_iff_of_continuous`, `Papers.arxiv_2210_09939.affPos_isMultiplicative_iff_of_continuous`; `GroupExamples.lean`: `Papers.arxiv_2210_09939.affPos_continuous_right_of_isWilsonVariant`, `Papers.arxiv_2210_09939.affPos_isWilsonVariant_iff_of_continuous` |
| Section 4, Example 4.2 (lines 484–497) | `(ℂ, +)` with `σ(z) = 2z`, repaired real-analytic characters and solutions | `ComplexHeisenbergCarriers.lean`: `Papers.arxiv_2210_09939.complexDoubleAut`, `Papers.arxiv_2210_09939.multiplicativeℂ_isMulAdditive_iff_of_continuous`, `Papers.arxiv_2210_09939.multiplicativeℂ_isMultiplicative_iff_of_continuous`; `GroupExamples.lean`: `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_iff_of_continuous`, `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_holomorphic` |
| Section 4, Example 4.3 (lines 499–545) | Heisenberg group $H_3$ with `σ(x, y, z) = (x, 2y, 2z)`, characters, and solutions | `ComplexHeisenbergCarriers.lean`: `Papers.arxiv_2210_09939.heisenbergMat`, `Papers.arxiv_2210_09939.heisenbergSigma`, `Papers.arxiv_2210_09939.heisenberg_isMulAdditive_iff_of_continuous`, `Papers.arxiv_2210_09939.heisenberg_isMultiplicative_iff_of_continuous`; `HeisenbergIntervalExamples.lean`: `Papers.arxiv_2210_09939.heisenberg_continuous_right_of_isWilsonVariant`, `Papers.arxiv_2210_09939.heisenberg_isWilsonVariant_iff_of_continuous` |
| Section 4, Example 4.4 (Eq. (4.1), lines 546–567) | Open unit interval `((-1, 1), ·)` with `σ = id`, non-square-generation, characters, and solutions | `UnitIntervalCarrier.lean`: `Papers.arxiv_2210_09939.unitIooSubsemigroup`, `Papers.arxiv_2210_09939.unitIoo_not_generated_by_squares`, `Papers.arxiv_2210_09939.unitIoo_isMultiplicative_iff_of_continuous`; `HeisenbergIntervalExamples.lean`: `Papers.arxiv_2210_09939.unitIoo_continuous_right_of_isWilsonVariant`, `Papers.arxiv_2210_09939.unitIoo_branch_eq_cpow`, `Papers.arxiv_2210_09939.unitIoo_isWilsonVariant_iff_of_continuous` |
| Discrepancies & Repairs | Counterexamples and sharp amended theorems for Lemma 3.1(1), Theorem 3.3 (topological clause), and Example 4.2 | `ErrataAlgebraic.lean`: `Papers.arxiv_2210_09939.erratum1_*`, `Papers.arxiv_2210_09939.erratum2_*`; `ErrataTopological.lean`: `Papers.arxiv_2210_09939.erratum3_*` (see `## Formalization Notes`) |

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2210_09939
lake exe module-system Papers.arxiv_2210_09939
```
