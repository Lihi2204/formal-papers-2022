# The Daniell Integral: Integration without measure (`arXiv:2211.14964v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adriaan de Clercq, *The Daniell Integral: Integration without measure*
(`arXiv:2211.14964v1`, compiled TeX source `Amalgamation.tex`, 3,817 lines), proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2211_14964`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Adriaan de
Clercq, *The Daniell Integral: Integration without measure* (`arXiv:2211.14964v1`, source file
`Amalgamation.tex`). Every item below is accompanied by an explicit compiling counterexample inside
`Papers/arxiv_2211_14964/` satisfying all standing assumptions of the source text, together with a
repaired formalization under exact hypotheses.

---

### 1. Extended Vector Lattice Join/Meet Identities (Remark 3.13, Equations (3.4)–(3.5))

- **Source location**: `Amalgamation.tex` (`arXiv:2211.14964v1`), Remark 3.13
  (lines 1201–1223), Equations (3.4) and (3.5).
- **Note**: Under the paper's convention setting `∞ - ∞ = 0` on the ambiguity locus
  `P_{x+y}` (`erealAdd`, `erealSub`), the identities
  `x ⊔ y = (1/2)(x + y + |x - y|)` and `x ⊓ y = (1/2)(x + y - |x - y|)` fail whenever one
  argument takes `±∞` and the other takes a nonzero real number `r`. Specifically:
  - At `(⊥, 1)`, `⊥ ⊔ 1 = 1`, whereas `erealAdd ⊥ 1 = ⊥` and `fnAbs (erealSub ⊥ 1) = ⊤`, so
    `(1/2)(erealAdd (erealAdd ⊥ 1) ⊤) = (1/2)(erealAdd ⊥ ⊤) = 0`.
  - At `(⊤, 1)`, `⊤ ⊓ 1 = 1`, whereas `erealAdd ⊤ 1 = ⊤` and `fnAbs (erealSub ⊤ 1) = ⊤`, so
    `(1/2)(erealSub (erealAdd ⊤ 1) ⊤) = (1/2)(erealSub ⊤ ⊤) = 0`.
- **Lean verification**:
  - Counterexample (`Papers/arxiv_2211_14964/Defs.lean`):
    `Papers.arxiv_2211_14964.exists_counterexample_rem_absolute_val` on the extended vector
    lattice `univ : Set (ℝ → EReal)`.
  - Amended statements: `Papers.arxiv_2211_14964.sup_eq_half_fnAdd_fnAbs_fnSub` (excluding
    `(⊥, r)` and `(r, ⊥)` with `r ≠ 0`) and `Papers.arxiv_2211_14964.inf_eq_half_fnSub_fnAbs_fnSub`
    (excluding `(⊤, r)` and `(r, ⊤)` with `r ≠ 0`). Notice that Proposition 3.14
    does not actually depend on Equations (3.4)–(3.5) and is proved directly
    from the lattice axioms of `IsExtendedVectorLattice`.

---

### 2. Subadditivity of the Upper Integral at `{+∞, -∞}` (Lemma 3.12(ii))

- **Source location**: `Amalgamation.tex` (`arXiv:2211.14964v1`), Lemma 3.12(ii)
  (lines 1128–1133, proof lines 1154–1168).
- **Note**: The inequality `\overline{I}(x₁ + x₂) ≤ \overline{I}(x₁) + \overline{I}(x₂)`
  fails when one upper integral equals `+∞` and the other equals `-∞` (in which case the proof's
  split into non-empty sets `{\varphi \in T_1 : x_i \le \varphi}` cannot cover `\overline{I}(x_1) = -\infty`,
  while `\overline{I}(x_2) = +\infty` leaves an indeterminate `-\infty + (+\infty)` sum). Using
  either Lean's `EReal` addition (`⊤ + ⊥ = ⊥`) or the symmetric convention (`erealAdd ⊤ ⊥ = 0`),
  one can construct functions `x₁, x₂` with `\overline{I}(x₁) = +∞`, `\overline{I}(x₂) = -∞`,
  and `\overline{I}(fnAdd x₁ x₂) > 0`.
- **Lean verification**:
  - Counterexample (`Papers/arxiv_2211_14964/Extension.lean`):
    `Papers.arxiv_2211_14964.exists_counterexample_upperIntegral_fnAdd_le` on the extended vector
    lattice of finitely supported sequences `ℕ → ℝ` with summation integral.
  - Amended statements: `Papers.arxiv_2211_14964.upperIntegral_fnAdd_le` and
    `Papers.arxiv_2211_14964.upperIntegral_fnAdd_le_erealAdd`, holding whenever
    `¬((\overline{I}(x₁) = ⊤ ∧ \overline{I}(x₂) = ⊥) ∨ (\overline{I}(x₁) = ⊥ ∧ \overline{I}(x₂) = ⊤))`.

---

### 3. Infinite-Value Exception in the Characterisation Theorem (Theorem 3.26)

- **Source location**: `Amalgamation.tex` (`arXiv:2211.14964v1`), Theorem 3.26
  (lines 1540–1572).
- **Note**: The statement claims that for every `x ∈ ℒ`, there exist `y ∈ T₂` and a
  nonnegative null function `z` such that `x = y - z` everywhere on `X`. When `x(t) = -∞` on a
  non-empty null set where every majorant `y ∈ T₂` (or every sequence of constant functions in `T₀`)
  satisfies `y(t) = +∞`, the difference `y(t) - z(t)` is either `+∞` (if `z(t) < +∞`) or `0` (if
  `z(t) = +∞` under `∞ - ∞ = 0`), and cannot equal `-∞`.
- **Lean verification**:
  - Counterexample (`Papers/arxiv_2211_14964/Convergence.lean`):
    `Papers.arxiv_2211_14964.exists_counterexample_thm_char` on `Fin 2` with constant real-valued
    functions `T₀` and `I = 0`, where `x = ![⊤, ⊥] ∈ ℒ` admits no global representation `x = fnSub y z`
    with `y ∈ T₂` and `z ≥ 0`.
  - Amended statements: `Papers.arxiv_2211_14964.exists_seqDecClass_sub_null_of_mem` and
    `Papers.arxiv_2211_14964.mem_integrableClass_iff_seqDecClass_sub_null` (`x ≤ y` and
    `x(t) = fnSub y z t` for every `t` with `y(t) ≠ ⊤`), together with the everywhere identity
    `Papers.arxiv_2211_14964.exists_seqDecClass_fnSub_of_le_ne_top` when `x` is bounded above by a
    finite-top element of `T₁`.

---

### 4. Upper-Integral Identity for `|S|` at `{+∞, -∞}` (Lemma 5.14)

- **Source location**: `Amalgamation.tex` (`arXiv:2211.14964v1`), Lemma 5.14
  (lines 2749–2794).
- **Note**: While `\overline{I}_1(x) = \overline{I}_+(x) + \overline{I}_-(x)` holds on `T₁`
  and `\overline{I}_+(x) + \overline{I}_-(x) ≤ \overline{I}_1(x)` holds whenever the sum is
  well-defined, the equality `\overline{I}_1(x) = \overline{I}_+(x) + \overline{I}_-(x)` fails
  when `{\overline{I}_+(x), \overline{I}_-(x)} = {+∞, -∞}`: the proof's deduction from
  `\overline{I}_+(x) < +∞` or subtraction of `I_+(\varphi₁)` fails when one upper integral is `+∞`
  and the other is `-∞` (in which case `\overline{I}_1(x) = +∞`, while `⊤ + ⊥ = ⊥` under `EReal`
  addition and `erealAdd ⊤ ⊥ = 0`).
- **Lean verification**:
  - Counterexample (`Papers/arxiv_2211_14964/SIntegral.lean`):
    `Papers.arxiv_2211_14964.exists_counterexample_lemma_modlemma` on finitely supported sequences
    `ℕ → ℝ` with alternating signed functional `S(f) = ∑ (f (2k) - f (2k+1))`.
  - Amended statements: `Papers.arxiv_2211_14964.upperIntegral_modFunctional_eq_top_of_eq_top`
    and `Papers.arxiv_2211_14964.upperIntegral_modFunctional_eq_add` (excluding
    `{\overline{I}_+(x), \overline{I}_-(x)} = {+∞, -∞}`), with no impact on the downstream
    characterization `ℒ₊ ∩ ℒ₋ = ℒ` (`mem_integrableClass_modFunctional_iff`).

---

### 5. Missing Boundedness Hypothesis in Harnack's Inequality (Theorem 6.7)

- **Source location**: `Amalgamation.tex` (`arXiv:2211.14964v1`), Theorem 6.7
  (lines 3335–3341), citing Evans, *Partial Differential Equations*,
  Ch. 2, Theorem 11.
- **Note**: Evans's theorem requires `V ⊂⊂ Ω` (so `\overline{V}` is compact inside `Ω`),
  whereas Theorem 6.7 only assumes `V` is open and `\overline{V} ⊂ Ω`. Dropping boundedness of
  `V` allows `\overline{V}` to be non-compact inside `Ω`, and the inequality fails even for bounded
  positive harmonic functions on `V`: on `Ω = {x ∈ ℝ² | x₁ > 0}` and `V = {x ∈ ℝ² | 1 < x₁ < 2}`
  (open, nonempty, `\overline{V} = [1, 2] × ℝ ⊂ Ω`), the harmonic function
  `u(x₁, x₂) = x₁ / (x₁² + x₂²)` is nonnegative and bounded on `V` (`0 < sup_V u`), yet
  `inf_V u = 0`, so `sup_V u ≤ C inf_V u` fails for all `C > 0`.
- **Lean verification**:
  - Counterexample (`Papers/arxiv_2211_14964/WienerDirichlet.lean`):
    `Papers.arxiv_2211_14964.exists_counterexample_harnack_unbounded`.
  - Amended statement: `Papers.arxiv_2211_14964.harnack_inequality_sSup_le_sInf`, adding
    `Bornology.IsBounded V` so `closure V` is compact inside `Ω`. In the proof of Theorem 6.9
    (lines 3415–3424), the inequality is only ever applied to open balls `V = B(x, a)` with
    `\overline{B(x, a)} ⊂ D`, which are bounded.

---

### 6. Rectangular Cylinder Semiring and Gaussian Exponent Factor in Wiener Measure (Proposition 6.10 and Equation (6.7))

- **Source location**: `Amalgamation.tex` (`arXiv:2211.14964v1`), Subsection 6.2,
  Equation `(6.7)` (lines 3510–3514), Proposition 6.10 (lines
  3500–3504, 3517–3567), and Proposition 6.11 (lines 3571–3600).
- **Discrepancy (a) — Proposition 6.10 (cylinder ring)**: The family `ℛ` defined on lines 3500–3504
  consists of single rectangular Borel cylinders `D(P_n, ℬ_n) = {f ∈ X | ∀ i, f(t_i) ∈ B_i}`. That
  family is not closed under relative differences or complements: for `E = X` and
  `F = D({0, 1/2, 1}, ([0, 1], [0, 1]))`, the complement
  `E \ F = {f ∈ X | f(1/2) ∉ [0, 1] ∨ f(1) ∉ [0, 1]}` is a union of two disjoint rectangles, not a
  single Cartesian product `D(Q, 𝒟)`. In the proof of Proposition 6.10 (lines 3551–3562), the
  coordinatewise formula for `D_i` defines `{f | ∀ i, f(r_i) ∈ D_i}` = intersection with the
  componentwise complements rather than the true set difference `(⋂ B_i) \ (⋂ C_k)`.
- **Discrepancy (b) — Equation (6.7) (`1/2` factor in the Gaussian exponent)**: Equation `(6.7)`
  writes
  `exp(-(x₁)²/t₁) exp(-(x₂ - x₁)²/(t₂ - t₁)) ⋯ exp(-(x_n - x_{n-1})²/(t_n - t_{n-1}))`
  omitting the standard factor `1/2` in the denominator `2(t_i - t_{i-1})`. Without this `1/2`, each
  Gaussian transition kernel integrates over `ℝ` to `1/√2` instead of `1`, so the raw iterated
  integral depends on the partition representation even for the whole space `X`:
  `D({0, 1}, (ℝ)) = X = D({0, 1/2, 1}, (ℝ, ℝ))`, yet the raw formula yields `1/√2` on `{0, 1}` and
  `1/2` on `{0, 1/2, 1}`.
- **Lean verification**:
  - Counterexamples (`Papers/arxiv_2211_14964/WienerCylinder.lean`):
    - `Papers.arxiv_2211_14964.exists_counterexample_prop_6_10_rectangles` (`E \ F ∉ wienerRectangles`
      and `¬ IsSetRing wienerRectangles`).
    - `Papers.arxiv_2211_14964.exists_counterexample_eqn_wiener_measure` (raw integral gives
      `ENNReal.ofReal (1 / √2) ≠ ENNReal.ofReal (1 / 2)` on two representations of `Set.univ`).
  - Amended statements:
    - `wienerRectangles` is a set semiring (`isSetSemiring_wienerRectangles`), whose finite-union
      closure `wienerCylinderRing` (`supClosure wienerRectangles`) and general cylinder family
      `wienerBorelCylinders` are algebras and rings of sets (`isSetAlgebra_wienerCylinderRing`,
      `isSetRing_wienerCylinderRing`, `isSetAlgebra_wienerBorelCylinders`,
      `isSetRing_wienerBorelCylinders`) generating the full Borel `σ`-algebra on `WienerPathSpace`
      (`measurableSpace_wienerPathSpace_eq_generateFrom_wienerRectangles` in
      `WienerStochastic.lean`).
    - Restoring `1/2` in the Gaussian exponent (`wienerGaussKernel`, `wienerCylinderGaussianIntegral`)
      recovers partition independence (`wienerCylinderGaussianIntegral_eq_stdWienerPathMeasure`) and
      yields a well-defined `σ`-additive probability pre-measure `wienerPreMeasure` on
      `wienerCylinderRing` (`isPreMeasure_wienerPreMeasure`).

## Source & Attribution

- **Title**: *The Daniell Integral: Integration without measure*
- **Author(s)**: Adriaan de Clercq
- **Copyright**: Copyright © 2022 Adriaan de Clercq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14964 (`arXiv:2211.14964v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, lemmas, propositions, theorems, and
  corollaries across Sections 2–7 of `Amalgamation.tex` (`arXiv:2211.14964v1`) are formalized. Six
  mathematical statement discrepancies identified in the source text are documented with compiling
  counterexamples and sharp amended theorems in `## Formalization Notes`. (Historical illustrations
  and `%`-commented-out draft material not part of the compiled text are omitted.)

## Module Map

| Module | Source section(s) | Main contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2211_14964`](Papers/arxiv_2211_14964/) | Sections 2–7 | Top-level umbrella exporting all 13 paper modules |
| [`Historical`](Papers/arxiv_2211_14964/Historical.lean) | Section 2 | Interval partitions, Darboux/Riemann equivalence, FTC, Darboux series, Arzelà's and Lebesgue's convergence theorems |
| [`Defs`](Papers/arxiv_2211_14964/Defs.lean) | Section 3.1, Rem. 3.13 | `EReal` arithmetic (`∞ - ∞ = 0`), lattice identities & counterexample, monotone limit predicates, `IsExtendedVectorLattice` |
| [`MonotoneExtension`](Papers/arxiv_2211_14964/MonotoneExtension.lean) | Section 3.1–3.2 | `IsIIntegral`, monotone closure `T₁`, extended functional `I₁`, upper/lower integrals, Daniell integral `(ℒ, ∫)` |
| [`Extension`](Papers/arxiv_2211_14964/Extension.lean) | Section 3.2 (part 1) | Upper/lower inequalities (`BigLemma` + `{⊤, ⊥}` counterexample), lattice/integral structure on `ℒ`, MCT |
| [`Convergence`](Papers/arxiv_2211_14964/Convergence.lean) | Section 3.2 (part 2) | Countable infima, Fatou's lemma, DCT, approximation, null functions, `T₂`, Characterisation Theorem & counterexample |
| [`Measure`](Papers/arxiv_2211_14964/Measure.lean) | Section 4, Lemma 4.10 | Daniell measurable functions/sets, induced complete measure `daniellMeasure`, dyadic step approximations, Daniell–Stone theorem |
| [`CaratheodoryDaniell`](Papers/arxiv_2211_14964/CaratheodoryDaniell.lean) | Section 4 (Lemma 4.7, Thm 4.8) | Simple functions on a set ring, Stone's condition, Carathéodory extension theorem via Daniell–Stone & uniqueness |
| [`RealApplication`](Papers/arxiv_2211_14964/RealApplication.lean) | Section 4.1 | `C_c(ℝ)` with Riemann integral, Dini order continuity, tent approximation of `(a, b)`, identification with Lebesgue measure & integral |
| [`SIntegral`](Papers/arxiv_2211_14964/SIntegral.lean) | Section 5 | `S`-integrals, positive/negative variations, Riesz decomposition `S = S⁺ - S⁻`, `|S|` modulus lemma & `{⊤, ⊥}` counterexample, `ℒ₊ ∩ ℒ₋ = ℒ` |
| [`WienerDirichlet`](Papers/arxiv_2211_14964/WienerDirichlet.lean) | Section 6.1 | Planar Laplacian, Dirichlet solutions, Strong Maximum Principle, Harnack's inequality (+ unbounded counterexample) & theorem, Wiener's generalized harmonic extension, unit-disk non-vacuity |
| [`WienerCylinder`](Papers/arxiv_2211_14964/WienerCylinder.lean) | Section 6.2 (part 1) | `WienerPathSpace`, rectangular cylinders `wienerRectangles` (semiring + non-ring counterexample), `wienerCylinderRing`, Gaussian transition pre-measure (+ Eq. (6.7) counterexample) |
| [`WienerStochastic`](Papers/arxiv_2211_14964/WienerStochastic.lean) | Section 6.2 (part 2) | Wiener initial lattice `(T₀, I)`, Wiener Daniell integral `(ℒ_W, ∫_W)`, identification with `stdWienerPathMeasure.completion` & `stdWienerMeasure`, `unitIntegral` non-vacuity |
| [`Appendix`](Papers/arxiv_2211_14964/Appendix.lean) | Section 7 (Appendix) | Rings/`σ`-rings, `σ`-algebras, pre-measures, Carathéodory extension, `G_δ`/`F_σ` Lebesgue regularity, minimality of Lebesgue completion, Dini's theorem, disjoint simple function decomposition |
