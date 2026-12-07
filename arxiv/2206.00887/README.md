# `arxiv-2206.00887` — A note on the Lumer--Phillips theorem for bi-continuous semigroups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karsten Kruse and Christian Seifert, *A note on the Lumer--Phillips theorem
for bi-continuous semigroups* (`arXiv:2206.00887v2`).

## Source & Attribution

- **Title**: *A note on the Lumer--Phillips theorem for bi-continuous semigroups*
- **Author(s)**: Karsten Kruse, Christian Seifert
- **Copyright**: Copyright © 2022 Karsten Kruse, Christian Seifert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00887 (`arXiv:2206.00887v2`); DOI: https://doi.org/10.4171/ZAA/1709; Zeitschrift für Analysis und ihre Anwendungen 41 (2023), 417–437
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, remarks, and
concrete examples in Sections 2 and 3 of `arXiv:2206.00887v2`
(`lumer_phillips-rev01.tex`), with three formally verified source
errata documented (with counterexamples and sharp repairs) in
[Formalization Notes](#formalization-notes). Every declaration in `Papers/arxiv_2206_00887.lean` and
`Papers/arxiv_2206_00887/*.lean` lives inside `namespace Papers.arxiv_2206_00887` and is proved
under standard Lean axioms.

## Module Map

| Module | Source Coverage (`arXiv:2206.00887v2`) |
| --- | --- |
| `Papers/arxiv_2206_00887.lean` | Umbrella re-exporting all six modules below |
| `Papers/arxiv_2206_00887/BiAdmissibleSaks.lean` | Section 2: Saks spaces, mixed & submixed topologies, bi-admissible spaces, bi-continuous semigroups, equitightness, C-sequential Saks spaces (Items 2.1–2.14) |
| `Papers/arxiv_2206_00887/LumerPhillips.lean` | Section 3: bi-dissipativity, Proposition 3.7 (+ Erratum 1 counterexample & sharp repairs), Theorems 3.9, 3.10, 3.11, Remark 3.12, Mazur spaces & `X°`, Corollary 3.15, Remark 3.17, Theorem 3.18 |
| `Papers/arxiv_2206_00887/EquicontinuityDuality.lean` | Section 3: Proposition 3.21, Remark 3.22 (+ Erratum 2 counterexample & orbit-supremum sharp repairs), Proposition 3.23, Remark 3.25 rescaling |
| `Papers/arxiv_2206_00887/SaksExamples.lean` | Section 3: Remarks 3.13, 3.19, 3.24 (parts (a)–(e), Erratum 3 counterexample on `Ω = ℕ`, and compact-metric repair for part (f)), `C_b(ℕ) ≃ₗᵢ (ℓ¹)'`, `β₀ = μ(ℓ^∞, ℓ¹)` |
| `Papers/arxiv_2206_00887/MultiplicationExamples.lean` | Section 3: multiplication operator `M_q` on `C_b(Ω)` and `C_b(ℕ) = ℓ^∞` (Examples 3.14, 3.16, 3.20) |
| `Papers/arxiv_2206_00887/Remark325Examples.lean` | Section 3: left translation semigroup on `(C_b(ℝ), ‖·‖_∞, τ_co)` and Gauss--Weierstrass semigroup on `(C_b(ℝ^d), ‖·‖_∞, τ_co)` (`0 < d`) (Remark 3.25) |

## Supporting Library Modules

Paper-independent Saks-space, locally convex semigroup, and bi-continuous semigroup foundations
introduced alongside this formalization reside in `PaperLib/Analysis/LocallyConvex/`
(`MixedTopology`, `SemiReflexive`, `SubmixedTopology`, `SaksCompleteness`,
`BoundedContinuousSaks`, `DualSaks`, `OperatorMeasureSaks`) and
`PaperLib/Analysis/Semigroups/` (`LocallyConvexDissipative`, `BiContinuous`,
`BiContinuousGeneration`, `SemigroupYosida`, `SemigroupLumerPhillips`, `BiContinuousYosida`).

## Formalization Notes

This document records statements in Karsten Kruse and Christian Seifert, *A note on the
Lumer--Phillips theorem for bi-continuous semigroups* (`arXiv:2206.00887v2`,
`lumer_phillips-rev01.tex`) that do not hold as stated under the
paper's standing hypotheses, together with formally verified counterexamples and sharp repairs in
this repository.

### 1. Proposition 3.7(b) (`prop:lambda_A` (b), `lumer_phillips-rev01.tex`, lines 515–516)

* **Compiled statement (`arXiv:2206.00887v2`)**: For a sequentially complete Saks space
  `(X, ‖·‖, τ)` and a `Γ_γ`-dissipative operator `(A, D(A))`, if `(A, D(A))` is `γ`-closed then
  `Ran(λ - A)` is `γ`-closed for all `λ > 0`.
* **Mathematical obstruction**: The proof cites Albanese--Jornet--Ricker (2016, Proposition
  3.11(iii)), which assumes completeness of the locally convex space `(X, γ)` rather than
  sequential completeness. Under sequential completeness alone, `γ`-closedness of `(A, D(A))` only
  yields sequential `γ`-closedness of `Ran(λ - A)`, because an arbitrary Cauchy net in `Ran(λ - A)`
  need not converge in `(X, γ)`.
* **Formal counterexample**: `Papers.arxiv_2206_00887.erratum1_prop3_7_b_counterexample` in
  `Papers/arxiv_2206_00887/LumerPhillips.lean`. On the sequentially complete Saks space
  `erratum1Saks = W × ℓ^∞(ℝ)` (where `W ⊆ ℓ^∞(ℝ)` is the norm-closed subspace of countable-support
  bounded functions and `τ` is the product pointwise topology), the operator
  `erratum1Op(w, v) = (v - w, -v)` on `D(A) = W × W` is `Γ_γ`-dissipative for a norming directed
  system generating `γ` and `γ`-closed, yet `Ran(1 - A) = W × W` is not `γ`-closed in `W × ℓ^∞(ℝ)`.
* **Sharp repairs**:
  * Under sequential completeness of `(X, γ)`, `Ran(λ - A)` is sequentially `γ`-closed
    (`Papers.arxiv_2206_00887.prop3_7_seqClosed_range_of_seqClosed` and
    `prop3_7_seqClosed_range_of_biClosed`).
  * Under completeness of `(X, γ)`, `Ran(λ - A)` is `γ`-closed
    (`Papers.arxiv_2206_00887.prop3_7_closed_range_of_mixedClosed`).

### 2. Remark 3.22 (lines 1024–1030)

* **Compiled statement (`arXiv:2206.00887v2`)**: For any `τ`-bi-continuous, `υ`-equicontinuous
  semigroup `(T(t))_{t ≥ 0}` of type `ω ∈ ℝ` on a sequentially complete Saks space `(X, ‖·‖, τ)`
  (with `υ ∈ {τ, γ_s, γ}`), the rescaled semigroup `(e^{-ω t} T(t))_{t ≥ 0}` is a
  `τ`-bi-continuous, `υ`-equicontinuous contraction semigroup admitting a norming directed system
  `Γ_υ` generating `υ` such that `p(e^{-ω t} T(t) x) ≤ p(x)` for all `t ≥ 0`, `p ∈ Γ_υ`, and
  `x ∈ X`.
* **Mathematical obstruction**: Under Definition 2.8(iii), having type `ω` only implies the growth
  bound `‖T(t)‖ ≤ M e^{ω t}` for some `M ≥ 1` (not necessarily `M = 1`). When `M > 1`, the rescaled
  semigroup `e^{-ω t} T(t)` need not be a contraction, and therefore cannot satisfy
  `p(e^{-ω t} T(t) x) ≤ p(x)` for any norming seminorm system `Γ_υ` (whose supremum recovers
  `‖·‖`). In addition, when `ω < 0`, the factor `e^{-ω t}` grows exponentially, so `υ`-equicontinuity
  of `e^{-ω t} T(t)` need not follow from `υ`-equicontinuity of `T`.
* **Formal counterexample**: `Papers.arxiv_2206_00887.erratum2_disproof` in
  `Papers/arxiv_2206_00887/EquicontinuityDuality.lean`. On the complete Saks space
  `trivialSaks = (ℝ², ‖·‖_∞, τ_{‖·‖})`, the semigroup
  `erratum2Semigroup(t)(x₀, x₁) = (x₀ + (1 - e^{-t}) x₁, e^{-t} x₁)` has type `0` (with `M = 2`)
  and is both `τ`- and `γ`-equicontinuous, yet `‖T(1)(1, 1)‖_∞ = 2 - e⁻¹ > 1`, so `T.rescale 0` is
  not a contraction and admits no norming seminorm system for `τ` under which it is contractive.
* **Sharp repairs**:
  * If `T.rescale ω` is both a contraction and `υ`-equicontinuous, then the orbit-supremum system
    `orbitSupSeminormSystem` is a norming directed system generating `υ` for which
    `p((T.rescale ω) t x) ≤ p(x)` (`exists_normingSeminormSystem_contractive_of_rescale`).
  * In particular, this holds whenever `‖T(t)‖ ≤ e^{ω t}` (i.e. `M = 1`), `ω ≥ 0`, and `T` is
    `υ`-equicontinuous (`exists_normingSeminormSystem_contractive_of_exp_one_nonneg`).

### 3. Remarks 3.13(f), 3.19(f), and 3.24(f) (`rem:complete_saks` (f), `rem:semi_reflexive_saks` (f), `rem:C_sequential_Saks` (f), lines 759–770, 942–943, 1069–1070)

* **Compiled statements (`arXiv:2206.00887v2`)**: For any completely regular Hausdorff space `Ω`
  (and Polish `Ω` in Remark 3.24(f)), the closed unit ball `B_{‖·‖_{M_t(Ω)}}` of the space of
  bounded Radon measures `M_t(Ω)` is `σ(M_t(Ω), C_b(Ω))`-compact, and
  `(M_t(Ω), ‖·‖_{M_t(Ω)}, σ(M_t(Ω), C_b(Ω)))` is a complete, semi-reflexive (and for Polish `Ω`,
  C-sequential) Saks space.
* **Mathematical obstruction**: For non-compact `Ω`, the unit ball of `M_t(Ω)` is not uniformly
  tight, so Prokhorov's theorem does not give `σ(M_t(Ω), C_b(Ω))`-compactness. On the discrete
  Polish space `Ω = ℕ`, one has `M_t(ℕ) = ℓ¹(ℕ)` and `C_b(ℕ) = ℓ^∞(ℕ)`, so `σ(M_t(ℕ), C_b(ℕ))` is
  the weak topology `σ(ℓ¹, ℓ^∞)`. The standard basis `(e_n)_{n ∈ ℕ}` lies in the unit ball and has
  no `σ(ℓ¹, ℓ^∞)`-cluster point (any cluster point would have every coordinate `0` yet evaluate to
  `1` against the constant-`1` bounded sequence). Consequently, the unit ball is neither
  `σ(ℓ¹, ℓ^∞)`-compact nor `σ(ℓ¹, ℓ^∞)`-complete, and `(ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))` is neither complete
  nor semi-reflexive as a Saks space. (Compactness of the unit ball holds when `Ω` is compact, so
  that `C_b(Ω) = C(Ω)` and `σ(M_t(Ω), C(Ω))` is the weak-* topology on `C(Ω)'`.)
* **Formal counterexample**: `Papers.arxiv_2206_00887.erratum3_radonMeasure_nat_counterexample`
  in `Papers/arxiv_2206_00887/SaksExamples.lean` on `ellOneWeakSaks = (ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))`.
* **Sharp repairs**: For compact metric `K`, `LocallyConvex.radonMeasureSaks K` is a complete,
  semi-reflexive, C-sequential Saks space with `γ = γ_s = τ_c(M_t(K), C_b(K))`
  (`remark3_13_f_compactMetric_repair`, `remark3_19_f_compactMetric_repair`, and
  `remark3_24_f_compactMetric_repair` in `Papers/arxiv_2206_00887/SaksExamples.lean`).
