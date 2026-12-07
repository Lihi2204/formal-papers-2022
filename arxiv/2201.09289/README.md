# Note about holomorphic maps on a compact Riemann surface (`arXiv:2201.09289`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Lucio Guerra, *"Note about holomorphic maps on a compact Riemann surface"*, `arXiv:2201.09289` (`main.tex`).

### 1. Strict equality in the divisor-fibre cardinality remark (Section 1.3, `main.tex:123`)

- **Compiled source statement**: In the remark immediately following Theorem 1.1 (`main.tex`, lines 121–123), the paper states that for the restriction of the map `(θ, D) ↦ (θ, deg(D))` to `{ (θ, D) ∈ H^{1,0}(X) × Div(X) | div(θ) ≥ D > 0 }`, *"the fibre over `(θ, d)` has cardinality `C(2g - 2, d)`."*
- **Note**: Equality holds when `div(θ)` is a reduced divisor (`ord_x(θ) ≤ 1` for all `x ∈ X`) and `1 ≤ d`, because effective subdivisors `0 < D ≤ div(θ)` of degree `d` then correspond bijectively to `d`-element subsets of the support of `div(θ)`. However, when `div(θ)` has at least one zero of multiplicity `≥ 2`, distinct `d`-element index subsets of a multiplicity-counted listing of `div(θ)` can represent the same effective divisor `D`, so the fibre cardinality can be strictly less than `C(2g - 2, d)`.
- **Counterexample (formalized under all standing assumptions)**: In `Papers/arxiv-2201.09289/Witness.lean`, let `X = FermatQuartic` be the smooth projective Fermat quartic `{[X₀ : X₁ : X₂] ∈ ℂℙ² | X₀⁴ + X₁⁴ + X₂⁴ = 0}`, which is a compact connected Hausdorff Riemann surface of genus `g = 3` (`surfaceGenus_fermatQuartic`, `2g - 2 = 4`). Let `θ = fermatErratumForm = fermatForm₂ - ζ₀ • fermatForm₀ ∈ H^{1,0}(X)` where `ζ₀ = e^{iπ/4}`. Then `div(θ) = 4[p₀]` at `p₀ = [0 : ζ₀ : 1]` (`fermatErratumForm_divisor`), so for `d = 2` the unique effective subdivisor `0 < D ≤ div(θ)` of degree `2` is `D = 2[p₀]`, giving fibre cardinality `1 < 6 = C(2g - 2, 2)` (`erratum_divisorFibre_card_eq_one`, `erratum_divisorFibre_card_lt_choose`).
- **Formalization**: The fibre over `(θ, d)` has cardinality **at most** `C(deg(div(θ)), d) = C(2g - 2, d)` (`card_effectiveSubdivisors_le_choose` in `Papers/arxiv-2201.09289/FibreBounds.lean`), with equality when `div(θ)` is reduced and `1 ≤ d` (`card_effectiveSubdivisors_eq_choose_of_reduced`). This upper bound suffices verbatim for the deduction of Theorem 1.1 `(i)` from Theorem 1.1 `(ii)` (`theorem_part_i_of_canonicalDegree`, `theorem_part_i`).

## Source & Attribution

- **Title**: *Note about holomorphic maps on a compact Riemann surface*
- **Author(s)**: Lucio Guerra
- **Copyright**: Copyright © 2022 Lucio Guerra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09289 (`arXiv:2201.09289v1`); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization of `main.tex` (`arXiv:2201.09289`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or megatheorems.

Every compiled definition, diagram, remark, algebraic property, and assertion of Theorem 1.1 is formalized on canonical `Mathlib` and `TauCeti` carriers (`TauCeti.RiemannSurface.FiniteHolomorphicMap`, `OneForm`, `holomorphicOneForms`, `divisorPullback`, `ramificationDivisor`, `IsCanonicalDivisor`, `TauCeti.AlgebraicGeometry.WeilDivisor`, `TauCeti.surfaceGenus`, `rootsOfUnity`, `QuotientGroup`, `Sym`, and `Diffeomorph`).

In particular:

- **Target genus condition**: `SurjectiveRiemannMap.two_le_genus` encodes the target genus bound `g(Y) ≥ 2` via the geometric genus `2 ≤ Module.finrank ℂ (holomorphicOneForms Y)`; `MainTheorem.lean` unconditionally establishes the forward implication `2 ≤ TauCeti.surfaceGenus` (`two_le_surfaceGenus_of_two_le_finrank_holomorphicOneForms`) together with the canonical divisor degree identity `deg K = 2g - 2` (`degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two`).
- **Theorem 1.1 `(ii)`** (`theorem_part_ii`): for any doubly marked map `(f, ω, y)` of degree `d = deg(f)` and vanishing order `n = ord_y(ω)`, the classifying fibre in `\overline{\mathcal{F}^{\bullet\bullet}(X)}` is finite and has cardinality at most `(n + 1) ^ (d - 1)`.
- **Theorem 1.1 `(i)`** (`theorem_part_i`, `theorem_part_i_of_canonicalDegree`, combined in `theorem_main`): for any singly marked map `(f, ω)` on a compact connected Hausdorff Riemann surface `X` of topological genus `g = TauCeti.surfaceGenus X`, the classifying fibre in `\overline{\mathcal{F}^\bullet(X)}` is finite and has cardinality at most `(2g - 2).choose d * (2g - 1) ^ (d - 1)`.
- **Statement note (Section 1.3)**: see `## Formalization Notes` for the sharp inequality replacing the strict equality stated for the divisor fibre cardinality in the remark after Theorem 1.1 (`main.tex`, line 123), together with a concrete genus-3 counterexample on the smooth projective Fermat quartic (`erratum_divisorFibre_card_lt_choose`).

## Module Map

All declarations live in `namespace Papers.arxiv_2201_09289` and are re-exported by `Papers/arxiv-2201.09289.lean`:

- `Papers/arxiv-2201.09289/MarkedMaps.lean` (Sections 1.1–1.3, 3.1): `SurjectiveRiemannMap`, `MarkedMap₁`, `MarkedMap₂`, isomorphism quotients (`MapIsoClass`, `MarkedIsoClass₁`, `MarkedIsoClass₂`), unconditional surjectivity of `forget₁₀` and `forget₂₁`, the classifying diagram (`classifyingMap₁`, `classifyingMap₂`, `classifyingDiagram_comm`), equivalence `MarkedEquiv₂`, invariance of vanishing order (`MarkedEquiv₂.vanishingOrder_eq`), and fibre types `EquivFibre₁` / `EquivFibre₂`.
- `Papers/arxiv-2201.09289/CommonFibres.lean` (Section 2): `symFiberMap`, `symFiberMap_injective`, `divisorPullback_ofPoint_eq_iff_fiberMultiset_eq`, and biholomorphic rigidity from infinitely many common fibres (`exists_biholomorph_of_infinite_common_fibres`).
- `Papers/arxiv-2201.09289/LocalCoord.lean` (Sections 3.2–3.3, local theory): normalized local charts `NormalizedChart` with `ω = d(w^{n+1})` (`exists_normalizedChart`), uniqueness up to `(n + 1)`-th roots of unity, local ratio constants `localRatio`, chart-change and composition laws, and the local isomorphism criterion (`markedIso₂_of_localRatio_eq_one`, `markedIso₂_of_localRatio_const`).
- `Papers/arxiv-2201.09289/Ratio.lean` (Sections 3.2–3.3, global theory): `RatioQuotient`, `card_ratioQuotient`, canonical fibre listings (`effectiveDivisorListing`, `fibreListing`), global ratio invariant (`markedRatioAt`, `markedRatio`, `classRatio`), triviality on isomorphic maps, multiplicativity, isomorphism invariance, and rigidity (`markedRatioAt_eq_one_iff`, `classRatio_eq_one_iff`).
- `Papers/arxiv-2201.09289/FibreBounds.lean` (Sections 4 and 1.3): injectivity of the ratio correspondence (`equivFibre₂_injective_classRatio`), Theorem 1.1 `(ii)` (`theorem_part_ii`), sharp combinatorial subdivisor bound (`card_effectiveSubdivisors_le_choose`, `card_effectiveSubdivisors_eq_choose_of_reduced`), and canonical-degree form of Theorem 1.1 `(i)` (`theorem_part_i_of_canonicalDegree`).
- `Papers/arxiv-2201.09289/MonodromySign.lean`: covering monodromy sign proof of evenness of the ramification degree (`even_ramificationDegree_aux`) for finite holomorphic maps `X → ℙ¹`.
- `Papers/arxiv-2201.09289/MainTheorem.lean` (Section 1.3): existence of a nonconstant meromorphic sphere map when `2 ≤ dim_ℂ H^{1,0}(X)`, unconditional canonical-divisor degree identity `WeilDivisor.degree K = 2 * TauCeti.surfaceGenus X - 2` (`degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two`), Theorem 1.1 `(i)` (`theorem_part_i`), and combined Theorem 1.1 (`theorem_main`).
- `Papers/arxiv-2201.09289/Witness.lean`: concrete genus-3 compact Riemann surface `FermatQuartic` (`X₀⁴ + X₁⁴ + X₂⁴ = 0` in `ℂℙ²`) instantiating `SurjectiveRiemannMap`, `MarkedMap₁`, `MarkedMap₂`, `surfaceGenus_fermatQuartic`, and `theorem_main` non-vacuously (`witnessMarkedMap₂_theorem_main`), together with the counterexample `erratum_divisorFibre_card_lt_choose` for Section 1.3.
