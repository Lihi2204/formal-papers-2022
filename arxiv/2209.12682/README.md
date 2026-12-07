# Formalization of *The last proof of extreme value theorem and intermediate value theorem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies were identified in `main.tex` (`arXiv:2209.12682v1`).

### Standing Conventions Formalized Explicitly

- **Nondegenerate closed intervals (`a < b`)**: Following standard elementary real-analysis convention (as confirmed by the strict subdivision `a = a_0 < a_1 < ... < a_n = b` in the definition of tagged partitions), closed intervals `[a, b]` in `keyLemma`, `keyLemma_of_rightLocal`, and `cousinTheorem` carry the explicit hypothesis `a < b`. In `extremeValueTheorem` and `intermediateValueTheorem`, the degenerate case `a = b` is handled directly so that both theorems hold for all `a ≤ b`.

## Source & Attribution

- **Title**: *The last proof of extreme value theorem and intermediate value theorem*
- **Author(s)**: Claude-Alain Faure
- **Copyright**: Copyright © 2022 Claude-Alain Faure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12682 (`arXiv:2209.12682v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, and proofs in `main.tex` (`arXiv:2209.12682v1`), with zero `sorry`s.

## Mathematical Content & Declaration Map

All declarations live inside `namespace Papers.arxiv_2209_12682`:

1. **Key-Lemma (`Papers/arxiv_2209_12682/KeyLemma.lean`, `main.tex` lines 47–78)**:
   - `IsAdditiveOn`: additivity condition `(A)` (`[r, s] ∈ ℐ` and `[s, t] ∈ ℐ` imply `[r, t] ∈ ℐ`).
   - `HasLeftLocalProperty`: left-neighborhood condition `(L)` on `]a, b]`.
   - `HasRightLocalProperty`: right-neighborhood condition `(R)` on `[a, b[`.
   - `HasWeakRightProperty`: weaker right-extension condition `(r)` on `[a, b[`, together with `HasRightLocalProperty.toWeakRight` (`(R) → (r)`).
   - `reachableSet`: the set `E = {a} ∪ {x ∈ ]a, b] | [a, x] ∈ ℐ}` used in the supremum argument.
   - `keyLemma` and `keyLemma_of_rightLocal`: Faure's Key-lemma concluding `[a, b] ∈ ℐ` on any nondegenerate closed interval `[a, b]` (`a < b`).
   - `keyLemma_nonvacuous_strictWeakRight` and `keyLemma_of_rightLocal_nonvacuous`: unconditional non-degenerate joint-hypothesis witnesses on `[0, 1]` (also witnessing that `(r)` is strictly weaker than `(R)`).

2. **Extreme Value Theorem & Intermediate Value Theorem (`Papers/arxiv_2209_12682/EVTAndIVT.lean`, `main.tex` lines 84–143)**:
   - `evtMaxFamily`, `exists_isMaxOn_Icc`, `exists_isMinOn_Icc`: contradiction proof via the Key-lemma establishing global extrema of continuous functions on `[a, b]`.
   - `extremeValueTheorem` and `extremeValueTheorem_subtype`: Extreme Value Theorem for all `a ≤ b`, both for `ContinuousOn f (Set.Icc a b)` and for `f : Set.Icc a b → ℝ`.
   - `ivtFamily`, `intermediateValueTheorem`, and `intermediateValueTheorem_subtype`: contradiction proof of the Intermediate Value Theorem via the Key-lemma for all `a ≤ b`.

3. **Gauges, Tagged Partitions & Cousin's Theorem (`Papers/arxiv_2209_12682/Cousin.lean`, `main.tex` lines 156–193)**:
   - `IsGaugeOn`: positivity of a gauge `δ : ℝ → ℝ` on `[a, b]`.
   - `TaggedPartition`: abbreviation for the canonical `VariableWiener.TaggedPartition` carrier (`PaperLib.Analysis.BoundedVariation.VariableWiener.TaggedBV`), representing finite strictly increasing subdivisions `a = a_0 < a_1 < ... < a_n = b` with sample tags `x_i ∈ [a_{i-1}, a_i]`, together with `appendTaggedPartition`.
   - `IsFinePartition`, `isFinePartition_single`, `isFinePartition_append`: `δ`-fineness condition `[a_{i-1}, a_i] ⊆ [x_i - δ(x_i), x_i + δ(x_i)]`.
   - `cousinFamily`, `cousinTheorem`, `cousinTheorem_subtype`: existence of a `δ`-fine tagged partition of `[a, b]` (`a < b`) proved via the Key-lemma.
   - `cousinTheorem_nonvacuous`: unconditional non-degenerate witness on `[0, 1]` with the non-constant gauge `δ x = (x + 1) / 8`, showing existence of a `δ`-fine partition with `2 ≤ P.n`.
