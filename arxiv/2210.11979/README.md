# Root closure of ideals (`arXiv:2210.11979`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Root closure of ideals*
- **Author(s)**: Joey Forsman
- **Copyright**: Copyright © 2022 Joey Forsman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.11979 (`arXiv:2210.11979v1`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, lemmas, propositions, theorems, and separation examples compiled in `main.tex` (`arXiv:2210.11979`) are formalized inside `namespace Papers.arxiv_2210_11979` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conjectures.

Two minor formalization generalizations relative to the prose:
- `lem_ex` is stated for any connected `ℕ`-graded `k`-algebra (`ℛ 0 ≤ ⊥`) over a field `k`, with `lem_ex_standardGraded_quotient` providing the quotient-of-standard-graded corollary; both apply seamlessly to weighted-graded (`exc`) and standard-graded (`exb`, `exd`) examples.
- Persistence (`idealSharp_map_le`, `idealBoxedSharp_map_le`, `idealNaturalClosure_map_le`) is proved for an arbitrary ring homomorphism `φ : A →+* B`, covering subring/ring extensions `A ⊆ B` as the case `φ = algebraMap A B`.

## Module Map

- [Papers/arxiv_2210_11979.lean](Papers/arxiv_2210_11979/): top-level re-export of the paper modules.
- [Defs.lean](Papers/arxiv_2210_11979/Defs.lean): definitions of `idealSharpSet`, `idealSharp`, `idealSharpIter`, `idealBoxedSharpSet`, `idealBoxedSharp`, `IsRootClosedIdeal`, `idealRootClosure`, `idealNaturalClosureSet`, and `IsClosureOperation` (with `ClosureOperator (Ideal A)` bridges).
- [ClosureProperties.lean](Papers/arxiv_2210_11979/ClosureProperties.lean): Section 1 remarks/propositions on ring root closure, counterexample showing `idealSharpSet` need not be an ideal (`not_isIdeal_idealSharpSet_cex`), Section 2 properties of `#`, `⊞`, and `♮`, identification of `I^{⊞}` as `idealRootClosure I`, containment chain `I ≤ I^# ≤ I^{⊞} ≤ I^♮ ≤ \overline{I}`, coincidence for monomial ideals (`monomial_closures_eq`), persistence, localization, and colon ideal bounds.
- [ReesRootClosure.lean](Papers/arxiv_2210_11979/ReesRootClosure.lean): `ℕ`-grading of `A[X]`, Section 3 lemmas (`lem_thm_containment`, `lem_thm_rev_containment`), and the Rees algebra root closure theorem (`reesAlgebra_rootClosure_eq`, `reesAlgebra_rootClosure_eq_coeffSubalgebra`, `mem_reesAlgebra_rootClosure_iff`).
- [ExamplesBasic.lean](Papers/arxiv_2210_11979/ExamplesBasic.lean): graded decomposition lemma (`lem_ex`, `lem_ex_standardGraded_quotient`), Example `exa` (`exa_strict`), Example `exb` (`exb_strict`), and non-idempotence of `idealSharp` (`prop_sharp_closure_not_idempotent`, `prop_sharp_closure`).
- [Examples.lean](Papers/arxiv_2210_11979/Examples.lean): Example `exc` (`exc_strict`), Example `exd` (`exd_strict`), and the joint strict-containment summary (`strict_containment_chain`).

Upstream reusable foundations added to `PaperLib` and reused directly:
- `PaperLib.RingTheory.IntegralClosure.RootClosure`: `Subring.rootStep`, `Subring.rootClosureIter`, `Subring.rootClosureUnion`, `Subalgebra` lifts, `Ideal.mem_integralClosureIdeal_of_pow_mem_integralClosureIdeal_pow`, and Roitman's homogeneous root-closure criterion (`Subring.rootClosureUnion_eq_sInf_homogeneous_root`).
- `PaperLib.RingTheory.IntegralClosure.MonomialIdeal`: monomial-power criterion for integral closure over nontrivial commutative rings and Villarreal's characterization over a field (`MvPolynomial.IsMonomialIdeal.integralClosureIdeal_eq_span_field`).

## Source Map

| Compiled source (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition `def-ring` | `Subring.rootStep`, `Subring.rootClosureIter`, `Subring.rootClosureUnion` |
| Section 1 finite-sum Remark & Proposition | `mem_rootStep_iff_finite_sum`, `rootClosureUnion_is_rootClosure` |
| Definition `def-ideal` | `idealSharpSet`, `idealSharp`, `idealSharpIter`, `idealBoxedSharpSet`, `idealBoxedSharp` |
| Section 1 `ℂ[X, Y]` non-ideal Remark | `not_isIdeal_idealSharpSet_cex` |
| Definition `def-ideal-root` | `IsRootClosedIdeal`, `idealRootClosure` |
| Section 1 `I^♮` Definition & Section 2 Proposition | `idealNaturalClosureSet`, `isIdeal_idealNaturalClosureSet`, `idealNaturalClosure` |
| Definition `defi-closure-op` | `IsClosureOperation`, `IsClosureOperation.toClosureOperator` |
| Proposition `prop-sharp-closure` | `prop_sharp_closure_extensional`, `prop_sharp_closure_monotone`, `prop_sharp_closure_not_idempotent`, `prop_sharp_closure` |
| Lemma `lem-contains` | `idealSharp_mul_le`, `idealSharpIter_mul_le`, `idealBoxedSharp_mul_le` |
| Lemma `lem-box-sharp-sharp` | `idealSharp_idealBoxedSharp` |
| Proposition `prop-box-closure` | `isClosureOperation_idealBoxedSharp`, `idealBoxedSharpOperator` |
| Section 2 root-closure Proposition | `isRootClosedIdeal_idealBoxedSharp`, `idealBoxedSharp_eq_idealRootClosure` |
| Lemma `lem-contains-nat` | `idealNaturalClosure_mul_le`, `idealNaturalClosure_pow_le` |
| Lemma `lem-nat-sharp-sharp` | `idealSharp_idealNaturalClosure`, `idealBoxedSharp_idealNaturalClosure` |
| Proposition `prop-nat-closure` | `isClosureOperation_idealNaturalClosure`, `idealNaturalClosureOperator` |
| Remark `rem-containment` | `containment_chain` |
| Remark `rem-monomial` | `integralClosureIdeal_le_idealSharp_of_isMonomialIdeal`, `monomial_closures_eq` |
| Proposition `prop-persistence` | `idealSharp_map_le`, `idealBoxedSharp_map_le`, `idealNaturalClosure_map_le` |
| Proposition `prop-localization` | `map_idealSharp_localization`, `map_idealBoxedSharp_localization`, `map_idealNaturalClosure_localization` |
| Proposition `prop-colon` | `idealSharp_colon_le`, `idealBoxedSharp_colon_le`, `idealNaturalClosure_colon_le` |
| Lemma `lem-thm-containment` | `lem_thm_containment`, `lem_thm_containment_subalgebra` |
| Lemma `lem-thm-rev-containment` | `lem_thm_rev_containment`, `lem_thm_rev_containment_subalgebra` |
| Theorem `thm` | `reesAlgebra_rootClosureUnion_eq`, `reesAlgebra_rootClosure_eq`, `reesAlgebra_rootClosure_eq_coeffSubalgebra`, `mem_reesAlgebra_rootClosure_iff` |
| Example `exa` | `exaIdeal`, `exa_witness`, `exa_strict` |
| Lemma `lem-ex` | `lem_ex`, `lem_ex_standardGraded_quotient` |
| Example `exb` | `ExbRing`, `exbIdeal`, `exb_t_mem_sharp_sharp`, `exb_t_notMem_sharp`, `exb_sharp_ne_sharp_sharp`, `exb_strict` |
| Example `exc` | `ExcRing`, `excIdeal`, `exc_t_mem_natural`, `exc_t_notMem_boxedSharp`, `exc_strict` |
| Example `exd` | `ExdRing`, `exdIdeal`, `exd_a_mem_integralClosure`, `exd_a_notMem_naturalClosure`, `exd_strict` |
| Section `sec-ex` summary | `strict_containment_chain` |
