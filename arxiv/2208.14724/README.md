# Monadic Expressions and their Derivatives (`arXiv:2208.14724v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Samira Attou, Ludovic Mignot, Clément Miklarz, and
Florent Nicart, *"Monadic Expressions and their Derivatives"* (`arXiv:2208.14724v1`, DOI
`10.4204/EPTCS.367.4`, NCMA 2022).

## Overview and Module Structure

All declarations live under `namespace Papers.arxiv_2208_14724` across the standalone modules
under [`Papers/arxiv_2208_14724/`](Papers/arxiv_2208_14724/):

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| [`Series.lean`](Papers/arxiv_2208_14724/Series.lean) | §2 (Examples 1–3) | `StarredSemiring`, `FormalSeries A K`, explicit factorization star, `liftN`, and the `Option`, `SetM`, `FinsetM`, and `LinComb K` monads |
| [`Expressions.lean`](Papers/arxiv_2208_14724/Expressions.lean) | §3 (Defs. 1–4, Prop. 1, Ex. 4) | `MonadicExpr M A`, `extDist`, `starNull`, `partNull`, `ProperExpr M A`, formal series semantics, Proposition 1, and quotient semiring `SeriesExpr M A` |
| [`Operad.lean`](Papers/arxiv_2208_14724/Operad.lean) | §4 & §7 | Nonsymmetric `Operad`, partial composition `pcomp`, `endOperad K`, `endPcomp_seq_assoc`, `endPcomp_par_assoc`, `OperadModule`, and `GradMod O` |
| [`Supports.lean`](Papers/arxiv_2208_14724/Supports.lean) | §4 | `StrictMonadicSupport`, `ExpressiveSupport`, `maybeSupport`, `finsetSupport`, `linCombSupport`, and strict right-semimodule counterexamples |
| [`Derivatives.lean`](Papers/arxiv_2208_14724/Derivatives.lean) | §5 & §6 (Defs. 5–6, Prop. 2, Thm. 1, Exs. 5–6) | `derivChar`, Proposition 2, `derivWord`, Theorem 1, `RegularExpression` bridge, `TwoChar`, `extDistExpr`, and Examples 5–6 |
| [`Automata.lean`](Papers/arxiv_2208_14724/Automata.lean) | §6 | `CatAutomaton`, exact equivalences with complete DFAs, `PartialDFA`, `NFA`, and `WeightedAutomaton`, and soundness of `derivativeAutomaton` |
| [`GradCombCore.lean`](Papers/arxiv_2208_14724/GradCombCore.lean) | §7 | `RawGradComb`, `toOp`, `alpha`, lawful quotient monad `GradComb K`, `GradComb.unitRingEquiv`, and `gradCombSupport` |
| [`GradComb.lean`](Papers/arxiv_2208_14724/GradComb.lean) | §7 (Exs. 7–8, Fig. 2) | Example 7 (`extDistFiniteAutomaton` and `derivativeAutomaton` simulation) and Example 8 (infinite derivated-term states in `GradComb ℕ`) |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2208_14724.*`) |
| :--- | :--- |
| Starred semiring & formal series (`main.tex:193-253`, Eq. (1)) | `StarredSemiring`, `FormalSeries`, `FormalSeries.applyOp`, `FormalSeries.star_coeff_eq_factorization_sum`, `FormalSeries.star_eq_one_add_mul` |
| Examples 1–3 (`Maybe`, `Set`, `LinComb(𝕂)`, `main.tex:271-322`) | `Option`, `SetM`, `FinsetM`, `LinComb`, `LinComb.instLawfulMonad`, `LinComb.scalarRingEquiv` |
| `n`-ary monadic lift (`main.tex:331-336`) | `liftN`, `liftN_option_some`, `liftN_option_isSome_iff` |
| Definition 1 (`M`-monadic expressions, `main.tex:355-366`) | `MonadicExpr` |
| Example 4 (`ExtDist`, `main.tex:368-371`) | `extDist`, `extDist_apply` |
| Definition 2 (starred nullability, `main.tex:378-395`) | `MonadicExpr.starNull`, `ProperExpr.starNull_eq_null` |
| Definition 3 (partial nullability & properness, `main.tex:397-425`) | `MonadicExpr.partNull`, `MonadicExpr.IsProper`, `ProperExpr`, `ProperExpr.null` |
| Definition 4 (associated series & quotient semiring, `main.tex:427-465`) | `MonadicExpr.series`, `ProperExpr.series`, `ProperExpr.weight`, `SeriesExpr` |
| **Proposition 1** (`Null(E) = weight_ε(E)`, `main.tex:472-479`) | `ProperExpr.null_eq_weight_nil` |
| Nonsymmetric operads, `endOperad`, & modules (`main.tex:504-554`) | `Operad`, `Operad.pcomp`, `endOperad`, `endPcomp_seq_assoc`, `endPcomp_par_assoc`, `OperadModule` |
| Monadic & expressive supports (`main.tex:561-580`, Eqs. (2)–(7)) | `StrictMonadicSupport`, `ExpressiveSupport`, `StrictMonadicSupport.toExpressiveSupport` |
| Concrete supports (`Maybe`, `Set`, `LinComb(𝕂)`, `main.tex:584-676`) | `maybeSupport`, `finsetSupport`, `linCombSupport` |
| Definition 5 (symbol derivative `d_a`, `main.tex:685-713`) | `derivChar` |
| **Proposition 2** (`weight_{aw}(E) = d_a(E) >>= weight_w`, `main.tex:715-737`) | `weight_cons_eq_derivChar_bind` |
| Definition 6 (word derivative `d_w`, `main.tex:740-746`) | `derivWord`, `derivWord_append` |
| **Theorem 1** (`weight_w(E) = d_w(E) >>= Null`, `main.tex:750-759`) | `weight_eq_derivWord_bind_null` |
| Classical regular-expression equivalence (`main.tex:761-766`) | `ofProperRegex`, `ofProperRegex_weight_iff`, `ofProperRegex_derivWord_iff_rmatch` |
| Example 5 (`ExtDist` weights `aaa ↦ 3`, `aab ↦ 0`, `main.tex:769-781`) | `extDistExpr`, `extDistExpr_weight_aPow`, `extDistExpr_weight_aaa`, `extDistExpr_weight_aab` |
| Categorical automata & Kleisli correspondences (`main.tex:795-837`) | `CatAutomaton`, `CatAutomaton.transWord_append`, `ofDFA_weight_iff`, `partialDFAEquiv`, `ofPartialDFA_weight_iff`, `nfaEquiv`, `ofNFA_weight_iff`, `weightedAutomatonEquiv`, `ofWeightedAutomaton_weight` |
| Derivative automaton construction (`main.tex:838-840`) | `derivativeAutomaton`, `derivativeAutomaton_transWord`, `derivativeAutomaton_weight` |
| Example 6 (infinitude of `LinComb(ℕ)` derivatives & terms, `main.tex:843-852`) | `extDistDerivTerm`, `extDistExpr_derivWord_aPow_eq`, `extDistDerivTerm_series`, `extDistExpr_derivWord_infinite`, `extDistExpr_derivTerms_infinite`, `extDistExpr_derivSeriesTerms_infinite` |
| Graded module monad `GradMod(𝕆)` (`main.tex:943-957`) | `GradMod`, `GradMod.instLawfulMonad`, `GradMod.operadModule` |
| `GradComb(𝕆, 𝕂)` & expressive support (`main.tex:960-1017`) | `RawGradComb`, `toOp`, `alpha`, `GradComb`, `GradComb.instLawfulMonad`, `GradComb.unitRingEquiv`, `gradCombSupport`, `gradCombSupport_opAct_liftOp`, `derivChar_gradCombToExp` |
| Example 7 & Figure 2 (`GradComb(ℕ)` weights & 7-state automaton, `main.tex:1018-1143`) | `extDistGCExpr`, `extDistGCExpr_weight`, `extDistGCExpr_derivWord_aaa_null`, `extDistGCExpr_derivWord_aab_null`, `extDistFiniteAutomaton`, `extDistFiniteAutomaton_weight`, `stateGC7`, `stateSeries8_injective`, `extDistSinkAutomaton`, `extDistSinkAutomaton_simulates_derivativeAutomaton`, `extDistSinkAutomaton_omitSink_weight`, `extDistFiniteAutomaton_state_weight`, `extDistFiniteAutomaton_accessible` |
| Example 8 (`F = E · c*` infinite derivated terms, `main.tex:1147-1154`) | `ThreeChar`, `extDistMulStarC`, `extDistMulStarCTerm`, `extDistMulStarC_derivWord_aPow_weight`, `extDistMulStarCTerm_null`, `extDistMulStarCTerm_series_infinite`, `extDistMulStarC_derivWord_infinite`, `extDistMulStarC_derivWord_aPow_eq`, `extDistMulStarC_derivTerms_infinite`, `extDistMulStarC_derivSeriesTerms_infinite` |

## Upstream Libraries Used

This formalization builds directly on `Mathlib` without duplicating upstream carriers:
`Mathlib.CategoryTheory.Category.KleisliCat`, `Mathlib.CategoryTheory.Types.Basic`,
`Mathlib.Computability.RegularExpressions`, `Mathlib.Computability.DFA`,
`Mathlib.Computability.NFA`, `Mathlib.Data.Set.Functor` (`SetM`), and
`Mathlib.Data.Finsupp.{Defs,Basic,Single}`.

## Formalization Notes

During formalization of `arXiv:2208.14724v1`, three local statements in `main.tex` were
verified to require minor sharpenings; each is documented with a compiling counterexample and
the repaired theorem under standard Lean axioms:

1. **Operad parallel associativity index condition (`main.tex:513`, `arXiv:2208.14724v1`)**:
   The parallel associativity axiom is stated for $0 < j' \le j \le m$. At $j' = j$, the
   equality fails even in the endomorphism operad over $\mathbb{N}$
   (`Papers.arxiv_2208_14724.endOperad_parallel_assoc_le_false`). Under the standard strict
   inequality $0 < j' < j \le m$, parallel associativity holds as expected
   (`Papers.arxiv_2208_14724.endPcomp_par_assoc`).

2. **Strict right-semimodule laws and action orientation in expressive supports
   (`main.tex:566-578, 591-676`, `arXiv:2208.14724v1`)**:
   - On the unquotiented concrete carriers `Option`, `FinsetM`, and `LinComb`, the strict
     right-semimodule identities (`m ⋉ 0 = 0̲` for `Maybe`, right distributivity of `⋉` over
     `+` for `Finset`/`LinComb`, and right distributivity of `◁` over `+` for `LinComb`) do
     not hold literally even after quotienting expressions by series equivalence
     (`Papers.arxiv_2208_14724.maybeSupport_rmul_zero_ne`,
     `Papers.arxiv_2208_14724.finsetSupport_rmul_add_ne`,
     `Papers.arxiv_2208_14724.linCombSupport_rmul_add_ne`,
     `Papers.arxiv_2208_14724.linCombSupport_rsmul_add_ne`). Every concrete support satisfies
     all expressive-support laws `ExpressiveSupport` (Equations (2)–(7)), which follow from
     `StrictMonadicSupport` (`Papers.arxiv_2208_14724.StrictMonadicSupport.toExpressiveSupport`)
     and suffice directly for Proposition 2, Theorem 1, and `derivativeAutomaton_weight`.
   - In Equations (5)–(6) (`main.tex:577-578`), the argument positions of `▷` and `◁` are
     swapped relative to `main.tex:567-568`, `main.tex:669-670`, Definition 5
     (`main.tex:706-707`), and `main.tex:1005-1007`. `ExpressiveSupport` uses the consistent
     orientation `▷ : M(1) × M(Exp) → M(Exp)` and `◁ : M(Exp) × M(1) → M(Exp)`.

3. **`GradComb(𝕆, 𝕂)` right monad identity and multiplicative unit (`main.tex:979-1000`,
   `arXiv:2208.14724v1`)**:
   - On the raw composite `RawGradComb K S = GradMod (endOperad K) (LinComb K S)`, the right
     monad identity `rawBind m rawPure = m` fails because `alpha` folds linear coefficients into
     the outer operation (`Papers.arxiv_2208_14724.rawGradComb_bind_pure_ne`). Quotienting
     `RawGradComb K S` by evaluation equivalence yields `GradComb K`, which is a lawful monad
     (`Papers.arxiv_2208_14724.GradComb.instLawfulMonad`) with
     `GradComb K PUnit ≃+* (K → K)` (`Papers.arxiv_2208_14724.GradComb.unitRingEquiv`).
   - Under pointwise operadic multiplication (`main.tex:992-993, 1015`), the element
     `1 = (id, (1, ⊤))` (`main.tex:997`) evaluates to `x ↦ x` and fails `1 * 1 = 1`
     (`Papers.arxiv_2208_14724.gradComb_paperOne_mul_ne`). The multiplicative unit of the
     semiring `GradComb K PUnit` is the constant-`1` operation `GradComb.const 1`, while
     `GradComb.evalAtOne` evaluates both to `1 : K`.

## Source & Attribution

- **Title**: *Monadic Expressions and their Derivatives*
- **Author(s)**: Samira Attou, Ludovic Mignot, Clément Miklarz, Florent Nicart
- **Copyright**: Copyright © 2022 Samira Attou, Ludovic Mignot, Clément Miklarz, Florent Nicart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14724 (`arXiv:2208.14724v1`); DOI: https://doi.org/10.4204/EPTCS.367.4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
