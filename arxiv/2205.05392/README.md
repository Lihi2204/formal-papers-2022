# Algebraic Presentation of Semifree Monads (`arXiv:2205.05392v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Algebraic Presentation of Semifree Monads* by Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis (`arXiv:2205.05392v1`).

## Formalization Notes

The following mathematical discrepancy was found when formalizing Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, *Algebraic Presentation of Semifree Monads*, `arXiv:2205.05392v1`.

### 1. Missing non-degeneracy hypothesis in Section 5, Lemma 18

- **Source location**: Section 5, Lemma 18 (`main.tex`, lines 1802–1804) and Appendix (`appendix.tex`, lines 1246–1329), in `arXiv:2205.05392v1`.
- **Published statement**: *"Given a category $\mathcal{C}$ with finite coproducts, the semifree endofunctor $(-)^s : \mathbf{Mon}(\mathcal{C}) \to \mathbf{Mon}(\mathcal{C})$ is not pointed."*
- **Note**: The proof in `appendix.tex` works in $\mathbf{Set}$ using the terminal monad $\mathbf{1}$ (mapping every object to a terminal object $1$) and notes that the monad-morphism unit axiom $\tau_{\mathbf{1}, X} \circ !_X = \mathrm{inl}_{X, 1}$ fails when $\tau_{\mathbf{1}, X} = \mathrm{inr}_{X, 1}$. As stated for an arbitrary category $\mathcal{C}$ with finite coproducts, however, the statement omits two hypotheses required for that argument: (i) the existence of a terminal object $1$, and (ii) a non-degeneracy condition ensuring that $\mathrm{inl}_{X, 1} \neq \mathrm{inr}_{X, 1} \circ !_X : X \to X \amalg 1$ for at least one object $X \in \mathcal{C}$. In fact, whenever $\mathcal{C}$ is a thin category (a preorder category) with binary coproducts, every parallel pair of morphisms is equal, so $\tau_{M, X} := \mathrm{inr}_{X, MX} : MX \to X \amalg MX$ automatically satisfies naturality and both monad-morphism axioms, making $(-)^s$ a pointed endofunctor on $\mathbf{Mon}(\mathcal{C})$. This occurs even in categories with finite coproducts, a terminal object, and multiple non-isomorphic objects (such as the two-object preorder category `Bool` with $\mathrm{false} \le \mathrm{true}$).
- **Formalized counterexamples** (in `Papers/arxiv_2205_05392/IdealMonadsAndComonad.lean`):
  - `isPointed_semifreeMonadFunctor_of_isThin`: for any thin category `C` with binary coproducts, `IsPointedEndofunctor (semifreeMonadFunctor C)` holds.
  - `semifreeMonadFunctor_isPointed_punit` (with `hasFiniteCoproducts_punit`): on the single-object category `Discrete PUnit`, which has finite coproducts, `semifreeMonadFunctor` is pointed.
  - `semifreeMonadFunctor_isPointed_bool` (with `hasFiniteCoproducts_bool` and `false_not_iso_true_bool`): on the two-object preorder category `Bool` (`false ≤ true`, `false ≇ true`), which has finite coproducts and a terminal object, `semifreeMonadFunctor Bool` is pointed.
- **Sharp amended statements** (in `Papers/arxiv_2205_05392/IdealMonadsAndComonad.lean`):
  - `not_isPointed_semifreeMonadFunctor`: for any category `C` with finite coproducts and a terminal object `⊤_ C`, if there exists an object `X : C` such that `(coprod.inl : X ⟶ X ⨿ ⊤_ C) ≠ terminal.from X ≫ coprod.inr`, then `¬ IsPointedEndofunctor (semifreeMonadFunctor C)`.
  - `not_isPointed_semifreeMonadFunctor_type`: instantiates the sharp theorem on `Type u₁` (recovering the $\mathbf{Set}$ case proved in the Appendix).

## Source & Attribution

- **Title**: *Algebraic Presentation of Semifree Monads*
- **Author(s)**: Aloïs Rosset, Helle Hvid Hansen, Jörg Endrullis
- **Copyright**: Copyright © 2022 Aloïs Rosset, Helle Hvid Hansen, Jörg Endrullis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05392 (`arXiv:2205.05392v1`); arXiv cs.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2205_05392`.
- **Coverage**: All compiled definitions, lemmas, theorems, and examples across Sections 2–5 and the Appendix of `arXiv:2205.05392v1` are formalized. Uncompiled `\begin{comment}` and `%`-commented draft examples in the source TeX (`ex:maybe`, `ex:semigroup`, `ex:distribution`, `reader`, and `lem:inr_coalgebra_over_semifree_comonad`) are excluded.
- **Note**: Section 5, Lemma 18 is stated in `arXiv:2205.05392v1` for an arbitrary category $\mathcal{C}$ with finite coproducts, without the non-degeneracy hypothesis needed to rule out thin categories (such as the one-object category or the two-object preorder category `Bool`). Both compiling counterexamples and the sharp amended statement (holding for every category with finite coproducts, a terminal object, and an object $X$ with $\mathrm{inl} \neq \mathrm{inr} \circ !_X : X \to X \amalg 1$, including `Type u`) are proved in `IdealMonadsAndComonad.lean` and documented in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Paper sections / labels | Main formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_05392.lean` | Umbrella | Publicly imports all eight leaf modules. |
| `UniversalAlgebra.lean` | Sec. 2.1–2.2, `lem:homom_by_nat_of_mu` | Algebraic signatures (`Signature`), terms (`Term`), `SigAlgebra`, equational deduction (`Derives`) and soundness (`Derives.sound`), `AlgTheory`, `TheoryAlgebra`, free algebra monad (`freeMonad`), `IsAlgebraicPresentation`, and `freeMonadMuHom` / `freeMonadMapHom`. |
| `MonadsAndSemialgebras.lean` | Sec. 2.2–2.3, `lem:free_object_preserve_by_concrete_isom`, `lem:isom_monads_iff_isom_algebras_cats`, `def:semifree_monad`, `lem:semifree_construction_is_a_functor`, `lem:monads_isomorphic_imply_semifree_monads_isomorphic` | `Semialgebra`, `ConcreteCategoryIso`, `IsFreeObject` preservation, equivalence of monad isomorphisms with concrete algebra-category isomorphisms, `semifreeMonad`, `semifreeMonadFunctor`, `semifreeMonadIso`, and the concrete isomorphism `semialgebraConcreteIsoSemifreeAlgebra` between `M`-semialgebras and `Mˢ`-algebras. |
| `SemifreeTheory.lean` | Sec. 2.2 & Sec. 3, `lem:alg-pres-equiv`, `def:Sigmas_Es`, `lem:generalisation_eq_23`, `lem:deduction_tree_adaptation`, `lem:formula_a_opX` | `isAlgebraicPresentation_iff_concreteCategoryIso`, the semifree theory `semifreeTheory` (`(Σˢ, Eˢ)`), generalized equations (`derives_semifree_generalisation2/3`, `eval_semifree_generalisation`), equational deduction tree adaptation (`deduction_tree_adaptation`), and `formula_a_opX`. |
| `MainTheorem.lean` | Sec. 3.1–3.2, `lem:G_H_inverses`, `thm:big_theorem`, `thm:conjecture` | Mutually inverse concrete functors `forwardFunctor` (`G`) and `backwardFunctor` (`H`), `semialgebraConcreteIsoSemifreeTheoryAlgebra`, `semifreeTheory_isAlgebraicPresentation_freeMonad`, and the main theorem `semifreeTheory_isAlgebraicPresentation`. |
| `IdealMonadsAndComonad.lean` | Sec. 5, `def:ideal_monad`, `lem:analogue_semialgebra_algebra_for_ideal_monads`, `lem:semifree_construction_not_pointed_endofunctor`, `lem:copointed_endofunctor` | `IdealMonad`, `semifreeIdealMonad`, `idealMonadAlgebraConcreteIso`, `semifreeIdealMonad_idealAlgebraProp_iff`, counterexamples (`semifreeMonadFunctor_isPointed_punit`, `semifreeMonadFunctor_isPointed_bool`) and adjusted formulation (`not_isPointed_semifreeMonadFunctor`, `not_isPointed_semifreeMonadFunctor_type`), and `semifreeMonadComonad`. |
| `ExamplesAlgebraic.lean` | Sec. 4, `ex:exception`, `ex:list` | General simplification lemmas (`semifree_models_eq_of_depth_pos`, `_var_left`, `_var_right`), exception monad (`exceptionMonad`, `exceptionMonadIsoExceptTypeMonad`, `pointedSetTheory`, `exceptionSemifreeTheory`, retract characterization), and list monad (`listMonad`, `monoidTheory`, `listSemifreeTheory`, `listSemifreeRetractMonoid`). |
| `ExamplesMultisetPowerset.lean` | Sec. 4, `ex:multiset`, `ex:powerset` | Finite multiset monad (`multisetMonad`, `commMonoidTheory`, `multisetSemifreeTheory`, `multisetSemifreeRetractCommMonoid`) and finite powerset monad (`finPowersetMonad`, `joinSemilatticeTheory`, `powersetSemifreeTheory`). |
| `ExamplesStateAndIterated.lean` | Sec. 4, `ex:state`, `ex:id_sn` | Global state monad (`stateMonad`, `stateTheory`, `stateSemifreeTheory`) and iterated semifree identity monads (`iteratedSemifreeId`, `idSemifreeTheory`, `MinMonoid`, `iteratedSemifreeIdIsoWriter`, `MinActionCat`, `iteratedSemifreeIdAlgebraConcreteIsoMinActionCat`). |

## Building

```bash
lake build
```
