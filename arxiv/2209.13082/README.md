# Static Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xinyu Wang and Momoka Fujieda, *Static Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics* (`arXiv:2209.13082v1`).

## Formalization Notes

Source formalized: Xinyu Wang and Momoka Fujieda, *Static Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics* (`arXiv:2209.13082v1`).

None.

## Source & Attribution

- **Title**: *Static Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics*
- **Author(s)**: Xinyu Wang, Momoka Fujieda
- **Copyright**: Copyright © 2022 Xinyu Wang, Momoka Fujieda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13082 (`arXiv:2209.13082v1`); arXiv cs.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, the complete mathematical theory of dual epistemic and argument Kripke models developed in `arXiv:2209.13082v1`:

1. **Dual Modal Languages and Kripke Semantics (Section 2)**:
   - Mutually dual modal languages `EpistemicFormula` ($\varphi ::= p \mid \neg \varphi \mid (\varphi \land \psi) \mid \mathcal{K}_i \varphi$) and `ArgumentFormula` ($\xi ::= i \mid \neg \xi \mid (\xi \land \zeta) \mid \mathcal{A}_p \xi$), derived connectives, formula depth, and the atom-literal modal fragment `EpistemicFormula.IsAtomLiteralModal`.
   - Epistemic Kripke models `EpistemicKripkeModel` with the $\mathbf{S5}$ equivalence-relation condition `IsS5`, argument Kripke models `ArgumentKripkeModel` with the irreflexivity condition `IsIrrefl` on attack relations $A(p)$, and Tarskian satisfaction relations `Satisfies`.
   - Formal characterization of the defeat (overruling) formula $\mathcal{A}_p \neg i$ in `ArgumentKripkeModel.satisfies_defeat_iff` (Subsection 7.1).

2. **Bidirectional Model Generation (Sections 3–4)**:
   - **Knowledge-to-argumentation (`generatedArgumentModel`)**: given $(\mathfrak{M}, s)$, arguments are nonempty subsets `NonemptySet S`, attacks `mediumAttackRel` follow the medium attack relation across pure-$p$, pure-$\neg p$, and mixed attitudes, and availability `epistemicAvail` consists of nonempty supersets of agent $i$'s epistemic equivalence class $[s]_i$. The generated argument Kripke model is proven irreflexive (`isIrrefl_generatedArgumentModel`).
   - **Preorder ultrafilters and argumentation-to-knowledge (`generatedEpistemicModel`)**: arguments carry the attack-power preorder `ArgumentKripkeModel.attackLe` (`ArgumentCarrier`), whose Kunen–Jech filters and maximal proper filters (preorder ultrafilters) are formalized both in general (`PaperLib/Order/PreorderUltrafilter.lean`) and on argument models (`ArgumentKripkeModel.IsArgFilter`, `ArgumentKripkeModel.IsArgUltrafilter`). Model nontriviality (`IsNontrivial`) is proven equivalent to the existence of preorder ultrafilters (`nonempty_ultrafilterSet_iff`) and to the failure of downward directedness (`isNontrivial_iff_exists_no_lower_bound`). For any nontrivial argument Kripke model $\mathfrak{N}$ and current argument $W_0$, `generatedEpistemicModel N W₀` is proven to be an $\mathbf{S5}$ epistemic Kripke model (`isS5_generatedEpistemicModel`).

3. **Worked Examples and Diagrams (Sections 3 & 5)**:
   - Complete formalization of the three-world epistemic model `example1Model` and its seven-argument generated argument model `ex1GenArg`, including exact agent-availability characterizations and verification of all 14 directed/bidirectional attack edges in the source diagram (`ex1GenArg_diagram_attacks`).
   - Complete formalization of the "Running for the Mayor" debate: the three-argument model `mayorArgumentModel`, its Hasse diagram (`mayorArgumentModel_attackLe_hasse`), the exact classification of its two preorder ultrafilters $\{A_1, A_2\}$ and $\{A_1, B\}$ (`mayorArgumentModel_isArgUltrafilter_iff`, `mayorWorld_eq_alice_or_bob`), and the generated $\mathbf{S5}$ epistemic model `mayorEpistemicModel` showing that Alice knows $q$ while Bob does not (`mayorEpistemicModel_satisfies_knowledge`).

4. **Duality Theorem and Sharpness (Section 6)**:
   - For the doubly generated epistemic Kripke model `iteratedEpistemicModel M s` ($\mathfrak{M}_{gg}$), singleton arguments $\{t\}$ have no strictly stronger arguments (`no_strictly_stronger_than_singleton`), subset inclusion implies attack-power dominance (`attackLe_of_subset`), and when $\mathfrak{N}_g(\mathfrak{M}, s)$ is nontrivial, each world $t$ defines a principal argument ultrafilter `principalUltrafilter M s hN t` ($\tau(t)$).
   - Under the normalization $\forall p \in P,\; s \in F(p)$, atomic satisfaction is preserved (`satisfies_iterated_atom_iff`), $E(i)$-transitions push forward (`rel_principalUltrafilter_of_rel`, Zig lemma), $E'(i)$-transitions lift atomic truth and falsity back (`lemma_zag`, Zag lemma), and the **Duality Theorem** (`duality_atomLiteralModal`) proves $\mathfrak{M}, s \models \varphi \iff \mathfrak{M}_{gg}(\mathfrak{M}, s), \tau(s) \models \varphi$ for every formula $\varphi$ in `EpistemicFormula.IsAtomLiteralModal`.
   - Concrete 4-world models establish joint non-vacuity (`exists_duality_witness`) and sharpness of the syntactic fragment restriction against nested modalities $\mathcal{K}_a \mathcal{K}_b p$ (`exists_not_duality_nested_know`) and non-atomic propositional modal bodies $\mathcal{K}_a (p \to q)$ (`exists_not_duality_imp_know`).

*Scope note*: Every formal definition, proposition, lemma, theorem, example, and diagram in `arXiv:2209.13082v1` is formalized. Section 1 (Introduction), Subsections 7.2–7.4 (informal model-expansion proposals, game-theoretic sketch, and philosophical discussion of Maxwell's demon), and Section 8 (Concluding Remarks) consist of discursive commentary without additional formal theorems.

## Module Structure & Source Correspondence

| Module | Source Section / Labels | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/Order/PreorderUltrafilter.lean` | Preorder filter & ultrafilter background (Section 4) | `Order.PFilter.IsPreorderUltrafilter`, `Order.PFilter.PreorderUltrafilter`, `Order.PFilter.nonempty_preorderUltrafilter_iff_not_isCodirectedOrder`, `Ultrafilter.nonemptySetPreorderUltrafilterEquiv` |
| `Papers/arxiv_2209_13082/Defs.lean` | Section 2 & Subsection 7.1 | `EpistemicFormula`, `ArgumentFormula`, `EpistemicFormula.IsAtomLiteralModal`, `EpistemicKripkeModel`, `EpistemicKripkeModel.IsS5`, `ArgumentKripkeModel`, `ArgumentKripkeModel.IsIrrefl`, `Satisfies`, `ArgumentKripkeModel.satisfies_defeat_iff` |
| `Papers/arxiv_2209_13082/Generation.lean` | Sections 3–4 | `NonemptySet`, `mediumAttackRel`, `epistemicAvail`, `generatedArgumentModel`, `isIrrefl_generatedArgumentModel`, `ArgumentKripkeModel.attackLe`, `ArgumentCarrier`, `ArgumentKripkeModel.IsArgUltrafilter`, `ArgumentKripkeModel.IsNontrivial`, `generatedEpistemicModel`, `isS5_generatedEpistemicModel` |
| `Papers/arxiv_2209_13082/Duality.lean` | Section 6 | `iteratedEpistemicModel`, `no_strictly_stronger_than_singleton`, `attackLe_of_subset`, `principalUltrafilter`, `satisfies_iterated_atom_iff`, `rel_principalUltrafilter_of_rel`, `lemma_zag`, `duality_atomLiteralModal`, `exists_duality_witness`, `exists_not_duality_nested_know`, `exists_not_duality_imp_know` |
| `Papers/arxiv_2209_13082/Examples.lean` | Sections 3 & 5 | `example1Model`, `ex1GenArg`, `ex1GenArg_diagram_attacks`, `mayorArgumentModel`, `mayorArgumentModel_attackLe_hasse`, `mayorWorld_eq_alice_or_bob`, `mayorEpistemicModel`, `mayorEpistemicModel_satisfies_knowledge` |
| `Papers/arxiv_2209_13082.lean` | Root umbrella | Re-exports all paper modules above |

## Building

From the repository root:

```bash
lake build
```
