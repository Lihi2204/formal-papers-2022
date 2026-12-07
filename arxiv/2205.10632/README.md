# Logic of the Ontological Argument

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Slobodan Vujošević** and **Filip D. Jevtić**, *Logic of the Ontological Argument* (`arXiv:2205.10632v1`, `arXiv:2205.10632v1`).

## Formalization Notes

- **Paper**: Slobodan Vujošević and Filip D. Jevtić, *Logic of the Ontological Argument* (`arXiv:2205.10632v1`, https://arxiv.org/abs/2205.10632)

None.

## Source & Attribution

- **Title**: *Logic of the Ontological Argument*
- **Author(s)**: Slobodan Vujošević, Filip D. Jevtić (listed as Filip D. Jevtić, Slobodan Vujošević in arXiv metadata)
- **Copyright**: Copyright © 2022 Slobodan Vujošević, Filip D. Jevtić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10632 (`arXiv:2205.10632v1`, `arXiv:2205.10632v1`; arXiv `math.LO`, submitted 2022-05-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2205_10632.lean` and `Papers/arxiv_2205_10632/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proof system, consequence relation, positive derivation, and countermodel claim in the compiled preprint (`main.tex`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture hypotheses. Section 1 of the preprint consists of historical and philosophical context (Anselm, Descartes, Leibniz, Kant, Hartshorne, and a quotation from Gödel); its formal logical content (Hartshorne's propositional modal formulation and Gödel's second-order $\mathrm{S5}$ formulation) is formalized in full alongside Sections 2 and 3.

All paper-specific declarations are placed in `namespace Papers.arxiv_2205_10632` and build on the relational Kripke semantics (`ModalFormula`, `SetRel`, `ValidInModel`, `ValidOnFrame`) in `PaperLib.Logic.Modal.Correspondence`.

## Paper-to-Lean Module Mapping

| Source section | Lean module | Mathematical content |
|:--- |:--- |:--- |
| Abstract & Section 2 (*Consequence and proof in modal logic*), Section 3 ($\Box$-prefixing in $\mathrm{S5}$) | `Papers/arxiv_2205_10632/ModalConsequence.lean` | Propositional $\mathrm{S5}$ modal calculus ($\mathrm{K}$, $\mathrm{T}$, $4$, and $\Diamond\Box A \to \Box A$ with $\Diamond A \leftrightarrow \neg\Box\neg A$), frame correspondence (`IsS5Frame` $\leftrightarrow$ equivalence relation), local vs. global vs. two-tier semantic consequence (`S5LocalConsequence`, `S5GlobalConsequence`, `S5TwoTierConsequence`), Fitting–Mendelsohn two-part Hilbert derivations and finite two-part proof sequences (`S5GlobalDerivable`, `S5TwoPartDerivable`, `S5LocalDerivable`, `S5FiniteTwoPartProof`), local deduction theorem vs. global failure and consequence collapse under unrestricted local necessitation, strong soundness and canonical-model completeness, and syntactic/semantic equivalence between global assumptions $\Gamma$ and local $\Box$-prefixed assumptions $\Box\Gamma$. |
| Sections 1 & 3 (*Necessitation in Gödel's argument*) | `Papers/arxiv_2205_10632/OntologicalArgument.lean` | Propositional general ontological argument from $\Diamond Q$ and Anselm's principle $Q \to \Box Q$ (global validity, two-world $\mathrm{S5}$ local countermodel, local repair via $\Box(Q \to \Box Q)$, and $\Box(Q \to \Box Q) \leftrightarrow (\Diamond Q \to \Box Q)$); predicate-level analysis and local countermodel for Gödel's three steps $\exists x\,G(x) \to \Box\exists y\,G(y)$, $\Diamond\exists x\,G(x) \to \Diamond\Box\exists y\,G(y)$, and $\Diamond\exists x\,G(x) \to \Box\exists y\,G(y)$; constant-domain second-order $\mathrm{S5}$ modal logic (`SOPredTerm`, `SOModalFormula`, `SOKripkeModel`, `SOGlobalDerivable`, `SOTwoPartDerivable`, `SOLocalDerivable`), closed-theory necessitation transfer, syntactic derivations of Gödel's lemmas and $\Box\exists x_1\,G(x_1)$ globally from `godelAxiomSet` and locally from `necessitatedGodelAxiomSet`, multi-world/multi-individual consistency (`godelConsistentModel`), and local countermodel (`godelLocalCountermodel`) refuting unnecessitated local derivability. |
| Abstract, Section 2 & Section 3 (Cross-section synthesis) | `Papers/arxiv_2205_10632/OntologicalConsequence.lean` | Direct integration of the propositional general ontological argument with `S5GlobalDerivable`, `S5TwoPartDerivable`, `S5LocalDerivable`, `S5FiniteTwoPartProof`, `S5LocalConsequence`, and `S5GlobalConsequence`, proving syntactic and semantic minimality of $\Box(Q \to \Box Q)$ (`s5LocalDerivable_insert_dia_box_iff_necessitatedAnselmPrinciple`); exact closed-theory biconditional `SOGlobalDerivable Γ A ↔ SOLocalDerivable (soBoxSet Γ) A` in second-order $\mathrm{S5}$; sharp partial-necessitation theorems showing `godelAx3` ($\mathcal{P}(G)$) need not be necessitated when `godelStructuralAxiomSet` is necessitated, whereas leaving `godelDefNE` unnecessitated fails even when all seven remaining axioms are necessitated; full modal collapse (`s5_collapse_modalIff_of_unrestricted_local_nec`) and consistent non-vacuity witness (`exists_consistent_s5_collapse_relation`); direct syntactic local derivations and refutations for Gödel's three-step passage from $G(x_0) \to \Box\exists x_1\,G(x_1)$ and $\exists x_0\,G(x_0) \to \Box\exists x_1\,G(x_1)$; Sobel's frame-collapse theorem (`eq_id_of_validInModel_godelAxiomSet`); and a non-degenerate multi-world, multi-individual (`Fin 2` × `Fin 2`) local countermodel (`exists_nontrivial_s5_soKripkeModel_local_godelAxiomSet_not_conclusion`). |
| Umbrella export | `Papers/arxiv_2205_10632.lean` | Re-exports all three modules above. |

## Verification

To build and verify this paper's modules from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2205_10632'
```
