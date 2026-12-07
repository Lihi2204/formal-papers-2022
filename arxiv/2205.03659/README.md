# Formalization of arXiv:2205.03659 (*Mechanising Gödel-Löb Provability Logic in HOL Light*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Marco Maggesi and Cosimo Perini Brogi, *Mechanising Gödel-Löb provability logic in HOL Light* (`arXiv:2205.03659v2`, `GL2.tex`).

1. **Omitted Unused Ambient Hypotheses in `Completeness.lean`**: In Sections 4.2–4.3 of `GL2.tex`, `ACCESSIBILITY_LEMMA` includes ambient hypotheses $\neg(\mathbb{GL} \vdash p)$ and an auxiliary maximal consistent list `M` containing $\neg p$, and `GL_truth_lemma` includes $\neg(\mathbb{GL} \vdash p)$. Neither proof uses these assumptions, so `GLForm.accessibility_lemma` and `GLForm.gl_truth_lemma` omit them and establish strictly more general statements.
2. **List-Membership Inclusion in `GLForm.extend_maximalConsistent`**: In Section 4.2 of `GL2.tex`, `EXTEND_MAXIMAL_CONSISTENT` uses HOL Light's `X SUBLIST M` to denote list-membership inclusion ($\forall q,\ q \in X \to q \in M$), which we formalize directly as `∀ q ∈ X, q ∈ M` (appropriate because `X` is not assumed duplicate-free whereas `M` satisfies `M.Nodup`).
3. **Companion Reflection-Variant Countermodel in `Examples.lean`**: In Section 6.3 of `GL2.tex`, both the prose display and the HOL Light invocation state the reflection principle $\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \Box \neg p)$, refuted by the 3-world `IsITF` countermodel `{w, y, y'}` (`GLForm.reflectionPrincipleTree`, `GLForm.reflectionPrinciple_countermodel`, `GLForm.reflectionPrinciple_not_glProves`, and `GLForm.the_gl_countermodel_spec`). For completeness, `Examples.lean` also includes verified checks for the related non-theorem $\Box(\Box p \lor \Box \neg p) \to (\Box p \lor \neg \Box \neg p)$, proving that `reflectionPrincipleTree` satisfies it (`GLForm.erratum_section63_threeWorld_holds_prose_formula`) while the minimal 2-world `IsITF` countermodel `w ↦ y` with `y ⊭ p` refutes it (`GLForm.erratumTwoWorldTree`, `GLForm.erratum_section63_prose_formula_not_glProves`).

## Source & Attribution

- **Title**: *Mechanising Gödel-Löb provability logic in HOL Light* (published in *Journal of Automated Reasoning* 67.3 (2023): 29)
- **Authors**: Marco Maggesi and Cosimo Perini Brogi
- **Copyright**: Copyright © 2022–2023 Marco Maggesi and Cosimo Perini Brogi
- **Source**: [`arXiv:2205.03659v2`](https://arxiv.org/abs/2205.03659) (DOI: `10.1007/s10817-023-09677-z`; LaTeX source `GL2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind under Section 5 of the CC BY 4.0 license ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation & Modifications Notice**: This Lean 4 formalization (`Papers/arxiv_2205_03659/*.lean` and `README.md`) is an AI-generated adaptation translating and formalizing the definitions, theorems, proof search procedure, and examples of the preprint in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all mathematical definitions, results, proof-theoretic systems, decision procedures, and meta-mathematical examples from `arXiv:2205.03659v2` in Lean 4 (`v4.36.0`, `module` system), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and re-using `PaperLib.Logic.Modal`, `PaperLib.Logic.NonClassical.KripkeSemantics`, and `PaperLib.Logic.ProofTheory.SequentCalculus`:

- **Syntax, Relational Semantics, and Frame Correspondence**: deep embedding `GLForm` with all classical connectives and modalities (`Box`, `diam`, `dotbox`), Kripke forcing (`GLForm.Holds`, `GLForm.HoldsIn`, `GLForm.Valid`), equivalence bridge to `PaperLib.Logic.Modal.Defs.ModalFormula`, transitive Noetherian frames (`GLForm.IsTransNT`), irreflexive transitive finite frames (`GLForm.IsITF`), Löb frame correspondence (`GLForm.transNT_iff_lob`), and inclusion `GLForm.isTransNT_of_isITF`.
- **Axiomatic Calculus $\mathbb{GL}$ & Soundness**: `GLForm.GLAxiom`, `GLForm.GLProves`, soundness on `IsTransNT` and `IsITF` (`GLForm.gl_transNT_valid`, `GLForm.gl_itf_valid`), syntactic consistency (`GLForm.gl_consistent`), propositional/modal $\mathbb{GL}$-lemmas, and list conjunctions (`GLForm.conjList`, `GLForm.conjList_map_box`).
- **Henkin Completeness & Polymorphic Bisimulation**: maximal consistent subformula lists (`GLForm.Consistent`, `GLForm.MaximalConsistent`, `GLForm.maximalConsistent_lemma`), finite Lindenbaum extension (`GLForm.extend_maximalConsistent`), standard `IsITF` model (`GLForm.StandardFrame`, `GLForm.StandardModel`, `GLForm.StandardRel`, `GLForm.accessibility_lemma`), truth lemma (`GLForm.gl_truth_lemma`), polymorphic bisimulation bridged to `PaperLib.Logic.Modal.Bisimulation`, general modal completeness over any infinite world type (`GLForm.completeness_theorem_gen`, `GLForm.completeness_num`, Theorem 1 `GLForm.gl_complete_itf`, `GLForm.glProves_iff_validOnFrame_finite_irrefl_trans`, `GLForm.gl_complete_transNT`), and the finite-set countermodel theorem (`GLForm.gl_countermodel_finite_sets`).
- **Sequent Calculi $\mathsf{G3cp}$ ($\mathsf{G3pc}$), $\mathsf{G3K}$, $\mathsf{G3K4}$, and $\mathsf{G3KGL}$**: propositional sequent calculus `GLForm.G3pcDeriv` (bridged to `PaperLib.Logic.ProofTheory.SequentCalculus.Defs.G3Deriv`), labelled modal calculi `GLForm.G3KDeriv` and `GLForm.G3K4Deriv`, modified Löb forcing equivalence (`GLForm.holds_box_lob_iff`), Negri's labelled sequent calculus `GLForm.G3KGLDeriv` (including $\mathcal{L}\Box$, $\mathcal{R}\Box^{\text{Löb}}$, $\mathrm{Irref}$, and $\mathrm{Trans}$), semantic soundness (`GLForm.G3KGLDeriv.sound`), completeness reflection (`GLForm.glProves_of_g3kglDeriv`), structural weakening, K4 ancestor-box admissibility (`GLForm.G3KGLDeriv.weaken`, `GLForm.liftChildDeriv`), and finite `IsITF` tree countermodels (`GLForm.FiniteTree`, `GLForm.G3KGLCountermodel`).
- **Certified Proof Search & Section 6.3 Examples**: subformula-aware box ordering (`GLForm.boxPrecedes`, `GLForm.sortBoxes`), terminating certified proof-search decision procedure (`GLForm.g3kglDecide`), adequacy (`GLForm.g3kgl_iff_glProves`), decidability (`GLForm.instDecidablePredGLProves`), all four meta-mathematical $\mathbb{GL}$ examples, the 11-conjunct countermodel specification (`GLForm.the_gl_countermodel_spec`), and countermodels refuting the reflection principle and its negated-disjunct variant.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [`SyntaxSemantics.lean`](Papers/arxiv_2205_03659/SyntaxSemantics.lean) | Language `GLForm`, Kripke semantics, `ModalFormula` bridge, `IsTransNT`, `IsITF`, Löb correspondence, subformulas/subsentences |
| [`Axiomatics.lean`](Papers/arxiv_2205_03659/Axiomatics.lean) | `GLAxiom`, `GLProves`, soundness, consistency, propositional/modal $\mathbb{GL}$-lemmas, `conjList`, `conjList_map_box` |
| [`Completeness.lean`](Papers/arxiv_2205_03659/Completeness.lean) | `Consistent`, `MaximalConsistent`, `extend_maximalConsistent`, `StandardRel`, `accessibility_lemma`, `gl_truth_lemma`, `completeness_theorem` |
| [`Bisimulation.lean`](Papers/arxiv_2205_03659/Bisimulation.lean) | `IsBisimulation`, `Bisimilar`, `SetRel.IsBisimulationBetween` bridge, `completeness_theorem_gen`, `completeness_num`, `gl_complete_itf`, `glProves_iff_validOnFrame_finite_irrefl_trans`, `gl_countermodel_finite_sets` |
| [`SequentCalculi.lean`](Papers/arxiv_2205_03659/SequentCalculi.lean) | `G3pcDeriv` (`G3Deriv` bridge), `G3KDeriv`, `G3K4Deriv`, `holds_box_lob_iff`, `G3KGLDeriv`, soundness, reflection `glProves_of_g3kglDeriv` |
| [`G3KGL.lean`](Papers/arxiv_2205_03659/G3KGL.lean) | `G3KGLDeriv.weaken`, `G3K4Deriv.toG3KGLDeriv`, `elimBoxAnc`, `liftChildDeriv`, `FiniteTree`, `TreeWorld`, `G3KGLCountermodel` |
| [`ProofSearch.lean`](Papers/arxiv_2205_03659/ProofSearch.lean) | `boxPrecedes`, `sortBoxes`, `searchLocalAux`, `searchLocalNeg`, `g3kglDecide`, `g3kgl_iff_glProves`, `instDecidablePredGLProves` |
| [`Examples.lean`](Papers/arxiv_2205_03659/Examples.lean) | Section 6.3 meta-mathematical theorems, `reflectionPrincipleTree`, `the_gl_countermodel_spec`, and reflection countermodels |

## Source Correspondence

| Source Location (`GL2.tex`) | Formalized Declarations |
|:--- |:--- |
| Section 1 (Introduction), Theorem 1 | `GLForm.gl_complete_itf`, `GLForm.glProves_iff_validOnFrame_finite_irrefl_trans`, `GLForm.gl_complete_transNT` |
| Section 2.1 (Language and semantics defined) | `GLForm`, `GLForm.Holds`, `GLForm.HoldsIn`, `GLForm.Valid` |
| Section 2.2 (Frames for GL) | `GLForm.IsTransNT`, `GLForm.transNT_iff_lob`, `GLForm.IsITF`, `GLForm.isTransNT_of_isITF` |
| Section 3 (Axiomatizing GL; Sections 3.1–3.2) | `GLForm.GLAxiom`, `GLForm.GLProves`, `GLForm.gl_transNT_valid`, `GLForm.gl_itf_valid`, `GLForm.gl_consistent`, `GLForm.gl_modusponens_th`, `GLForm.gl_and_elim` |
| Sections 4.1–4.3 (Maximal consistent lists; Maximal extensions; Truth lemma and completeness) | `GLForm.conjList`, `GLForm.conjList_map_box`, `GLForm.Consistent`, `GLForm.MaximalConsistent`, `GLForm.extend_maximalConsistent`, `GLForm.StandardRel`, `GLForm.itf_maximalConsistent`, `GLForm.accessibility_lemma`, `GLForm.gl_truth_lemma`, `GLForm.completeness_theorem` |
| Section 4.4 (Generalizing via bisimulation) | `GLForm.IsBisimulation`, `GLForm.Bisimilar`, `GLForm.bisimilar_holds`, `GLForm.bisimilar_holdsIn`, `GLForm.bisimilar_valid`, `GLForm.completeness_theorem_gen`, `GLForm.stdSetWorlds`, `GLForm.gl_countermodel_finite_sets`, `GLForm.completeness_finite_sets` |
| Section 5 (Decidability via proof theory; Section 5.1) | `GLForm.gl_box_iff_th`, `GLForm.G3pcDeriv`, `GLForm.G3KDeriv`, `GLForm.G3K4Deriv`, `GLForm.instDecidablePredGLProves` |
| Sections 6.1–6.2 (Labelled sequent calculus $\mathsf{G3KGL}$ and proof search) | `GLForm.holds_box_lob_iff`, `GLForm.G3KGLDeriv`, `GLForm.G3KGLDeriv.sound`, `GLForm.glProves_of_g3kglDeriv`, `GLForm.G3KGLDeriv.weaken`, `GLForm.G3KGLDeriv.elimBoxAnc`, `GLForm.liftChildDeriv`, `GLForm.FiniteTree`, `GLForm.boxPrecedes`, `GLForm.sortBoxes`, `GLForm.g3kglDecide`, `GLForm.g3kgl_iff_glProves`, `GLForm.completeness_num` |
| Section 6.3 (Examples and countermodel construction) | `GLForm.gl_second_incompleteness_theorem`, `GLForm.gl_pa_undecidability_of_consistency`, `GLForm.gl_undecidability_of_godels_formula`, `GLForm.gl_reflection_and_iterated_consistency`, `GLForm.the_gl_countermodel_spec`, `GLForm.reflectionPrinciple_countermodel`, `GLForm.reflectionPrinciple_not_glProves`, `GLForm.not_forall_reflectionPrinciple_glProves` |
