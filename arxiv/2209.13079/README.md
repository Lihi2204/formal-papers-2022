# On Three-Valued Modal Logics: from a Four-Valued Perspective (`arXiv:2209.13079v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Xinyu Wang, Yang Song, and Satoshi Tojo,
*On Three-Valued Modal Logics: from a Four-Valued Perspective* (`arXiv:2209.13079v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. All compiled definitions, four-valued compression identities, natural deduction systems,
soundness and strong completeness theorems, and $\mathsf{S4}$ remarks in
`main.tex` (`arXiv:2209.13079v1`) hold as stated.

## Source & Attribution

- **Title**: *On Three-Valued Modal Logics: from a Four-Valued Perspective*
- **Author(s)**: Xinyu Wang, Yang Song, Satoshi Tojo
- **Copyright**: Copyright © 2022 Xinyu Wang, Yang Song, Satoshi Tojo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13079 (`arXiv:2209.13079v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, four-valued Boolean-product representations, natural deduction systems,
soundness theorems, strong completeness theorems, and $\mathsf{S4}$ remarks from Sections 2–4 of
`main.tex` are formalized under standard Lean axioms over an
arbitrary propositional-variable type `P : Type u` (strictly generalizing the paper's countable
atom assumption by proving Lindenbaum extension via Zorn's lemma). Section 1 (Introduction) and
Section 5 (Conclusions and Future Work) contain informal motivation and open future directions
without theorem statements.

## Module Map

### Shared Weak Kleene Foundation (`PaperLib`)
- [`PaperLib/Logic/ManyValued/WeakKleene/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/ManyValued/WeakKleene/Defs.lean):
  Three-valued truth carrier `Kleene3`, Weak and Strong Kleene truth-functional connectives,
  four-valued Boolean-product compression `Kleene3.ofBoolPair`, propositional language
  `WeakKleeneFormula`, coordinate valuations `evalClassical`/`evalInfectious`, and absence of
  Weak Kleene tautologies (`not_entails_empty`).
- [`PaperLib/Logic/ManyValued/WeakKleene/Completeness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/ManyValued/WeakKleene/Completeness.lean):
  Variable containment, Petrukhin natural deduction `WeakKleeneFormula.Derives`, cut admissibility,
  syntactic compactness, Zorn–Lindenbaum extension, canonical Truth Lemma, strong completeness
  (`derives_iff_entails`), and the valuation–MCS equivalence `valuationEquivMCS`.

### Paper Modules (`Papers.arxiv_2209_13079`)
- [`Papers/arxiv_2209_13079.lean`](Papers/arxiv_2209_13079/):
  Top-level re-export umbrella for the formalization.
- [`Papers/arxiv_2209_13079/Defs.lean`](Papers/arxiv_2209_13079/Defs.lean):
  Modal Weak Kleene language `ModalWeakKleeneFormula`, Case I deontic semantics (`evalI`,
  `SatisfiesI`, `EntailsI`, `EntailsIS4`), Case II epistemic persistent models and semantics
  (`IsModelII`, `evalII`, `SatisfiesII`, `EntailsII`, `EntailsIIS4`), four-valued lifts and
  compression theorems (`ofBoolPair_evalClassicalI_evalInfectiousI`,
  `IsPersistentFour.ofBoolPair_evalClassicalII_evalInfectiousII`), and non-tautology results.
- [`Papers/arxiv_2209_13079/CaseI.lean`](Papers/arxiv_2209_13079/CaseI.lean):
  Case I natural deduction `DerivesI` ($\mathsf{S3VML\text{--}I}$), syntactic compactness,
  Zorn–Lindenbaum extension, canonical Kripke model (`CanonicalWorldI`, `canonicalRelI`,
  `canonicalValI`), Truth Lemma, soundness and strong completeness (`derivesI_iff_entailsI`),
  separation lemmas, and the reflexive-transitive $\mathsf{S4}$ extension (`DerivesIS4`,
  `derivesIS4_iff_entailsIS4`).
- [`Papers/arxiv_2209_13079/CaseII.lean`](Papers/arxiv_2209_13079/CaseII.lean):
  Case II natural deduction `DerivesII` ($\mathsf{S3VML\text{--}II}$), syntactic compactness,
  Zorn–Lindenbaum extension, canonical Model--II verification (`isModelII_canonicalValII`), Truth
  Lemma, soundness and strong completeness (`derivesII_iff_entailsII`), and non-degenerate
  Model--II separation and growth witnesses.
- [`Papers/arxiv_2209_13079/CaseIIS4.lean`](Papers/arxiv_2209_13079/CaseIIS4.lean):
  Case II $\mathsf{S4}$ natural deduction `DerivesIIS4`, embedding `DerivesII.derivesIIS4`,
  soundness over reflexive-transitive persistent models (`DerivesIIS4.entailsIIS4`), canonical
  Model--II reflexivity and transitivity (`refl_canonicalRelIIS4`, `trans_canonicalRelIIS4`),
  strong completeness (`derivesIIS4_iff_entailsIIS4`), and $\mathsf{S4}$ separation witnesses.
