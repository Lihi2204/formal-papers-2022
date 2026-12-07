# Inquisitive Logic as an Epistemic Logic of Knowing How

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Haoyu Wang, Yanjing Wang, and Yunsong Wang, *"Inquisitive Logic as an Epistemic Logic of Knowing How"* (`arXiv:2203.12253`).

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing Haoyu Wang, Yanjing Wang, and Yunsong Wang, *"Inquisitive Logic as an Epistemic Logic of Knowing How"* (`arXiv:2203.12253`, `main.tex`, strictly prior to `\end{document}`).

### 1. Missing-Prime Typographical Discrepancy in Proposition 

- **Source location**: `main.tex`, Proposition  (lines 1003–1005) and proof of Proposition  (line 1017).
- **Note**: The compiled statement at line 1004 writes:
  > For any model $\mathcal{M}$, $\mathcal{M}, w \vDash \mathsf{Kh}(\alpha \to \beta)$ iff for any $\mathcal{M}' \subseteq \mathcal{M}$, $\mathcal{M} \vDash \mathsf{Kh}\alpha$ implies $\mathcal{M} \vDash \mathsf{Kh}\beta$.

  Here $\mathcal{M}$ appears unprimed on both occurrences on the right-hand side instead of the submodel $\mathcal{M}'$ (whereas the proof of Proposition  at line 1006 and Proposition  at lines 1017–1018 explicitly evaluate $\mathsf{Kh}\alpha$ and $\mathsf{Kh}\beta$ on the submodel $\mathcal{M}'$). Taken literally with unprimed $\mathcal{M}$, quantifying over submodels $\mathcal{M}' \subseteq \mathcal{M}$ has no effect: whenever $\mathcal{M} \not\vDash \mathsf{Kh}\alpha$, the right-hand side holds vacuously for every $\mathcal{M}' \subseteq \mathcal{M}$, even if $\mathcal{M}, w \not\vDash \mathsf{Kh}(\alpha \to \beta)$.
- **Formal Lean counterexample**: `Papers.arxiv_2203_12253.not_satisfies_kh_imp_biimp_forall_unprimed` in `Papers/arxiv_2203_12253/KnowHowReduction.lean` takes the genuine two-world information model `M = twoWorldCountermodel p` over worlds `{up true, up false}` (satisfying every standing assumption of `InfoModel`), with $\alpha = p \lor \neg p$ and $\beta = p$. On `M`, `M ⊭ Kh (p ∨ ¬p)` so the literal unprimed condition holds vacuously for all submodels `M' ⊆ M`, while `M, .up true ⊭ Kh ((p ∨ ¬p) → p)` because the singleton submodel `M.restrict {.up false}` satisfies `Kh (p ∨ ¬p)` (since `¬p` holds everywhere there) yet fails `Kh p`.
- **Formalized statement**: `Papers.arxiv_2203_12253.satisfies_kh_imp_iff_forall_isSubmodel` in `Papers/arxiv_2203_12253/KnowHowReduction.lean` proves the intended submodel characterization:
  `M, w ⊨ Kh (α → β) ↔ ∀ M' : InfoModel P W, M'.IsSubmodel M → (Kh α).ValidInModel M' → (Kh β).ValidInModel M'`.

## Source & Attribution

- **Title**: *Inquisitive logic as an epistemic logic of knowing how*
- **Author(s)**: Haoyu Wang, Yanjing Wang, Yunsong Wang
- **Copyright**: Copyright © 2022 Haoyu Wang, Yanjing Wang, Yunsong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12253 (`arXiv:2203.12253v2`); DOI: https://doi.org/10.1016/j.apal.2022.103145; *Annals of Pure and Applied Logic* (submitted 2022-12-01).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, propositions, lemmas, theorems, corollaries, counterexamples, and Appendix A derivations appearing in Sections 2–6 and Appendix A of `main.tex` strictly up to `\end{document}`:

- **Canonical shared carriers**: Inquisitive propositional formulas, DNF formula resolutions, team semantics, intuitionistic/intermediate calculi, and Kripke modal frames reuse canonical upstream declarations (`IntFormula`, `IntFormula.TeamModels`, `inqB`, `IntFormula.dnfResolutions`, `IntProvable`, `ClassicIntProvable`, `HeytingValid`, `ndAxiom`, `kpAxiom`, `SetRel`, `ModalFormula`, `ModalFormula.Satisfies`, `ModalFormula.ValidOnFrame`), while the paper's information models, resolution spaces, $\mathbf{DELKh}$ syntax/semantics, Hilbert calculi ($\mathsf{SDELKh}$, $\mathbf{K}$, $\mathbf{S5}$, $\mathsf{SINTDN}$), inquisitive modal logic ($\boxdot$), and all paper results are isolated inside `namespace Papers.arxiv_2203_12253`.
- **Formalization notes**: One missing-prime typographical discrepancy in Proposition  (lines 1004 and 1017 of `main.tex`) is documented with a formal Lean counterexample and amended theorem in `## Formalization Notes`.

## Module Architecture

- [Papers/arxiv_2203_12253.lean](Papers/arxiv_2203_12253/): Root umbrella module exporting the complete formalization.
- **Section 2 — Inquisitive Logic Preliminaries**:
  - `InfoModels.lean`: `InfoModel`, submodels, disjoint unions, full models, inquisitive support `InfoModel.Supports`, downward closure, restriction irrelevance, and equivalence with `IntFormula.TeamModels`.
  - `InquisitiveLogic.lean`: `InqEntails`, `InqL`, full-model characterization (`prop.full`), equivalence `InqL ℕ = inqB`, alternatives, propositions, inquisitiveness, informativeness, questions, and statements.
  - `InquisitiveAxiomatics.lean`: $\mathsf{SINTDN} + \mathtt{KP}$ and $\mathsf{SINTDN} + \mathtt{ND}_k$ (`SIntDNProves`, `kpInstances`, `ndInstances`) with soundness and completeness (`thm.axiom`).
- **Section 3 — Know-How Logic $\mathbf{DELKh}$ and Equivalence with $\mathbf{InqB}$**:
  - `DELKhSyntax.lean`: `DELKhFormula` ($\mathbf{DELKh}$, $\mathbf{DEL}$, $\mathbf{EL}$), contexts `DELKhContext`, and hole-plugging substitution.
  - `Resolutions.lean`: BHK-style resolution spaces `ResSpace` (with finiteness/nonemptiness `prop.non-emptyS`), actual/state/model resolution sets, negation/truth witnesses, and `prop.rind`.
  - `DELKhSemantics.lean`: Satisfaction semantics `DELKhFormula.Satisfies`, model validity, entailment, general validity, valuation-quotient universe transfer, and `InqKhL`.
  - `KnowHowReduction.lean`: Introspection (`prop.KHK`), resolvability (`prop.nept`), de re/de dicto comparison (`prop.Kh2K`, `prop.K2Kh`), failure of uniform substitution (`ex.unisub`), negative translation (`prop.negtrans`), $\mathsf{Kh}$ reduction laws (`prop.khreduction`), and alternative submodel implication (`prop.alternativeimp`) with counterexample.
  - `KnowHowInqEquiv.lean`: `prop.validkh`, deduction theorem (`thm.deductionthm`), persistence, eventual verifiability, disjunction property, axiom validities (`prop.axvalidity`), Peirce counterexample, model-state lemma (`lem.modelstate`), `prop.satemodel`, entailment equivalence, and $\mathbf{InqKh} = \mathbf{InqB}$ (`coro.equiv`).
- **Section 4 & Appendix A — System $\mathsf{SDELKh}$, Expressivity, Completeness, Decidability**:
  - `SystemSDELKh.lean`: Hilbert calculus `SDELKhProves` (including $\mathsf{EU}_k$ for all $k$), soundness (`thm.soundness`), admissible rules $\mathsf{rRE}$ and $\mathsf{RKh}\to$, and $\mathsf{S5}_{\mathsf{K}}$ / $\mathsf{S4}_{\Box}$ derivations.
  - `ReductionAxioms.lean`: Proofs of $\mathsf{INV}$, $\mathsf{KINV}$, $\mathsf{hKINV}$, $\mathsf{BD}$, and $\mathsf{BKD}$ (`prop.reduaxbox`, Appendix A) and syntactic derivations of $\mathsf{KKhN}$, $\mathsf{KhDNp}$, and $\mathsf{KhND}_k$.
  - `ModalSystems.lean`: Hilbert systems `KProves` ($\mathbf{K}$) and `S5Proves` ($\mathbf{S5}$) on `ModalFormula`, with soundness over Kripke/equivalence frames and `InfoModel`s.
  - `S5Completeness.lean`: Meyer–van der Hoek normal form (`S5Clause`, `toS5CNF`), finite-model $\mathbf{S5}$ completeness, and computable decidability (`instDecidablePredS5Proves`, `decidableS5Valid`).
  - `DELKhCompleteness.lean`: `Kh` and $\Box$ elimination (`elimKh`, `elimBox`, `toEL`), expressivity (`thm.exp`), $\mathsf{SDELKh}$ soundness and completeness, computable decidability (`instDecidablePredSDELKhProves`, `decidableDELKhValid`), and syntactic provability of $\mathsf{KhKP}$.
- **Section 5 — Epistemic Interpretation of Inquisitive Concepts**:
  - `EpistemicConcepts.lean`: Epistemic characterizations (`prop.ELinfo`, `prop.ELInq`), absolute questions and statements (`prop.assert`), statement closure and disjunction-free formulas (`prop.disjfree`), support decomposition, and four-quadrant model witnesses.
- **Section 6 — Formula Resolutions, Modal Comparison, and Hyperintensionality**:
  - `FormulaResolutions.lean`: Indexed-function characterization of `IntFormula.impResolutions`, `prop.realizesemantics`, alternative semantics $\VDash \mathsf{Kh}\alpha$, and the four-way $\mathbf{S5}$ translation theorem (`thm.transs5`).
  - `ModalComparison.lean`: $\mathbf{InqB} \leftrightarrow \mathbf{S5L} \leftrightarrow \mathbf{KL}$ translations (`inqToModal`), disjunction-of-statements normal form, expressive separation $\mathbf{InqB} < \mathbf{EL}$ via $\hat{\mathsf{K}} p$, inquisitive modal logic (`InqModalFormula`, `RelSupports`, $\boxdot$) and relational $\mathsf{Kh}$ equivalence (`M, R, {w} ⊩ ⊡ α ↔ M, R[w] ⊩ α ↔ M, w ⊨_R Kh α`), and hyperintensionality of $\mathsf{Kh}$.
