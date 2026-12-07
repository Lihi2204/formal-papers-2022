# A theory of cut-restriction: first steps (`arXiv:2203.01600`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Agata Ciabattoni, Timo Lang, and Revantha Ramanayake,
*"A theory of cut-restriction: first steps"* (`arXiv:2203.01600`), proved unconditionally under
standard Lean axioms.

## Source & Attribution

- **Title**: *A theory of cut-restriction: first steps*
- **Author(s)**: Agata Ciabattoni, Timo Lang, Revantha Ramanayake
- **Copyright**: Copyright © 2022 Agata Ciabattoni, Timo Lang, Revantha Ramanayake (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01600 (`arXiv:2203.01600v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Cut-elimination fails for standard sequent calculi of bi-intuitionistic logic (`BiInt`) and modal
logic `S5` (the Ohnishi–Matsumoto calculus). Rather than introducing richer hypersequent or nested
sequent machinery, the paper develops *cut-restriction* directly inside the ordinary Gentzen
sequent calculus: every derivation with a single non-analytic cut at the root is transformed into a
*locally analytic* derivation (in which every cut formula is a subformula of its own cut
conclusion), yielding the analytic cut property and the subformula property for both `BiInt` and
`S5`.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2203_01600` and are universe-polymorphic
over an arbitrary type `α : Type u` of atomic propositions.

| Paper item (`main.tex`) | Lean 4 declaration(s) |
| --- | --- |
| Fig. 1: Sequent calculus `BiInt` (lines 573–612) | `Formula`, `Sequent`, `BiInt.Proof`, `BiInt.Provable` (`Defs.lean`) |
| Sec. 3 Remark: Formula/sequent/proof duality `(-)^♯` (lines 615–621) | `Formula.dual`, `Sequent.dual`, `BiInt.Proof.dual`, `BiInt.provable_iff_dual` (`Defs.lean`, `BiIntBasic.lean`) |
| Sec. 3 Lemma `lem:genaxioms`: Axiom expansion `A ⇒ A` cut-free (lines 623–626) | `BiInt.Proof.genAxiom`, `BiInt.Proof.genAxiom_isCutFree`, `BiInt.derivable_self_cutFree` (`BiIntBasic.lean`) |
| Sec. 3 Def. `def-anal`: Analytic cut, locally analytic proof, analytic cut property (lines 629–633) | `BiInt.IsAnalyticCut`, `BiInt.Proof.IsLocallyAnalytic`, `BiInt.HasAnalyticCutProperty` (`Defs.lean`) |
| Sec. 3: Locally analytic proofs satisfy the subformula property (lines 635–639) | `BiInt.Proof.hasSubformulaProperty_of_isLocallyAnalytic`, `BiInt.subformula_property_of_analytic_cut_property` (`Defs.lean`, `BiIntBasic.lean`) |
| Sec. 3 Theorem `thm:main`: Single non-analytic cut elimination in `BiInt` (lines 653–656) | `BiInt.single_nonanalytic_cut_elim`, `BiInt.cut_restriction` (`BiIntCutRestriction.lean`) |
| Sec. 3 Theorem: Analytic cut property & subformula property for `BiInt` (lines 1079–1081) | `BiInt.analytic_cut_property`, `BiInt.hasAnalyticCutProperty`, `BiInt.subformula_property` (`BiIntCutRestriction.lean`) |
| Sec. 4: Principal cut reductions for `∧`, `∨`, `⊃`, `≺` in `BiInt` (lines 1109–1139) | `BiInt.principalCutAnd`, `BiInt.principalCutOr`, `BiInt.principalCutImp`, `BiInt.principalCutCoimp` (`BiIntBasic.lean`) |
| Sec. 4: Invertibility of `∧_L`, `∧_R`, `∨_L`, `∨_R` and removal of `⊤_L`, `⊥_R` (lines 1140–1141) | `BiInt.elim_topL`, `BiInt.elim_botR`, `BiInt.invert_andL`, `BiInt.invert_andR_left`, `BiInt.invert_andR_right`, `BiInt.invert_orR`, `BiInt.invert_orL_left`, `BiInt.invert_orL_right` (`BiIntCutRestriction.lean`) |
| Sec. 4 Items 4–5 & Example: Right-/left-compatibility (`⊃`, `≺` in `BiInt`) (lines 1146–1164) | `RuleInstance`, `IsRightCompatible`, `IsLeftCompatible`, `BiInt.imp_rightCompatible`, `BiInt.not_coimp_literalLeftCompatible`, `BiInt.coimp_leftCompatible` (`CoreIdeas.lean`) |
| Sec. 4.1 Eq. `SFrules`: Ohnishi–Matsumoto calculus `S5` (`LK` + `T` + `5`) (lines 1175–1185) | `S5.Formula`, `S5.Sequent`, `S5.Proof`, `S5.Provable`, `S5.sound`, `S5.consistent` (`S5Defs.lean`) |
| Sec. 4.1: Axiom expansion, principal cut reductions, invertibility, and right-compatibility of `□` in `S5` (lines 1197–1205) | `S5.Proof.genAxiom`, `S5.box_rightCompatible`, `S5.principalCutNeg`, `S5.principalCutAnd`, `S5.principalCutOr`, `S5.principalCutImp`, `S5.principalCutBox`, `S5.invert_andL`, `S5.invert_andR_left`, `S5.invert_andR_right`, `S5.invert_orR`, `S5.invert_orL_left`, `S5.invert_orL_right` (`S5Defs.lean`, `S5CutRestriction.lean`) |
| Sec. 4.1: Cut-restriction, analytic cut property (Takano's theorem), and subformula property for `S5` (lines 1186–1283) | `S5.single_nonanalytic_cut_elim`, `S5.cut_restriction`, `S5.analytic_cut_property`, `S5.hasAnalyticCutProperty`, `S5.subformula_property` (`S5CutRestriction.lean`) |
| Intended-domain non-vacuity and non-triviality witnesses | `BiInt.witness_singleNonAnalyticCut`, `BiInt.not_provable_atom_zero_one`, `S5.witness_singleNonAnalyticCut`, `S5.not_provable_atom_zero_one` (`Witnesses.lean`) |

## Modules

- [`Defs.lean`](Papers/arxiv_2203_01600/Defs.lean): `BiInt` syntax, subformulas, duality, sequents, proof trees, local
  analyticity, subformula property, and multiset decomposition helpers.
- [`BiIntBasic.lean`](Papers/arxiv_2203_01600/BiIntBasic.lean): `BiInt` soundness, consistency, derived structural rules,
  duality of derivations, axiom expansion (`lem:genaxioms`), atomic substitution, and principal cut
  reductions.
- [`BiIntSubst.lean`](Papers/arxiv_2203_01600/BiIntSubst.lean): Antecedent/succedent substitution lemmas, irredundance,
  tameness, and critical-subderivation analysis (`δ₁[Ψ]`) for `BiInt`.
- [`BiIntCutRestriction.lean`](Papers/arxiv_2203_01600/BiIntCutRestriction.lean): Cut-restriction (`thm:main`), analytic
  cut property, subformula property, and cut-preserving Section 4 invertibility results for `BiInt`.
- [`CoreIdeas.lean`](Papers/arxiv_2203_01600/CoreIdeas.lean): Abstract right- and left-compatibility predicates and the
  Section 4 compatibility results for `⊃` and `≺` in `BiInt`.
- [`S5Defs.lean`](Papers/arxiv_2203_01600/S5Defs.lean): `S5` syntax, sequents, proof trees (`LK` + `T` + `5`), soundness,
  axiom expansion, subset contraction, atomic substitution, subformula property, and
  right-compatibility of `□`.
- [`S5Subst.lean`](Papers/arxiv_2203_01600/S5Subst.lean): Cut-formula multisets (`cutFormulas`) and unified antecedent
  and succedent substitution lemmas for the non-boxed classical connectives in `S5`.
- [`S5Box.lean`](Papers/arxiv_2203_01600/S5Box.lean): Left- and right-premise traces (`transformLeftBox`,
  `transformRightBox`) for boxed cut formulas `□A` in `S5`.
- [`S5CutRestriction.lean`](Papers/arxiv_2203_01600/S5CutRestriction.lean): Principal cut reductions, finset cut reduction,
  cut-restriction, analytic cut property, subformula property, and invertibility of `∧`/`∨` in `S5`.
- [`Witnesses.lean`](Papers/arxiv_2203_01600/Witnesses.lean): Concrete intended-domain non-vacuity and non-triviality
  witnesses over `ℕ` for `BiInt` and `S5`.

## Formalization Notes

- **Left-compatibility side-condition duality (Section 4, item 5 & Example, `main.tex:1150,1161`,
  `arXiv:2203.01600`)**: Item 4 defines *right-compatibility* by quantifying over multisets
  `(X, Y)` permitted in the right rule and requiring that appending `(X, Y)` to
  `(antecedent, succedent)` preserves validity for every non-initial rule instance with non-empty
  *antecedent* context, while appending `(X, Y)` to `(succedent, antecedent)` preserves validity
  for every non-initial rule instance with non-empty *succedent* context. Item 5 defines
  *left-compatibility* by stating "Replace 'right rule' in the above with 'left rule'", and the
  subsequent Example states that `≺` is left-compatible in `BiInt`. Under the literal substitution
  of "left rule" for "right rule" without also swapping the non-empty-context side conditions
  (antecedent ↔ succedent), `≺` fails the antecedent-guarded clause: for `(X, Y) = (∅, {⊤})`
  (permitted in `≺_L`) and the `⊃_R` instance `⊤, ⊤ ⇒ ⊤ / ⊤ ⇒ ⊤ ⊃ ⊤` (which has non-empty
  antecedent context `{⊤}`), appending `(∅, {⊤})` to `(antecedent, succedent)` yields an invalid
  rule instance. We formalize this counterexample unconditionally in
  `Papers.arxiv_2203_01600.BiInt.not_coimp_literalLeftCompatible` and formalize the intended
  dualized definition `Papers.arxiv_2203_01600.IsLeftCompatible` (swapping antecedent/succedent
  in the side condition alongside "right rule" → "left rule"), under which `≺` is left-compatible
  (`Papers.arxiv_2203_01600.BiInt.coimp_leftCompatible`).
