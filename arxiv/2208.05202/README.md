# Uniform Lyndon Interpolation for Basic Non-normal Modal and Conditional Logics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source checked: `Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex` (`arXiv:2208.05202`, submitted 2022-08-10).

### 1. Atomic and $\bot$ Formula Weight Under Backward Weakening

- **Source location**: Section 2 (, line 181) and Section 2.2 (lines 405 and 570).
- **Note**: Section 2 (line 181) defines the weight of a formula by setting $w(\bot) = w(p) = 0$ for every atomic formula $p$, and Section 2.2 (line 405) defines the weight of a sequent as the sum of the weights of its formulas. Section 2.2 (line 570) then states: *"First, for any rule the weight of each premise is less than the weight of its conclusion. For the propositional rules or the weakening rule the claim is clear."* Under $w(\bot) = w(p) = 0$, backward application of left or right weakening $(Lw)/(Rw)$ introducing an atom $p$ or $\bot$ adds $0$ to the sequent weight, so the premise weight equals the conclusion weight rather than being strictly smaller.
- **Lean counterexample**: In [`Sequent.lean`](Papers/arxiv_2208_05202/Sequent.lean), `Form.paperWeight` (defined in [`Defs.lean`](Papers/arxiv_2208_05202/Defs.lean)) and `Sequent.paperWeight` implement the verbatim weight function $w(\bot) = w(p) = 0$, and `Sequent.paperWeight_weakening_not_lt` proves for every atom `a : α`:
  ```lean
  (Sequent.mk (0 : Multiset (Form α k)) 0).paperWeight =
    (Sequent.mk ({Form.atom a} : Multiset (Form α k)) 0).paperWeight
  ```
- **Formalized statement**: [`Defs.lean`](Papers/arxiv_2208_05202/Defs.lean) defines `Form.weight` by assigning $w(\bot) = w(p) = 1$ (preserving $w(A \odot B) = w(A) + w(B) + 1$, $w(\Box A) = w(A) + 1$, and $w(A \triangleright B) = w(A) + w(B) + 1$). With `Sequent.weight` built from `Form.weight`, every formula has weight $\ge 1$, so backward weakening—as well as every propositional, modal, and conditional rule—strictly decreases sequent weight (`Sequent.g3wPremises_weight_lt` in [`GeneralULIP.lean`](Papers/arxiv_2208_05202/GeneralULIP.lean), `Sequent.weight_modal_box_lt` and `Sequent.weight_subsequent_lt_cond` in [`Sequent.lean`](Papers/arxiv_2208_05202/Sequent.lean)).

## Source & Attribution

- **Title**: *Uniform Lyndon Interpolation for Basic Non-normal Modal and Conditional Logics*
- **Author(s)**: Amirhossein Akbar Tabatabai, Rosalie Iemhoff, Raheleh Jalali
- **Copyright**: Copyright © 2022 Amirhossein Akbar Tabatabai, Rosalie Iemhoff, Raheleh Jalali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05202 (`arXiv:2208.05202v1`, submitted 2022-08-10); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, Hilbert and sequent calculi, admissible structural rules, cut admissibility, soundness and completeness, positive uniform Lyndon and uniform interpolation theorems, and negative non-interpolation results in `arXiv:2208.05202`, formalized inside `namespace Papers.arxiv_2208_05202` over an arbitrary universe-polymorphic atom type `α : Type u` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Positive results**:
  - `HasULIP` (and hence `HasUIP`, `HasLIP`, and `HasCIP`) for the modal logics `E`, `EN`, `M`, `MN`, `MC`, `K` and conditional logics `CE`, `CEN`, `CM`, `CMN`, `CMC`, `CK`, `CKID`.
  - `HasUIP` (and hence `HasCIP`) for `CKCEM` and `CKCEMID`.
- **Negative results**:
  - Failure of `HasCIP`, `HasLIP`, `HasUIP`, and `HasULIP` for `EC`, `ECN`, `CEC`, and `CECN` whenever `α` contains at least three distinct atoms (`∃ p q r : α, p ≠ q ∧ p ≠ r ∧ q ≠ r`).
  - Under `HasULIP` for any logic `L ⊇ CKCEM`, `((atom p).cond (atom r)).or ((atom q).cond (atom r).neg) ∈ L` whenever `q ≠ r`, yielding failure of `HasULIP` (and `HasSeqULIP`) for `CKCEM` and `CKCEMID` when `α` has three distinct atoms.
- **Weight convention note**: One formalization note regarding atomic/$\bot$ weights in backward weakening is recorded and demonstrated in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | [`Defs.lean`](Papers/arxiv_2208_05202/Defs.lean) | `Form`, `Form.paperWeight`, `Form.weight`, `Form.polVars`, `Form.vars`, `IsLogic`, `HasLIP`, `HasCIP`, `HasULIP`, `HasUIP`, `HasULIP.hasUIP`, `HasULIP.hasLIP` |
| Section 2.1 (`figModalHilbert`, `figConditionalLogics`) & Section 5 | [`Hilbert.lean`](Papers/arxiv_2208_05202/Hilbert.lean) | `ModalLogic`, `ModalHilbertProves`, `CondLogic`, `CondHilbertProves`, `Form.transT`, `Form.transS`, `modalHilbertProves_EC_imp_transT`, `condHilbertProves_CEC_imp_transS` |
| Sections 2.2 & 3 (`figgthc`, `figmodal`, `figconditional`, `figconditionalII`) | [`Sequent.lean`](Papers/arxiv_2208_05202/Sequent.lean) | `Sequent`, `SequentSystem`, `SequentDeriv`, `SequentProves`, `SequentProves.weaken`, `SequentProves.id_form`, `Sequent.paperWeight_weakening_not_lt` |
| Section 3 | [`AdmissibleRules.lean`](Papers/arxiv_2208_05202/AdmissibleRules.lean) | `SequentProves.inv_*`, `SequentProves.bot_elim`, `SequentProves.contractL`, `SequentProves.contractR` |
| Section 3 | [`CutElimination.lean`](Papers/arxiv_2208_05202/CutElimination.lean) | `SequentProves.mix`, `SequentProves.cut`, `SequentProves.cut_singleton` |
| Section 4 | [`GeneralULIP.lean`](Papers/arxiv_2208_05202/GeneralULIP.lean) | `IsSeqULIPFor`, `IsSeqUIPFor`, `HasMULIP`, `HasMUIP`, `forallAx`, `forallAxUIP`, `hasSeqULIP_of_hasMULIP`, `hasSeqUIP_of_hasMUIP` |
| Sections 2.2, 3 Corollary & 4 | [`Completeness.lean`](Papers/arxiv_2208_05202/Completeness.lean) | `sequentProves_sound_modal`, `modalHilbertProves_complete`, `sequentProves_sound_cond`, `condHilbertProves_complete`, `hasSeqULIP_iff_hasULIP`, `hasSeqUIP_iff_hasUIP` |
| Sections 4.1.1–4.1.3 | [`ModalULIP.lean`](Papers/arxiv_2208_05202/ModalULIP.lean) | `hasMULIP_GM`, `hasMULIP_GMN`, `hasMULIP_GMC`, `hasMULIP_GK`, `hasMULIP_GE`, `hasMULIP_GEN`, `hasULIP_modal` |
| Sections 4.1.4–4.1.6 | [`CondBasicULIP.lean`](Papers/arxiv_2208_05202/CondBasicULIP.lean) | `hasMULIP_GCE`, `hasMULIP_GCEN`, `hasMULIP_GCM`, `hasMULIP_GCMN`, `hasMULIP_GCMC`, `hasMULIP_GCK`, `hasULIP_cond_*` |
| Sections 4.1.7 & 4.2 | [`CondExtInterp.lean`](Papers/arxiv_2208_05202/CondExtInterp.lean) | `hasMULIP_GCKID`, `hasULIP_cond_CKID`, `hasMUIP_GCKCEM`, `hasMUIP_GCKCEMID`, `hasUIP_cond_CKCEM`, `hasUIP_cond_CKCEMID` |
| Section 5 | [`NegativeResults.lean`](Papers/arxiv_2208_05202/NegativeResults.lean) | `not_hasCIP_modal_EC`, `not_hasCIP_modal_ECN`, `not_hasCIP_cond_CEC`, `not_hasCIP_cond_CECN`, `negConditional_of_hasULIP`, `not_hasULIP_cond_CKCEM`, `not_hasULIP_cond_CKCEMID` |
