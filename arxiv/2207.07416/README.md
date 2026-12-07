# Semantic Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic Propositional Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Masanobu Toyooka and Katsuhiko Sano, *Semantic Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic Propositional Logic* (`arXiv:2207.07416`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Semantic Incompleteness of Hilbert System for a Combination of Classical and Intuitionistic Propositional Logic*
- **Author(s)**: Masanobu Toyooka, Katsuhiko Sano
- **Copyright**: Copyright © 2022 Masanobu Toyooka, Katsuhiko Sano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07416 (`arXiv:2207.07416`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

Every compiled definition, proposition, lemma, theorem, corollary, and remark of the source paper (`main.tex`) is formalized inside `namespace Papers.arxiv_2207_07416` and re-exported by `Papers/arxiv_2207_07416.lean`:

- **`Papers/arxiv_2207_07416/Defs.lean`**: combined syntax `Formula` ($\mathcal{L}$), canonical embeddings `Formula.ofClassical` ($\mathcal{L}_{\mathbf{C}}$) and `Formula.ofIntuitionistic` ($\mathcal{L}_{\mathbf{J}}$) backed by `Cslib.Logic.PL.Proposition`, classical tautologies `IsClassicalTautology` backed by `Cslib.Logic.PL.Proposition.eval`, persistent formulas `Formula.IsPersistent`, Kripke semantics (`KripkeModel`, `KripkeModel.Satisfies`, `SemanticConsequence`, `KripkeValid`, `SatisfiesHeredity`), Hilbert systems (`HilbertAxiom`, `ProvableMinus`, `ProvableCJ`, `ProvableCJWithoutMPI`), and Priest's three-valued semantics (`ThreeValues`, `IsLPValuation`, `eval3Set`, `Entails3`, `Valid3`, plus the truth-table correspondence `eval3Kleene` with `Cslib.Logic.Kleene.Value`).
- **`Papers/arxiv_2207_07416/KripkeAndHilbert.lean`**: heredity of persistent and $\mathcal{L}_{\mathbf{J}}$ formulas (`satisfiesHeredity_of_isPersistent`, `satisfiesHeredity_ofIntuitionistic`), failure of heredity for $\neg_{\mathtt{c}} p$ (`not_satisfiesHeredity_negC_atom`), invalidity of $\neg_{\mathtt{c}} p \to_{\mathtt{c}} (q \to_{\mathtt{i}} \neg_{\mathtt{c}} p)$ and $\neg_{\mathtt{c}} p \to_{\mathtt{i}} (q \to_{\mathtt{i}} \neg_{\mathtt{c}} p)$ (`not_kripkeValid_negC_heredity_formulas`), derivability of `(MPI)` when dropped from $\mathbf{C+J}$ (`provableCJWithoutMPI_mpi`, `provableCJ_iff_provableCJWithoutMPI`), Kripke validity of $(p \land (p \to_{\mathtt{c}} q)) \to_{\mathtt{i}} q$ (`kripkeValid_ppq`), Kripke soundness of $\mathbf{C+J}$ and $(\mathbf{C+J})^-$ (`kripkeValid_of_provableCJ`, `kripkeValid_of_provableMinus`), and derivability of $(p \land (p \to_{\mathtt{c}} q)) \to_{\mathtt{i}} q$ in $\mathbf{C+J}$ (`provableCJ_ppq`).
- **`Papers/arxiv_2207_07416/Incompleteness.lean`**: well-definedness of three-valued extensions (`mem_one_or_mem_zero_eval3Set`, `eval3Set_mem_threeValues`), truth-table and undefinability remarks (`eval3Set_impC_eq_negC_or`, `eval3Kleene_negC`, `eval3Kleene_negI`, `not_definable_falsum_in_lpFragment`), failure of classical modus ponens in 3-valued consequence (`not_entails3_mpc`), equivalence of classical tautologies and 3-validity (`isClassicalTautology_iff_valid3`), closure of 3-validity under uniform substitutions (`valid3_subst`, `valid3_subst_ofClassical`), 3-valued soundness of $(\mathbf{C+J})^-$ (`valid3_of_provableMinus`), deduction equivalence (`valid3_ppq_iff_entails3`), underivability of $(p \land (p \to_{\mathtt{c}} q)) \to_{\mathtt{i}} q$ in $(\mathbf{C+J})^-$ (`not_provableMinus_ppq`), semantic incompleteness of $(\mathbf{C+J})^-$ (`hilbertMinus_semantically_incomplete`), failure of 3-soundness for $\mathbf{C+J}$ (`not_sound3_provableCJ`), and a concrete non-vacuity witness on $\mathbb{N}$ (`nonvacuity_nat_incompleteness`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2207_07416`) |
| :--- | :--- |
| Definition 1 (Kripke model, L113–121) | `KripkeModel` |
| Definition 2 (Satisfaction & validity, L122–138) | `KripkeModel.Satisfies`, `SemanticConsequence`, `KripkeValid` |
| Definition 1 (Heredity, L151–154; `dfn` shares the `prop` counter) | `SatisfiesHeredity` |
| Proposition 2 (Failure of heredity for $\neg_{\mathtt{c}} p$, L158–161) | `not_satisfiesHeredity_negC_atom` |
| Proposition 3 (Invalidity of heredity formulas, L165–168) | `not_kripkeValid_negC_heredity_formulas` |
| Persistent formulas & Footnote 1 (L174–180) | `Formula.IsPersistent`, `Formula.isPersistent_ofIntuitionistic` |
| Definition 4 & Table 1 (Hilbert systems $(\mathbf{C+J})^-$ and $\mathbf{C+J}$, L182–208) | `HilbertAxiom`, `ProvableMinus`, `ProvableCJ` |
| Proposition 5 (Dropping `(MPI)` from $\mathbf{C+J}$, L221–232) | `provableCJWithoutMPI_mpi`, `provableCJ_iff_provableCJWithoutMPI` |
| Proposition 6 (Kripke validity of $(p \land (p \to_{\mathtt{c}} q)) \to_{\mathtt{i}} q$, L242–245) | `kripkeValid_ppq`, `kripkeValid_mpc_imp` |
| Definition 3 (Three-valued semantics, L252–268) | `ThreeValues`, `IsLPValuation`, `eval3Set`, `eval3Set_unique`, `Entails3`, `Valid3` |
| Proposition 7 (Exhaustiveness of $\{0, 1\}$-values, L270–278) | `mem_one_or_mem_zero_eval3Set`, `eval3Set_mem_threeValues` |
| Remark 1 & Tables 2–3 (Truth tables & undefinability of $\bot$, L280–358) | `eval3Kleene`, `eval3Set_comp_kleeneToTruthSet`, `eval3Kleene_negC`, `eval3Kleene_negI`, `eval3Set_impC_eq_negC_or`, `not_definable_falsum_in_lpFragment` |
| Lemma 1 (Failure of classical modus ponens in $\models_3$, L360–369) | `not_entails3_mpc` |
| Proposition 8 (Classical tautologies iff 3-valid, L376–392) | `isClassicalTautology_iff_valid3` |
| Lemma 2 (Uniform substitution preserves 3-validity, L394–437) | `valid3_subst_ofClassical`, `valid3_subst` |
| Lemma 3 (3-valued soundness of $(\mathbf{C+J})^-$, L438–477) | `valid3_of_provableMinus` |
| Lemma 4 (Deduction equivalence for $\models_3$, L479–486) | `valid3_ppq_iff_entails3`, `valid3_mpc_imp_iff_entails3` |
| Theorem 1 (Underivability in $(\mathbf{C+J})^-$, L488–495) | `not_provableMinus_ppq` |
| Corollary 1 (Semantic incompleteness of $(\mathbf{C+J})^-$, L497–505) | `hilbertMinus_semantically_incomplete` |
| Concluding remark on `(MPC)` (L507) | `provableCJ_ppq`, `not_sound3_provableCJ` |

## Upstream Libraries Reused

- `Cslib.Logics.Propositional.Defs` (`Cslib.Logic.PL.Proposition`) for the classical ($\mathcal{L}_{\mathbf{C}}$) and intuitionistic ($\mathcal{L}_{\mathbf{J}}$) propositional sublanguages.
- `CslibFrontier.Logics.Propositional.Semantics` (`Cslib.Logic.PL.Proposition.eval`, `eval_prop_iff_eval_bool`, `eval_prop_of_forall_eval_bool`) for Boolean and `Prop`-valued classical truth-table semantics.
- `Cslib.Logics.Kleene.Basic` (`Cslib.Logic.Kleene.Value`, its bounded lattice operations `⊥`, `⊓`, `⊔`, and De Morgan complement `ᶜ`) for the three-valued truth tables (Tables 2 and 3).

## Formalization Notes

- **Persistent formulas and intuitionistic implication**: At `main.tex:176`, the grammar for persistent formulas prints $A \to_{\mathtt{i}} A$ (with the same metavariable on both sides), whereas Footnote 1 (`main.tex:179–180`) states that every formula of $\mathcal{L}_{\mathbf{J}}$ is persistent. `Formula.IsPersistent.impI` formalizes $A \to_{\mathtt{i}} B$ for general $A, B$ (matching Footnote 1 rather than the $A \to_{\mathtt{i}} A$ typo at `main.tex:176`), and `Formula.isPersistent_ofIntuitionistic` verifies that every formula of $\mathcal{L}_{\mathbf{J}}$ is persistent.
- **Polymorphic variable type and explicit variable distinctness**: The paper fixes a countably infinite set $\mathsf{Prop}$ of propositional variables and writes distinct schematic variables $p, q \in \mathsf{Prop}$. The formalization generalizes $\mathsf{Prop}$ to an arbitrary universe-polymorphic type `Atom : Type u` (with concrete specialization `Atom = ℕ` witnessed in `nonvacuity_nat_incompleteness`). Results that rely on $p$ and $q$ being distinct (`not_entails3_mpc` / Lemma 1, `not_provableMinus_ppq` / Theorem 1) take an explicit `(hpq : p ≠ q)` hypothesis, and the semantic incompleteness corollary (`hilbertMinus_semantically_incomplete`) takes `[Nontrivial Atom]`.
- **Axiom `(CL)` over arbitrary arity**: In `HilbertAxiom.cl`, substitution instances of classical tautologies allow any variable type `β : Type u` so that the axiom schema retains all finite-arity classical tautologies even when `Atom` is finite. For every infinite `Atom` (such as $\mathsf{Prop} \cong \mathbb{N}$), `exists_same_atom_cl_instance` proves that this agrees identically with same-type substitutions $\sigma : \mathsf{Prop} \to \mathsf{Form}$ as stated in the proof of Lemma 3 (`main.tex:447`).
- **Universe polymorphism of Kripke validity**: `SemanticConsequence`, `KripkeValid`, and `SatisfiesHeredity` are parameterized by the world-carrier universe `v`; all positive validity results and negative countermodels hold uniformly for every universe level `v`.
