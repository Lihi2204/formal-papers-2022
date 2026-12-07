# Abductive Reasoning in Intuitionistic Propositional Logic via Theorem Synthesis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Paul Tarau, *"Abductive Reasoning in Intuitionistic Propositional Logic via Theorem Synthesis"* (`arXiv:2205.05728`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Abductive Reasoning in Intuitionistic Propositional Logic via Theorem Synthesis*
- **Author(s)**: Paul Tarau
- **Copyright**: Copyright © 2022 Paul Tarau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05728 (`arXiv:2205.05728v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical upstream carriers and theorems rather than duplicating propositional logic or combinatorics:

- **`Cslib.Logics.Propositional`**: `Proposition`, `IPL`, `CPL`, `LEM`, `Peirce`, natural deduction `Derivation` / `ND` / `ND₁`, `Equiv`, `propositionSetoid`, `instIsClassicalCPL`, `instIsClassicalLEM`, `instIsClassicalPeirce`, `lem`, `peirce`, `derivableIn_weaken_ctx`, `derivableIn_cut_away`, `derivableIn_iff_exists`, and `derivableIn_nd₁_iff_exists`.
- **`CslibFrontier.Foundations.Data.List.EraseDups`**: `List.nodup_eraseDups` and `List.eraseDups_eq_self`, used both for candidate deduplication and for the first-occurrence characterization of `part_as_equiv/2`.
- **`Mathlib`**: `HeytingAlgebra` (`Mathlib.Order.Heyting.Basic`) for the Lindenbaum–Tarski algebra of `IPL`, and `Nat.stirlingSecond` (`Mathlib.Combinatorics.Enumerative.Stirling`) for the exact cardinality of `part_as_equiv/2`.

## Module Structure

All declarations live under `namespace Papers.arxiv_2205_05728` and are re-exported by `Papers/arxiv_2205_05728.lean`:

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2205_05728/Defs.lean` | §§1–2, 3.3, 4.2 | Extended syntax `ExtFormula` (`true`, `false`, `~`, `&`, `v`, `->`, `<-`, `<->`), translation `toProposition`, Dyckhoff weights & `sequentMeasure`, `G4ip` (multiset) & `G4ipSet` (set) sequent calculi, universe-polymorphic `KripkeModel` & `Forces`, Boolean `evalBool` & `IsClassicalTautology`, and Here-and-There axiom schemas `HereAndThere` / `HereAndThereAlt`. |
| `Papers/arxiv_2205_05728/G4ip.lean` | §2.1 | Soundness and completeness of `G4ip` and `G4ipSet` with respect to `Cslib`'s `ND (IPL Atom)` (`g4ip_iff_derivableIn_ipl`, `g4ipSet_iff_derivableIn_ipl`), Dyckhoff's multiset/set equivalence (`g4ipSet_iff_g4ip`), finite rooted countermodel extraction (`g4ipSet_or_countermodel`), and Kripke soundness and completeness (`derivableIn_ipl_iff_kripkeValid`). |
| `Papers/arxiv_2205_05728/Glivenko.lean` | §§1, 2.3 | Glivenko's theorem (`glivenko_ctx`, `glivenko`: `CPL ⊢ A ↔ IPL ⊢ ¬¬A`), soundness and completeness of `CPL` for Boolean truth tables (`derivableIn_cpl_iff_isClassicalTautology`), and Section 1 truth-table row tautologies (`rowConjunction`, `classical_truth_table_row_imp`). |
| `Papers/arxiv_2205_05728/Prover.lean` | §§1, 2.2–2.3 | Faithful executable formalization of Tarau's `iprover` and `cprover` (`listSelect`, `iproverImplStep`, `iproverReduceStep`, `iproverFuel`, `iproverAux`, `iprover`, `cprover`), full soundness and completeness (`iprover_eq_true_iff`, `cprover_eq_true_iff`, `cprover_eq_true_iff_tautology`), computable decidability (`decidableDerivableInIPLList`, `decidableDerivableInIPL₁`), the Section 1 truth-table example (`intro_truth_table_example`), and Examples 1–2 (`example_iprover_test`, `example_iprover_cprover_lem_contr`). |
| `Papers/arxiv_2205_05728/Abduction.lean` | §§1, 3.1–3.4, 5 | Abducible selection (`abduciblesOf`), literal marking (`markHypos`), length-ordered sublists (`tsubsetsOfLen`, `subsetsByLength`), operator aggregation (`joinWithOp`, `joinWith`), protasis and weakest-protasis synthesis (`anyProtasis`, `weakerWith`, `weakestWith`, `weakestProtasis`), abductive explanation (`explainWith`), Section 3.2 displayed equivalences and permutation invariance (`revImpChain_equiv_and_revImp`, `impChain_equiv_and_imp`, `impChain_perm_equiv`, `andChain_perm_equiv`, `orChain_perm_equiv`), Lindenbaum–Tarski `HeytingAlgebra` (`LindenbaumAlgebra`, `instHeytingAlgebraLindenbaum`, `weakerWith_iprover_iff_lindenbaum_lt`), and general deductive-prover theorems (`protasis_trans_of_stronger`, `weakerWith_{irrefl,asymm,trans}`, `exists_weakestWith_implied_by`, `anyProtasis_eq_nil_of_contradiction`, `weakestProtasis_tautology_eq_verum`, `mem_explainWith_iff`). |
| `Papers/arxiv_2205_05728/AbductionExamples.lean` | §§3.3–3.4 | Worked Examples 3–7: Peirce's law (`example_peirce_cprover`, `example_peirce_iprover`, `example_peirce_iprover_fin2`, plus Cslib equivalence `ipl_peirce_iff_ipl_lem_iff_cpl`), implication aggregator / Horn clause synthesis (`implAggr_imp_iff`, `example_impl_aggr`, `example_impl_aggr_fin4`), contradiction (`example_contra_test`), Here-and-There disjunctive protasis (`example_here_and_there_cprover`, `example_here_and_there_iprover`, `example_here_and_there_iprover_fin2`), and `why_wet` (`example_why_wet`, `example_why_wet_fin4`). |
| `Papers/arxiv_2205_05728/Mints.lean` | §§4.1–4.2 | Mints' eight clause forms (`IsMintsClause`), linear-size normal-form transformation (`mintsTransform`, `mintsTransform_all_clauses`, `mintsTransform_length_le`), Mints' equiprovability theorem (`mints_equiprovability`), `part_as_equiv/2` reverse generator (`complementMasks`, `fillMask`, `partAsEquivList`), first-occurrence characterization and duplicate-freeness (`mem_partAsEquivList_iff`, `nodup_partAsEquivList`), Stirling number cardinality (`length_partAsEquivList_eq_stirlingSecond`), Example 8 (`example_part_as_equiv_4`, `example_part_as_equiv_4_fin2`), and Tarau's Mints DCG premise synthesis (`mintsFormulaSteps`, `mintsConjuncts`, `anyMintsPremise`, `weakestMintsPremise`, `mem_anyMintsPremise_sound`). |
| `Papers/arxiv_2205_05728/MintsExamples.lean` | §4.2 | Example 9 on the Here-and-There axiom (`example_mints_ht_cprover`, `example_mints_ht_iprover`, `example_mints_ht_iprover_fin2`), `example_imp_neg_iff_neg` (`iprover ((g → ¬g) ↔ ¬g) = true`), and the Alternative Here-and-There Axiomatization Theorem (`hereAndThere_iff_hereAndThereAlt`). |

## Source-to-Lean Coverage Map (`main.tex`)

Every compiled mathematical claim, calculus rule, equivalence, algorithm, and worked example in `main.tex` is formalized 1:1:

- **Section 1 (`main.tex:486-520`)**: Truth-table row tautologies (`classical_truth_table_row_imp`), worked truth-table example (`intro_truth_table_example`), and Lindenbaum–Tarski `HeytingAlgebra` (`LindenbaumAlgebra`, `instHeytingAlgebraLindenbaum`).
- **Section 2.1 (`main.tex:535-575`)**: Dyckhoff's `G4ip` multiset calculus and `G4ipSet` set calculus (`G4ip`, `G4ipSet`), equivalence with intuitionistic natural deduction (`g4ip_iff_derivableIn_ipl`, `g4ipSet_iff_derivableIn_ipl`), multiset/set equivalence (`g4ipSet_iff_g4ip`), and Kripke completeness (`derivableIn_ipl_iff_kripkeValid`).
- **Section 2.2 (`main.tex:577-661`)**: Extended formula syntax (`ExtFormula`), Tarau's `iprover` (`iprover`, `iprover_eq_true_iff`), and Example 1 (`example_iprover_test`).
- **Section 2.3 (`main.tex:662-684`)**: Glivenko's theorem (`glivenko`, `glivenko_ctx`), `cprover` (`cprover`, `cprover_eq_true_iff`, `cprover_eq_true_iff_tautology`), and Example 2 (`example_iprover_cprover_lem_contr`).
- **Section 3.1–3.2 (`main.tex:685-780`)**: `abduciblesOf`, `markHypos`, `tsubsetsOfLen`, `subsetsByLength`, `joinWithOp`, `joinWith`, `anyProtasis`, and the two displayed equivalences (`revImpChain_equiv_and_revImp`, `impChain_equiv_and_imp`) plus permutation invariance (`impChain_perm_equiv`, `andChain_perm_equiv`, `orChain_perm_equiv`).
- **Section 3.3 (`main.tex:781-866`)**: `weakerWith`, `weakestWith`, `weakestProtasis`, strict partial order and existence of weakest elements (`weakerWith_{irrefl,asymm,trans}`, `weakerWith_iprover_iff_lindenbaum_lt`, `exists_weakestWith_implied_by`), tautology and contradiction theorems (`weakestProtasis_tautology_eq_verum`, `anyProtasis_eq_nil_of_contradiction`), and Examples 3–6 (`example_peirce_iprover`, `example_peirce_cprover`, `ipl_peirce_iff_ipl_lem_iff_cpl`, `implAggr_imp_iff`, `example_impl_aggr`, `example_contra_test`, `example_here_and_there_cprover`, `example_here_and_there_iprover`).
- **Section 3.4 (`main.tex:867-907`)**: `explainWith`, exact specification (`mem_explainWith_iff`), and Example 7 (`example_why_wet`).
- **Section 4.1 (`main.tex:908-968`)**: Mints clauses (`IsMintsClause`), linear-size transformation (`mintsTransform`, `mintsTransform_length_le`), Mints' equiprovability theorem (`mints_equiprovability`), and Mints DCG generators (`mintsFormulaSteps`, `mintsConjuncts`, `anyMintsPremise`, `mem_anyMintsPremise_sound`).
- **Section 4.2 (`main.tex:969-1039`)**: `partAsEquivList`, first-occurrence characterization (`mem_partAsEquivList_iff`), Stirling number cardinality (`length_partAsEquivList_eq_stirlingSecond`), Example 8 (`example_part_as_equiv_4`), `weakestMintsPremise`, Example 9 (`example_mints_ht_cprover`, `example_mints_ht_iprover`), `example_imp_neg_iff_neg`, and the Alternative Here-and-There Axiomatization Theorem (`hereAndThere_iff_hereAndThereAlt`).
- **Section 5 (`main.tex:1049`)**: Transitivity of provable implication for stronger assumptions (`protasis_trans_of_stronger`).
