# Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Sedlár and Johann J. Wannenburg, *"Embedding Kozen-Tiuryn Logic into
Residuated One-Sorted Kleene Algebra with Tests"* (`arXiv:2209.10610`). All definitions,
propositions, lemmas, counterexample figures, Kozen-Tiuryn relational completeness (Theorem 1),
and the main embedding into $\mathsf{SKAT}^{*}$ (Theorem 2) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
custom axioms.

## Source & Attribution

- **Title**: *Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests*
- **Author(s)**: Igor Sedlár, Johann J. Wannenburg
- **Copyright**: Copyright © 2022 Igor Sedlár, Johann J. Wannenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10610 (`arXiv:2209.10610v1`); DOI: https://doi.org/10.1007/978-3-031-15298-6_14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live in `namespace Papers.arxiv_2209_10610` and build directly on Mathlib's
`IdemSemiring`, `KleeneAlgebra`, `KStar`, `BooleanAlgebra`, `Subsemiring`, `SetRel`,
`Relation.TransGen`, `Relation.ReflTransGen`, `IsLUB`, and `GaloisConnection`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2209_10610.Algebras` | `StarContinuous` (Def 1), `KleeneAlgebraWithTests` (Def 2), residuated idempotent semirings & `RightResiduatedKAT` (Defs 4–5), `KleeneAlgebraWithCodomain` (Def 6, Propositions 2–3), `SKAT` (Def 7, Proposition 4). |
| `Papers.arxiv_2209_10610.Models` | Binary relational residuals, codomain, adjoint, implication (Proposition 1), full relational `SKAT*`-algebra `RelAlg`, and 3-element counterexample algebra `ThreeAlg` (Figures 2–3). |
| `Papers.arxiv_2209_10610.LeftHandedKA` | Left-handed Kleene algebras (`LeftHandedKA`), finite matrices (`FinMat`), and the finite semigroup star-splitting theorem (`semigroup_star_splitting`). |
| `Papers.arxiv_2209_10610.LogicS` | Multi-sorted syntax (`STest`, `SProg`, `SForm`, `SItem`, `SEnv`), relational models (`KozenTiurynModel`, Def 3), sequent calculus `Provable` (Figure 1), `soundness`, and quotient `SProgQuot`. |
| `Papers.arxiv_2209_10610.GuardedStrings` | Boolean test atoms (`At`, `atomProg`, `atomQuot`) and guarded-string semantics (`GString`, `GSLang`, `gsCoalesce`, `gsProg`). |
| `Papers.arxiv_2209_10610.LeftHandedKAT` | Antimirov partial derivatives (`eps`, `pderiv`, `pdClosure`) and unconditional left-handed KAT completeness (`left_handed_kat_completeness`). |
| `Papers.arxiv_2209_10610.Completeness` | Guarded DFAs (`GDFA`), closure under difference/coalesced product, Kleene state elimination (`exists_prog_of_gdfa`), sequent normalization, linear trace models (`traceModel`), and Kozen-Tiuryn completeness (`kozen_tiuryn_completeness`, Theorem 1). |
| `Papers.arxiv_2209_10610.Embedding` | `SKATTerm`, equational theories `EqValidInSKAT`/`EqValidInSKATStar`/`LeValidInSKATStar`, translation `tr*` (Def 8), Lemmas 1–2 (`lem_embedding_1`, `lem_embedding_2`), main embedding (`thm_embedding`, Theorem 2), and non-vacuity witnesses. |

## Paper-to-Lean Declaration Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2209_10610.*`) |
| :--- | :--- |
| Definition 1 (`main.tex:109-121`): `KA` & `*`-continuity | `Mathlib` `KleeneAlgebra`, `StarContinuous`, `starContinuous_le_iff` |
| Definition 2 (`main.tex:125-134`): `KAT` | `KleeneAlgebraWithTests`, `KleeneAlgebraWithTests.testBooleanAlgebra`, `trivialKAT` |
| Definition 3 (`main.tex:158-177`): Models & validity of $\mathsf{S}$ | `STest`, `SProg`, `SForm`, `SItem`, `SEnv`, `KozenTiurynModel`, `ValidIn`, `Valid` |
| Figure 1 (`fig:S`, `main.tex:188-214`): Sequent calculus $\mathsf{S}$ | `Provable` |
| Theorem 1 (`thm:KT-completeness`, `main.tex:183-185`): Completeness of $\mathsf{S}$ | `soundness`, `kozen_tiuryn_completeness` |
| Definition 4 (`main.tex:224-235`): Residuated idempotent semirings | `RightResiduatedIdemSemiring`, `LeftResiduatedIdemSemiring`, `ResiduatedIdemSemiring`, `le_rres_zero_zero`, `le_lres_zero_zero` |
| Definition 5 (`main.tex:239-245`): Right-residuated `KAT` (`RKAT`) | `RightResiduatedKAT` |
| Figure 2 (`fig:res_not_comp`, `main.tex:251-284`) | `ThreeAlg`, `fig_res_not_comp` |
| Proposition 1 (`prop:teTo`, `main.tex:301-306`) | `relCod_galoisConnection`, `prop_teTo` |
| Definition 6 (`main.tex:323-331`): `KAC` | `KleeneAlgebraWithCodomain`, `cod` |
| Proposition 2 (`prop:KAC1`, `main.tex:335-351`) | `prop_KAC1` (and individual laws `le_mul_cod`, `cod_mul`, `cod_le_one`, `cod_zero`, `cod_add`, `cod_cod`, `cod_mul_cod`, `cod_mul_le`, `cod_le_of_le_mul_cod`) |
| Proposition 3 (`prop:KAC2`, `main.tex:355-363`) | `codSubsemiring`, `codBooleanAlgebra`, `KleeneAlgebraWithCodomain.toKAT`, `cod_le_ant_of_mul_cod_eq_zero` |
| Definition 7 (`main.tex:379-392`): `SKAT` | `ResiduatedKleeneAlgebra`, `SKAT` |
| Proposition 4 (`prop:properties_SKAT`, `main.tex:398-405`) | `cod_le_iff_le_adj`, `cod_adj_galoisConnection`, `cod_rres_le`, `ant_eq_cod_rres_zero`, `prop_properties_SKAT` |
| Figure 3 (`fig:cod_test_to-closed_invalid`, `main.tex:432-462`) | `ThreeAlg.instSKAT`, `fig_cod_test_to_closed_invalid` |
| Definition 8 (`main.tex:471-485`): Translation `tr*` | `SKATTerm`, `evalTerm`, `trTest`, `trProg`, `trForm`, `trItem`, `trEnv` |
| Lemma 1 (`lem:embedding-1`, `main.tex:493-498`) | `RelAlg`, `relVal`, `lem_embedding_1` |
| Lemma 2 (`lem:embedding-2`, `main.tex:517-519`) | `lem_embedding_2` |
| Theorem 2 (`thm:embedding`, `main.tex:487-489`): Embedding $\mathsf{S}$ into $\mathsf{SKAT}^{*}$ | `thm_embedding` |

## Verification

Every module builds cleanly under `--wfail` and passes the `module-system`, `axioms`, and
`runLinter` checks against `Papers.arxiv_2209_10610`.
