# On Pitts' Relational Properties of Domains (`arXiv:2207.07053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Arthur Azevedo de Amorim, *"On Pitts' Relational Properties of Domains"* (`arXiv:2207.07053`), proving all four constructions of recursive relations on minimal invariants (Knaster–Tarski, inverse limits / Smyth–Plotkin, Banach's fixed-point theorem on COFEs, and Kleene's fixed-point theorem on canonical embeddings), together with the Karoubi-envelope support and concrete domain-theoretic witnesses, unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *On Pitts' Relational Properties of Domains*
- **Author(s)**: Arthur Azevedo de Amorim
- **Copyright**: Copyright © 2022 Arthur Azevedo de Amorim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07053 (`arXiv:2207.07053v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2207_07053` and are re-exported by `Papers/arxiv_2207_07053.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2207_07053/CpoCategory.lean` | `CPO`-categories, `CPO`-functors, pointed objects, pointed `CPO`-categories, `ωCPO`, `PointedCPO`, `StrictPointedCPO`, projection approximants `π_n`, minimal invariants, and uniqueness up to canonical isomorphism. |
| `Papers/arxiv_2207_07053/RelationalStructure.lean` | `CLatInf`, `RelationalStructure`, `RelCat`, `IsAdmissible`, `RelationalAction`, lifted functors, Examples 1.2 & 1.4 (with counterexample and repair), and Proof 1 (Knaster–Tarski) of Theorem 1.1 with uniformity. |
| `Papers/arxiv_2207_07053/InverseLimit.lean` | Embedding-projection pairs (`EPPair`, `CEmb`, `CProj`), limit-colimit coincidence (`bilimit_tfae`), Smyth–Plotkin `inverse_limit_construction`, creation of bilimits by admissible relational structures, dual direct-image formula, `inverse_limit_lifting`, and Proof 2 of Theorem 1.1. |
| `Papers/arxiv_2207_07053/BanachFixedPoint.lean` | `OFE`, `COFE`, `IsContractive`, `IsNonExpansive`, `banach_fixedPoint`, `StepIndexed`, `later`, ultrametric `OFEMetric` with `CompleteSpace` and `ContractingWith (1 / 2)`, `UniformRel`, `uniformRelCOFE`, `isContractive_uniformPsi`, and Proof 3 of Theorem 1.1 (with uniqueness). |
| `Papers/arxiv_2207_07053/KleeneFixedPoint.lean` | `kleene_fixedPoint`, thin slice categories `CEmbOver` and `RelEmbOver`, canonical embeddings `CanonicalEmb` and `CanonicalRelEmb`, continuous operators `canonicalEmbOp` and `canonicalRelEmbOp`, and Proof 4 of Theorem 1.1. |
| `Papers/arxiv_2207_07053/Karoubi.lean` | Idempotent splittings (`IdempotentSplitting`, `splitting_unique_iso`, `HasChosenSplittings`), universal property of `Karoubi C` (reusing Mathlib's `CategoryTheory.Idempotents.Karoubi`), `PointedCpoCategory (Karoubi C)`, `karoubiRelationalStructure`, `karoubiRelEquivalence`, and preorder equivalences `canonicalEmb_preorder_equiv` and `canonicalRelEmb_preorder_equiv`. |
| `Papers/arxiv_2207_07053/Witnesses.lean` | `hasEmbChainBilimits_strictPointedCPO`, `LiftedCPO`, `liftedHomFunctor`, `liftedHomRelAction`, and non-degenerate joint non-vacuity witnesses on the reflexive domain `D ≅ (D →_⊥ D)_⊥` as well as `StepIndexed ℕ`, `OFEMetric`, `kleene_fixedPoint`, and `Karoubi StrictPointedCPO`. |

## Correspondence with Source Paper

Every compiled definition, lemma, theorem, corollary, example, and remark in `main.tex` (`arXiv:2207.07053`) is formalized in `namespace Papers.arxiv_2207_07053`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §1 `CPO`-categories, `CPO`-functors, pointed objects (`main.tex:186-226`) | `CpoCategory`, `CpoFunctor`, `PointedObj`, `PointedCpoCategory`, `instCpoCategoryωCPO`, `PointedCPO`, `StrictPointedCPO`, `IsMinimalInvariant`, `minimalInvariantIso` |
| §1 Theorem `thm:minimal-invariant-relations` (`main.tex:136-145`) | `minimal_invariant_relations` (Proof 1: Knaster–Tarski), `minimal_invariant_relations_via_inverseLimit` (Proof 2), `minimal_invariant_relations_via_banach` (Proof 3, with `∃!`), `minimal_invariant_relations_via_kleene` (Proof 4) |
| §1 Relational structures (`main.tex:228-266`) | `CLatInf`, `RelationalStructure`, `pullbackHom`, `IsRelHom`, `RelCat`, `relProj` |
| §1 Example `ex:relational-structure` (`main.tex:242-251`) | `binaryRelStructure` |
| §1 Lemma `lem:relational-structure-properties` (`main.tex:268-280`) | `isRelHom_id_iff`, `isRelHom_pullback`, `isRelHom_comp_iff`, `isRelHom_iInf_iff` |
| §1 Admissibility & Example `ex:admissible-relational-structure` (`main.tex:282-299`) | `IsAdmissibleRel`, `IsAdmissible`, `AdmissibleBinaryRel`, `not_admissibleBinaryRel_preimage_of_nonStrict`, `admissibleBinaryRelStructure`, `instIsAdmissibleBinaryRelStructure` (see `## Formalization Notes`) |
| §1 Relational actions & lifted functors (`main.tex:301-308`, `463-482`) | `RelationalAction`, `RelationalAction.liftedFunctor`, `RelationalAction.ofLiftedFunctor`, `instPointedCpoCategoryRelCat` |
| §1 Proof 1 & Remark `rem:uniformity` (`main.tex:317-352`) | `knasterTarskiOp`, `knasterTarskiRel`, `knasterTarskiRel_eq`, `knasterTarskiRel_uniform`, `minimal_invariant_relations_uniform` |
| §2 Embedding-projection pairs & `F^e` (`main.tex:374-396`) | `EPPair`, `EPPair.p_unique`, `EPPair.e_unique`, `CEmb`, `CProj`, `cEmbOpEquivCProj`, `epFunctor`, `isInitialTerminalCEmb` |
| §2 Theorem `thm:bilimit-definition` (`main.tex:397-414`) | `EmbCocone`, `ProjCone`, `IsBilimit`, `IsBilimit.isColimit`, `IsBilimit.isLimit`, `embCoconeOfIsColimit`, `embCoconeOfIsLimit`, `bilimit_tfae`, `epFunctor_preserves_bilimit` |
| §2 Theorem `thm:inverse-limit-construction` (`main.tex:420-461`) | `HasEmbChainBilimits`, `iterEmbChain`, `shiftedIterCocone`, `inverse_limit_construction`, `isBilimit_minimalInvariantEmbCocone` |
| §2 Lemma `lem:bilimits-relational-structures` (`main.tex:486-514`) | `bilimitRel`, `bilimitRelCocone`, `bilimits_relational_structures`, `isLimit_bilimitRelCocone` |
| §2 Remark (Dual characterization) (`main.tex:516-525`) | `directImage`, `galoisConnection_directImage_pullback`, `bilimitRel_eq_iSup_directImage` |
| §2 Corollary `cor:inverse-limit-lifting` & Proof 2 (`main.tex:527-546`) | `inverse_limit_lifting`, `minimal_invariant_relations_via_inverseLimit` |
| §3 OFEs, Cauchy sequences, COFEs (`main.tex:572-604`) | `OFE`, `IsCauchy`, `IsLimit`, `IsLimit.unique`, `COFE`, `StepIndexed`, `instCOFEStepIndexed` |
| §3 Theorem `thm:banach` (`main.tex:606-613`) | `IsContractive`, `banach_fixedPoint` |
| §3 Remark (Connection to metric spaces) (`main.tex:615-624`) | `OFEMetric`, `ofeDist`, `instMetricSpaceOFEMetric`, `instCompleteSpaceOFEMetric`, `isContractive_contractingWith_half` |
| §3 Remark (Defining later) (`main.tex:626-638`) | `later`, `isContractive_later`, `IsNonExpansive`, `isContractive_comp_later` |
| §3 Lemma `lem:uniform-cofe` (`main.tex:656-707`) | `UniformRel`, `uniform_rel_equiv_iff`, `uniformRelCOFE` |
| §3 Lemma `lem:contractive-action` & Proof 3 (`main.tex:712-757`) | `uniformPsi`, `isContractive_uniformPsi`, `isUniform_of_fixed_eq`, `minimal_invariant_relations_via_banach` |
| §4 Theorem `thm:kleene` (`main.tex:764-769`) | `kleene_fixedPoint` |
| §4 Slice preorders & Proof 4 (`main.tex:779-852`) | `CEmbOver`, `instSubsingletonHomCEmbOver`, `RelEmbOver`, `instSubsingletonHomRelEmbOver`, `relEmbOver_pullback_comm`, `CanonicalEmb`, `CanonicalRelEmb`, `canonicalEmbOp`, `canonicalRelEmbOp`, `minimal_invariant_relations_via_kleene` |
| §4 Remark (Karoubi envelope & canonical embeddings) (`main.tex:854-869`) | `IdempotentSplitting`, `splitting_unique_iso`, `HasChosenSplittings`, `karoubiLift`, `karoubi_free_splitting`, `karoubiUniversalEquiv`, `instCpoCategoryKaroubi`, `instPointedCpoCategoryKaroubi`, `karoubiRelationalStructure`, `instIsAdmissibleKaroubiRelationalStructure`, `karoubiRelEquivalence`, `canonicalEmb_preorder_equiv`, `canonicalRelEmb_preorder_equiv` |

Note that `main.tex` also includes a conditional appendix block (`\ifappendix ... \fi`, disabled by `\appendixfalse`) detailing the Karoubi envelope and canonical embeddings summarized in the compiled Remark at `main.tex:854-869`; the corresponding mathematical constructions are formalized in `KleeneFixedPoint.lean` and `Karoubi.lean` on top of Mathlib's `CategoryTheory.Idempotents.Karoubi`.

## Formalization Notes

- **Strictness requirement in Example 1.4 (`ex:admissible-relational-structure`, `main.tex:292-299`, `arXiv:2207.07053`)**:
  Section 1 introduces $\mathsf{CPO}_\bot$ (`main.tex:213-216`) as the full subcategory of $\mathsf{CPO}$ on pointed CPOs, whose morphisms are all continuous functions (not necessarily strict). Example 1.4 (`main.tex:292-299`) then states that restricting Example 1.2 to $\mathsf{CPO}_\bot$ and admissible binary relations (subsets of $X \times X$ containing $(\bot, \bot)$ and closed under chains) yields an admissible relational structure under inverse image. However, for a non-strict continuous function $f : X \to Y$ with $f(\bot) \neq \bot$, the inverse image $(f \times f)^{-1}(S)$ of an admissible binary relation $S$ need not contain $(\bot, \bot)$. We formalize a concrete counterexample on $X = \mathcal{P}(\{\star\})$ with $f = \mathrm{const}_{\{\star\}}$ and $S = \{(\emptyset, \emptyset)\}$ in `Papers.arxiv_2207_07053.not_admissibleBinaryRel_preimage_of_nonStrict`, and formalize the standard strict-morphism refinement (`Papers.arxiv_2207_07053.StrictPointedCPO`, restricting to strict continuous functions $f(\bot) = \bot$) on which admissible binary relations form an admissible relational structure (`Papers.arxiv_2207_07053.admissibleBinaryRelStructure`, `Papers.arxiv_2207_07053.instIsAdmissibleBinaryRelStructure`). `Papers/arxiv_2207_07053/Witnesses.lean` further shows that `StrictPointedCPO` has all bilimits of chains of embeddings (`hasEmbChainBilimits_strictPointedCPO`) and supports the non-trivial reflexive domain $D \cong (D \to_\bot D)_\bot$ (`reflexiveDomain_minimal_invariant_witness`), where all four proofs of Theorem 1.1 apply and produce the same unique non-degenerate recursive relation $R_D$ ($R_D \neq \bot$, $R_D \neq \top$).
