# Machine Space I: Weak Exponentials and Quantification over Compact Spaces

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter F. Faul and Graham Manuell, *Machine Space I: Weak exponentials and quantification over compact spaces* (`arXiv:2209.11339v6`, DOI: `10.46298/lmcs-22(2:2)2026`, *Logical Methods in Computer Science*, 2026).

## Formalization Notes

Source: Peter F. Faul and Graham Manuell, *Machine Space I: Weak exponentials and quantification over compact spaces*, `arXiv:2209.11339v6` (DOI: `10.46298/lmcs-22(2:2)2026`).

- **Commented-out pointfree quotient subsection**: In `main.tex` (`arXiv:2209.11339v6`), the subsection on pointfree quotients of machine space (triquotients and semi-open quotients, formerly Section 3.2.2 in earlier versions) is commented out. The corresponding definitions and propositions (`IsTriquotient`, `triquotiency_retract`, `triquotient_reconstructs_eval`, `IsSemiOpenQuotient`, `isSemiOpenQuotient_of_section`, `isContinuousPreorder_of_semiOpenQuotient_machineSpace`) are nonetheless formalized in `Papers/arxiv_2209_11339/WeakExponential.lean`.

## Source & Attribution

- **Title**: *Machine Space I: Weak exponentials and quantification over compact spaces*
- **Author(s)**: Peter F. Faul, Graham Manuell
- **Copyright**: Copyright © 2022 Peter F. Faul, Graham Manuell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11339 (`arXiv:2209.11339v6`); DOI: https://doi.org/10.46298/lmcs-22(2:2)2026; Logical Methods in Computer Science, Volume 22, Issue 2 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, and corollary in `main.tex` (Sections 2–4) is formalized in `namespace Papers.arxiv_2209_11339` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/Topology/Order/ScottExponential.lean`: Scott-open lattice isomorphism `Order.powersetScottOpensOrderIso`, quotient characterization for surjective Scott-continuous maps, completely distributive frames and continuous posets, and directed completeness / continuity / subspace Scott topology of Scott-closed subsets.
- `PaperLib/Order/Frame/Presentation.lean`: free frames `Order.FreeFrame`, free poset frames `Order.FreePosetFrame`, frame congruences `Order.FrameCon`, generators-and-relations presentations `Order.FramePresentation`, and free frame coproducts `Order.FreeFrameCoprod`.

### Paper Modules (`namespace Papers.arxiv_2209_11339`)

- `Papers/arxiv_2209_11339.lean`: Root re-export module.
- `Papers/arxiv_2209_11339/Defs.lean`: Core definitions from Sections 2–3 — the Sierpiński frame `SierpinskiFrame`, idealised machines `IdealisedMachine` (Definition 3.4), machine space `MachineSpacePt G` (Definition 3.3), basic box opens `boxOpen`, non-extensional robot executions `RobotExecution` (Model 3.7), coproduct presentations `CoprodPresentation`, and spatial weak evaluation / quotient maps (`spatialWeakEval`, `spatialMachineQuot`).
- `Papers/arxiv_2209_11339/QuotientSpace.lean`: Quotient topology on opens (Lemma 3.11 & Corollary 3.12), continuity and universal property of `scottEval`, agreement of $\overline{q}$ and $q$ for locally compact spaces (Lemma 3.13), local compactness from a continuous section of $\overline{q}$ (Proposition 3.14), and exponentiability when $\overline{q} \times X$ is a quotient map (Proposition 3.15).
- `Papers/arxiv_2209_11339/WeakExponential.lean`: Universal adjunction for $\Sigma^{\Sigma^G}$, weak exponential lift for $X$ (Definition 3.1 & Proposition 3.2), pointfree quotient map $q$ and section characterization (Definition 3.9, Proposition 3.10 & Lemma 3.13), and the commented-out pointfree quotient results from `main.tex` (triquotient reconstruction of evaluation and local compactness from semi-open quotients).
- `Papers/arxiv_2209_11339/Compactness.lean`: Universal quantification algorithm (Algorithm 1) and soundness/completeness (Theorem 4.1), cover opens $\bigvee_{S \in \mathcal{C}} \bigwedge_{F \in S} \boxtimes F$ (Corollary 4.6), compact sublocale generalization, Hofmann–Mislove converse (Section 4.2), and closed dcpo domain embeddings with factored algorithm correctness (Section 4.3).
- `Papers/arxiv_2209_11339/Examples.lean`: Concrete compact space examples from Section 4 — Cantor space $2^\mathbb{N}$ finite cover criterion and compactness (Example 4.3), closed partial-function dcpo embedding and prefix poset presentation (Section 4.3), and the closed unit interval `[0, 1]` (Example 4.4 & Section 4.3).

## Paper-to-Lean Correspondence

| Paper Location | Lean Declaration (`Papers.arxiv_2209_11339`) |
| --- | --- |
| Section 2.1, Sierpiński frame $\Sigma \cong \mathrm{Fr}\langle \top \mid \rangle$ | `SierpinskiFrame`, `sierpinskiFreeFrameOrderIso` |
| Section 3.1–3.2, Machine space $\Sigma^{\Sigma^G}$ (Definition 3.3), idealised machines (Definition 3.4) & box opens $\boxtimes F$ | `IdealisedMachine`, `MachineSpacePt`, `MachineSpaceOpens`, `boxOpen` |
| Section 3.2, Model 3.7 (mobile machines / robot execution model) | `RobotExecution`, `RobotExecution.exists_distinct_same_machine` |
| Section 2.1 & 3.1, Coproduct presentation $M \oplus \langle G \mid R \rangle$ | `coprodPresentationRel`, `CoprodPresentation`, `CoprodPresentation.inl`, `CoprodPresentation.inr`, `CoprodPresentation.lift` |
| Section 3.1 & 3.3, Spatial weak evaluation $\widetilde{\mathrm{ev}}$ & quotient $\overline{q}$ | `freeFrameEvalOpen`, `weakEvalOpen`, `spatialWeakEval`, `spatialMachineQuot`, `spatialWeakEval_iff_mem_spatialMachineQuot` |
| Section 3.1, Definition 3.1 & Proposition 3.2 (weak exponential) | `expTransposeHom`, `expAdjunctionEquiv`, `coprodPresentationMapInl_comp`, `weakExponential_lift` |
| Section 3.3, Definition 3.9 & Proposition 3.10 (pointfree quotient $q$ and section $s$) | `pointfreeQuotMap`, `pointfreeQuotStar`, `locCptEvalOpen`, `exists_pointfreeSection` |
| Section 3.3, Lemma 3.11 & Corollary 3.12 (Scott quotient topology on $\mathcal{O}X$) | `isQuotientMap_scott_of_surjective_scottContinuous`, `isQuotientMap_spatialMachineQuot`, `isOpen_scott_opens_iff_preimage_spatialMachineQuot` |
| Section 3.3, Lemma 3.13 ($\overline{q} = q$ when $X$ is locally compact) | `coprodPresentationMapInl_pointfreeQuotStar_locCptEvalOpen`, `scottEval`, `continuous_scottEval`, `scottEval_universal`, `existsUnique_exponentialTranspose_spatialWeakEval`, `spatialMachineQuot_eq_exponentialMap` |
| Section 3.3, Proposition 3.14 (continuous section of $\overline{q}$ implies local compactness) | `evalFromSection`, `continuous_evalFromSection`, `evalFromSection_universal`, `coreCompactSpace_of_section_spatialMachineQuot` |
| Section 3.3, Proposition 3.15 (exponentiability when $\overline{q} \times X$ is a quotient map) | `continuous_scottEval_of_isQuotientMap_prodMap`, `scottEval_exponential_of_isQuotientMap_prodMap`, `coreCompactSpace_of_isQuotientMap_prodMap_spatialMachineQuot` |
| Section 3.3 (commented-out subsection in `main.tex`), Triquotient reconstruction of evaluation | `IsTriquotient`, `triquotiency_retract`, `triquotient_reconstructs_eval` |
| Section 3.3 (commented-out subsection in `main.tex`), Semi-open quotients & local compactness | `IsSemiOpenQuotient`, `isSemiOpenQuotient_of_section`, `isContinuousPreorder_of_semiOpenQuotient_machineSpace` |
| Section 4.1, Algorithm 1 & Theorem 4.1 (universal quantification algorithm & correctness) | `IsFiniteCover`, `algUniversalHalts`, `coversPresentation`, `coversPresentation_iff_forall_haltsAt`, `algorithm_correctness` |
| Section 4.2, Corollary 4.6 (cover opens) & Hofmann–Mislove converse | `coversOpen`, `mem_coversOpen_iff_general`, `mem_coversOpen_iff_of_compact`, `sublocaleRel`, `sublocalePresentationOrderIso`, `sublocale_mem_coversOpen_iff`, `isCompactElement_top_of_isOpen_covers` |
| Section 4.3, Domain embeddings & factored algorithm | `ClosedScottSubdcpo`, `domainQuot`, `domainSection`, `factoredAlgUniversalHalts`, `factored_algorithm_correctness`, `factoredAlgUniversalHalts_iff_forall_pt` |
| Section 4.1 & 4.3, Example 4.3 (Cantor space $2^\mathbb{N}$ & domain embedding) | `CantorGen`, `cantorRel`, `cantorClosureRel`, `cantor_isFiniteCover_iff`, `isCompactElement_top_cantorPresentation`, `cantorClosedSet`, `isClosed_cantorClosedSet`, `cantorPartialOrderIso`, `cantorSection` |
| Section 4.3, Cantor space prefix poset presentation | `BinaryPrefix`, `prefixCantorRel`, `prefixCantorClosureRel`, `prefixCantor_finiteCover_iff`, `prefixTest`, `prefixTest_iff` |
| Section 4.1 & 4.3, Example 4.4 (closed unit interval $[0, 1]$) | `RatOpenInterval`, `ratIntervalOpen`, `ratIntervalEmbed`, `continuous_ratIntervalEmbed`, `injective_ratIntervalEmbed`, `isCompactElement_top_opens_Icc_zero_one`, `ratIntervalPrincipalPoint` |
