# The Complexity and Expressive Power of Second-Order Extended Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Complexity and Expressive Power of Second-Order Extended Logic*
by Shiguang Feng and Xishun Zhao (`arXiv:2209.04837v1`). Every result in this formalization is
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *The Complexity and Expressive Power of Second-Order Extended Logic*
- **Author(s)**: Shiguang Feng, Xishun Zhao
- **Copyright**: Copyright © 2022 Shiguang Feng, Xishun Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04837 (`arXiv:2209.04837v1`); Studies in Logic 5 (2012) 11-34
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Formalized Results

Module root: [`Papers/arxiv_2209_04837/`](Papers/arxiv_2209_04837/).

### Section 2–3: Second-Order Horn Fragments, Collapse, and Datalog

- **Syntax and semantics** ([Syntax.lean](Papers/arxiv_2209_04837/Syntax.lean)):
  [`IsRelOrConst`](Papers/arxiv_2209_04837/Syntax.lean#L73),
  [`SOFormula`](Papers/arxiv_2209_04837/Syntax.lean#L102),
  [`SOHornFormula`](Papers/arxiv_2209_04837/Syntax.lean#L791),
  and the inclusion chain
  [`soHorn_subset_soHornStar`](Papers/arxiv_2209_04837/Syntax.lean#L996),
  [`soHorn_subset_soHornR`](Papers/arxiv_2209_04837/Syntax.lean#L1002),
  [`soHornStar_subset_soHornStarR`](Papers/arxiv_2209_04837/Syntax.lean#L1008),
  [`soHornR_subset_soHornStarR`](Papers/arxiv_2209_04837/Syntax.lean#L1014).
- **Proposition 1 & Corollary 1** ([Collapse.lean](Papers/arxiv_2209_04837/Collapse.lean),
  [UniversalElim.lean](Papers/arxiv_2209_04837/UniversalElim.lean)):
  [`lemma1_forall_existsRel`](Papers/arxiv_2209_04837/Collapse.lean#L221),
  [`prop1_existential_collapse`](Papers/arxiv_2209_04837/UniversalElim.lean#L1105),
  [`corollary1_soHornR_collapse`](Papers/arxiv_2209_04837/UniversalElim.lean#L1249),
  and [`corollary1_soHornStarR_collapse`](Papers/arxiv_2209_04837/UniversalElim.lean#L1257).
- **Proposition 2, Corollary 2, Theorem 1, Remark 1** ([Datalog.lean](Papers/arxiv_2209_04837/Datalog.lean),
  [DatalogBoundedness.lean](Papers/arxiv_2209_04837/DatalogBoundedness.lean)):
  [`DatalogFormula`](Papers/arxiv_2209_04837/Datalog.lean#L334),
  [`prop2_fo_equiv_bounded_datalogR`](Papers/arxiv_2209_04837/Datalog.lean#L1326),
  [`cor2_datalogStarR_equiv_datalogR`](Papers/arxiv_2209_04837/DatalogBoundedness.lean#L262),
  [`thm1_boundedness_datalogR`](Papers/arxiv_2209_04837/DatalogBoundedness.lean#L433),
  [`remark1_unbounded_fo_equiv_datalogR`](Papers/arxiv_2209_04837/DatalogBoundedness.lean#L493).
- **Corollary 3, Lemma 2, Corollaries 4–5, Proposition 4**
  ([DatalogSeparation.lean](Papers/arxiv_2209_04837/DatalogSeparation.lean),
  [Expressiveness.lean](Papers/arxiv_2209_04837/Expressiveness.lean)):
  [`cor3_datalogStar_ssubset_datalogR`](Papers/arxiv_2209_04837/DatalogSeparation.lean#L1124),
  [`cor4_soHorn_closed_under_substructures`](Papers/arxiv_2209_04837/Expressiveness.lean#L305),
  [`soHorn_ssubset_soHornStar`](Papers/arxiv_2209_04837/Expressiveness.lean#L406),
  [`prop4_soHorn_equiv_neg_datalog`](Papers/arxiv_2209_04837/Expressiveness.lean#L857),
  [`cor5_soHornStar_subset_soHornR_equiv_soHornStarR`](Papers/arxiv_2209_04837/Expressiveness.lean#L886).

### Section 4: Fixed-Point Logics, Stratified Datalog, and Main Hierarchy

- **Theorem 2 (`DATALOG^r ≡ S-DATALOG^r ≡ FO(LFP)`)**
  ([PosFO.lean](Papers/arxiv_2209_04837/PosFO.lean),
  [FixedPoint.lean](Papers/arxiv_2209_04837/FixedPoint.lean),
  [MultiIFP.lean](Papers/arxiv_2209_04837/MultiIFP.lean),
  [MultiIFPLFP.lean](Papers/arxiv_2209_04837/MultiIFPLFP.lean),
  [FixedPointCollapse.lean](Papers/arxiv_2209_04837/FixedPointCollapse.lean)):
  [`thm2_datalogR_equiv_sdatalogR_equiv_foLFP`](Papers/arxiv_2209_04837/FixedPointCollapse.lean#L1205).
- **Proposition 3, Proposition 5, Corollary 6, and Theorem 3**
  ([BoundedFixedPoint.lean](Papers/arxiv_2209_04837/BoundedFixedPoint.lean),
  [DatalogStratified.lean](Papers/arxiv_2209_04837/DatalogStratified.lean),
  [BFPToSDatalog.lean](Papers/arxiv_2209_04837/BFPToSDatalog.lean),
  [StratifiedHorn.lean](Papers/arxiv_2209_04837/StratifiedHorn.lean),
  [ExpressivenessHierarchy.lean](Papers/arxiv_2209_04837/ExpressivenessHierarchy.lean)):
  [`prop3_sdatalog_equiv_sdatalogStar`](Papers/arxiv_2209_04837/DatalogStratified.lean#L987),
  [`sdatalog_equiv_foBFP`](Papers/arxiv_2209_04837/BFPToSDatalog.lean#L1184),
  [`prop5_soHornInf_equiv_sdatalog`](Papers/arxiv_2209_04837/ExpressivenessHierarchy.lean#L619),
  [`cor6_soHornInf_equiv_foBFP`](Papers/arxiv_2209_04837/ExpressivenessHierarchy.lean#L670),
  and [`thm3_main_expressiveness`](Papers/arxiv_2209_04837/ExpressivenessHierarchy.lean#L730).

### Section 5: Second-Order Extended Horn Logic (`SO-EHORN^r`), `Π¹₁`, and `coNP`

- **Definition 7 & Example 4** ([ExtendedHorn.lean](Papers/arxiv_2209_04837/ExtendedHorn.lean)):
  [`SOEHORNFormula`](Papers/arxiv_2209_04837/ExtendedHorn.lean#L147),
  [`Pi11Formula`](Papers/arxiv_2209_04837/ExtendedHorn.lean#L231),
  [`example4_unsat_soEhornR`](Papers/arxiv_2209_04837/ExtendedHorn.lean#L359),
  [`example4_sat_witness`](Papers/arxiv_2209_04837/ExtendedHorn.lean#L542),
  and [`example4_unsat_witness`](Papers/arxiv_2209_04837/ExtendedHorn.lean#L564).
- **Infinite separation** ([ExtendedHornSep.lean](Papers/arxiv_2209_04837/ExtendedHornSep.lean)):
  [`soEhornR_not_subset_pi11_all`](Papers/arxiv_2209_04837/ExtendedHornSep.lean#L108).
- **Theorem 4 & Corollary 8**
  ([ExtendedHornPi11.lean](Papers/arxiv_2209_04837/ExtendedHornPi11.lean),
  [ExtendedHornFinite.lean](Papers/arxiv_2209_04837/ExtendedHornFinite.lean),
  [ExtendedHornFiniteElim.lean](Papers/arxiv_2209_04837/ExtendedHornFiniteElim.lean),
  [ExtendedHornFiniteThm.lean](Papers/arxiv_2209_04837/ExtendedHornFiniteThm.lean)):
  [`pi11_to_soEhornR`](Papers/arxiv_2209_04837/ExtendedHornPi11.lean#L1474),
  [`mem_lfp_iff_exists_spo`](Papers/arxiv_2209_04837/ExtendedHornFinite.lean#L1002),
  [`evalExt_ex_iff_lfp`](Papers/arxiv_2209_04837/ExtendedHornFiniteElim.lean#L1233),
  [`thm4_soEhornR_equiv_pi11_finite`](Papers/arxiv_2209_04837/ExtendedHornFiniteThm.lean#L926),
  and [`cor8_soEhornR_collapses_pi21_finite`](Papers/arxiv_2209_04837/ExtendedHornFiniteThm.lean#L947).
- **Corollary 7 (`SO-EHORN^r` captures `coNP`)**
  ([ExtendedHornCoNP.lean](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean)):
  [`RelConstVocabulary`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L363),
  [`cor7_soEhornR_captures_coNP`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L1220),
  [`cor7_soEhornR_captures_coNP_of_isoClosed`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L1231),
  and [`relConstWitness_captures_coNP`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L1307)
  (with the direct relational specialization
  [`cor7_soEhornR_captures_coNP_relational`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L296)),
  proved over finite relation-and-constant vocabularies (`[IsRelOrConst L]`) by reducing constant
  symbols to singleton unary predicates and applying Fagin's theorem
  `Cslib.Logic.ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP` in `CslibFrontier`.

## Formalization Notes

- **Fresh equality guards in Proposition 1** (`revisedhorn.tex:396-397`):
  [`prop1_existential_collapse`](Papers/arxiv_2209_04837/UniversalElim.lean#L1105)
  captures generalized Horn existential collapse while allowing newly introduced equality and
  inequality guards on the output clauses. As shown constructively by
  [`prop1_literal_counterexample`](Papers/arxiv_2209_04837/Collapse.lean#L437),
  disallowing fresh equality guards breaks universal quantifier elimination even on guard-free
  formulas over finite structures (e.g., `∀ P ∃ R ∀ x y, (P x → R x y) ∧ (R x y → P y)`).
- **Finite-domain scope of Theorem 4 and `SO-EHORN^r` vs `Π¹₁`** (`revisedhorn.tex:1265-1311`):
  [`thm4_soEhornR_equiv_pi11_finite`](Papers/arxiv_2209_04837/ExtendedHornFiniteThm.lean#L926)
  eliminates `∀` and `∃` second-order quantifiers into `Π¹₁` over finite structures using the
  strict-partial-order witness characterization of finite least fixed points
  ([`mem_lfp_iff_exists_spo`](Papers/arxiv_2209_04837/ExtendedHornFinite.lean#L1002)).
  By compactness, [`soEhornR_not_subset_pi11_all`](Papers/arxiv_2209_04837/ExtendedHornSep.lean#L108)
  demonstrates that `SO-EHORN^r` (in fact `Π²₁-EHORN^r`) is strictly outside `Π¹₁` when infinite
  structures are included, confirming that the finite-domain hypothesis of Theorem 4 is essential.
- **Finite-domain scope of Corollary 8 (`SO-EHORN^r` collapse to `Π²₁-EHORN^r`)** (`revisedhorn.tex:1316-1322`):
  In the source paper, Corollary 8 deduces the collapse of `SO-EHORN^r` to `Π²₁-EHORN^r` on all
  structures by invoking Theorem 4 (`SO-EHORN^r ≡ Π¹₁`), whose all-structures `SO-EHORN^r ⊆ Π¹₁`
  direction is refuted by
  [`soEhornR_not_subset_pi11_all`](Papers/arxiv_2209_04837/ExtendedHornSep.lean#L108).
  Accordingly,
  [`cor8_soEhornR_collapses_pi21_finite`](Papers/arxiv_2209_04837/ExtendedHornFiniteThm.lean#L947)
  formalizes the collapse over finite structures (`[Finite M]`), while the inclusion
  `Π¹₁ ⊆ Π²₁-EHORN^r` (`pi11_to_pi21EhornR` in
  [ExtendedHornPi11.lean](Papers/arxiv_2209_04837/ExtendedHornPi11.lean)) holds on all structures.
- **Finite-domain scope and relation-and-constant encoding in Corollary 7** (`revisedhorn.tex:1312-1314`, Section 2 `revisedhorn.tex:170-189`):
  [`cor7_soEhornR_captures_coNP`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L1220) and
  [`cor7_soEhornR_captures_coNP_of_isoClosed`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L1231)
  formalize Corollary 7 on finite structures (`STRUC(τ)` in Section 2) over arbitrary finite
  relation-and-constant vocabularies (`[IsRelOrConst L]`, `RelConstVocabulary L`). Constant
  symbols are faithfully encoded as singleton unary predicates in `RelLang L` to interface with
  `Cslib.Logic.Vocabulary` and Fagin's theorem
  (`Cslib.Logic.ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP`), while
  [`cor7_soEhornR_captures_coNP_relational`](Papers/arxiv_2209_04837/ExtendedHornCoNP.lean#L296)
  exposes the direct `[L.IsRelational]` specialization.
- **Upstream `CslibFrontier` and Mathlib foundations**:
  Relation variables and inductive fixed points reuse `Cslib.Logic.FO.Operator.RelVar` and
  `RelEnv`; first-order syntax, satisfaction, and compactness reuse Mathlib's
  `FirstOrder.Language`; and Corollary 7 reuses `Cslib.Logic.ESO`, `Cslib.Logic.Vocabulary`,
  `Cslib.Complexity.coNP`, and Fagin's theorem
  `Cslib.Logic.ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP`.
