# Automating Reasoning with Standpoint Logic via Nested Sequents

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim S. Lyon and Lucía Gómez Álvarez, *"Automating Reasoning with Standpoint Logic via Nested Sequents"* (`arXiv:2205.02749v1`, KR 2022 / arXiv `cs.LO`, `CC BY 4.0`).

All definitions, syntactic normalizations, nested sequent derivations, soundness and general completeness theorems, constructive thread-zipping proof reconstruction, finite counter-model extraction, polynomial-time verification, $\mathrm{coNP}$-completeness, worst-case complexity optimality, and statement-discrepancy counterexamples and repairs are proved in `Papers.arxiv_2205_02749` (building on `PaperLib.Computability.Complexity.CoNP`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All findings below refer strictly to the compiled source of Tim S. Lyon and Lucía Gómez Álvarez, *"Automating Reasoning with Standpoint Logic via Nested Sequents"* (`arXiv:2205.02749v1`). Both discrepancies admit local repairs: compiling counterexamples on genuine carriers under standard Lean axioms are proved in `Papers/arxiv_2205_02749/Errata.lean`, adjusted formulations are formalized in `ColoredSearch.lean`, `SearchSequent.lean`, and `ProofSearch.lean`, and all downstream theorems (Lemma 2, Theorems 2–4, and Corollary 1(1)–(4)) hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Incompleteness of Syntax-Tree Colorings Across Independent Standpoint Nestings

### Source Location
- `proof-search.tex:12-38` (Definition 7), `alg1.tex:3-11` (Algorithm 1), `alg2.tex:3-41` (Algorithm 2 Part I), `alg3.tex:4-36` (Algorithm 2 Part II), `proof-search.tex:67-71` (Lemma 2), `proof-search.tex:233-241` (Theorem 3, item 1).

### Note
Definition 7 (`def:colored-formula`) associates each proper coloring $\widetilde{\varphi} \in \mathrm{pcs}(\varphi)$ directly with syntactic nodes of the input formula $\varphi$, committing each conjunction $\psi_1 \land \psi_2$ occurring inside $\varphi$ to either its left branch (inactivating $\psi_2$) or its right branch (inactivating $\psi_1$) once and for all. When bottom-up proof search expands a universal possibility modality $\Diamond_\star(\psi_1 \land \psi_2)$ or copies a formula into multiple standpoint nestings $(s_1)[\Sigma_1]_{\pi_1}$ and $(s_2)[\Sigma_2]_{\pi_2}$, every nesting inherits the *same* syntax-tree coloring of $\psi_1 \land \psi_2$. In $\mathsf{NS}(\mathcal{V})$, however, the $\land_{\mathsf{r}}$ rule may split the left conjunct in one nesting and the right conjunct in another; a single syntax-tree coloring cannot capture distinct conjunctive choices per nesting, causing literal `coloredProve` to fail to saturate any open branch and falsely accept invalid sequents.

### Compiling Counterexample (`Papers/arxiv_2205_02749/Errata.lean`)
Take $\mathcal{S} = \{\star, s_1, s_2\}$ (`Err1Standpoint`), empty antecedent $\Gamma = \emptyset$, and
$$\varphi_{\mathrm{err1}} := (\Box_{s_1} \neg p \lor \Box_{s_2} q) \lor \Diamond_\star(p \land \neg q)$$
(`err1Implication`). Then:
- `err1Implication_not_valid` proves `¬ err1Implication.Valid .star` using the explicit two-precisification standpoint model `err1CounterModel` ($\sigma(s_1) = \{0\}$, $\sigma(s_2) = \{1\}$, $\sigma(\star) = \{0, 1\}$, $\delta(p) = \delta(q) = \{0\}$), falsifying $\varphi_{\mathrm{err1}}$ at precisification `0` (`err1_not_satisfied_at_zero`).
- `err1_not_derivable` proves `err1Implication` is not derivable in $\mathsf{NS}(\mathcal{V})$.
- `err1Formula_pcs_eq` proves `err1Formula.pcs = {err1PhiL, err1PhiR}`, and `err1_no_saturated_from_pcs` proves that for both proper colorings and *every* rule-application order of `ColoredProofStep`, no reachable colored sequent can satisfy `ColoredSequent.IsSaturated .star` (both nestings $(s_1)[\neg p]_{\pi_1}$ and $(s_2)[q]_{\pi_2}$ receive the same branch of $p \land \neg q$ via $\Diamond_\star$, creating a clash in one nesting regardless of which conjunct is active).
- `err1_coloredProve_eq_true` proves `coloredProve .star err1Implication = true`, directly witnessing that literal `Formula.pcs`-colored proof search accepts an invalid, underivable sequent.

### Formalization
Replace global syntax-tree colorings `Formula.pcs` with component-indexed conjunctive choices `ComponentColoring P S := ℕ → Formula P S → Bool` (finitely quantified over `FiniteColoring (1 + Fintype.card S + φ.sufoCard) φ.subformulas` in `SearchSequent.lean` and `ProofSearch.lean`). Each component index $i$ independently selects left or right on any conjunction `a ∧ b` expanded in component $i$, matching the branching structure of $\mathsf{NS}(\mathcal{V})$ derivations. Under this repair:
- `err1_prove_eq_false` proves `prove .star err1Implication = false`.
- `buildProof` and `derivable_of_proofSearch_all_true` establish Lemma 2 (`lem:build-proof`), `prove_eq_true_iff_valid` and `prove_normalizeStar_eq_true_iff_valid` establish Theorem 3 (`thm:correctness`), and `NestedSequent.complete` establishes Theorem 2.

---

### 2. Subformula-Cardinality Size $|\Phi| = |\mathcal{S}| + |\mathrm{sufo}(\varphi)|$ vs. AST Size Under Literal `pcs` Coloring

### Source Location
- `stpoint-logic.tex:100-113` (Definition 2), `proof-search.tex:318-351` (Theorem 4 and proof), `proof-search.tex:365-366` (Corollary 1(3) proof).

### Note
Definition 2 (`DEF:subformulas`) defines $|\varphi| := |\mathrm{sufo}(\varphi)|$ (`Formula.sufoCard`) as the cardinality of the *set* of distinct subformulae, and Section 4 defines $|\Phi| := |\mathcal{S}| + |\varphi|$ (`StandpointImplication.size`). Meanwhile, `proof-search.tex:333-342` counts distinct occurrences of connectives / boxes when bounding components and steps, and `proof-search.tex:365` states $|\mathrm{sufo}(\varphi)| = |\varphi|$. When a formula $\varphi$ reuses shared subformulae multiple times in its AST, `Formula.pcs` assigns active/inactive labels independently to *every* syntactic occurrence of the shared subformula. Thus a single proper coloring $\widetilde{\varphi} \in \mathrm{pcs}(\varphi)$ can generate exponentially many *distinct colored* $\Box_s$-subformulae relative to $|\mathrm{sufo}(\varphi)|$, forcing literal `coloredProofSearch` to spawn exponentially many nestings and take exponentially many recursive steps relative to $|\Phi| = |\mathcal{S}| + |\mathrm{sufo}(\varphi)|$.

### Compiling Counterexample (`Papers/arxiv_2205_02749/Errata.lean`)
Over `P = Bool` and the 1-standpoint alphabet `S = Unit` (`Fintype.card Unit = 1`), define `err2Formula d` (`err2TreeFormula d d`), consisting of a depth-`d` binary disjunction tree of identical copies of $\Box_{()} (\mathrm{err2Base}\ d)$, where `err2Base d` chains $d$ disjunctions sharing $\mathrm{err2Base}\ 0 = \mathrm{false} \land \mathrm{true}$. Then:
- `err2Formula_size_le` proves `(⟨∅, err2Formula d⟩ : StandpointImplication Bool Unit).size ≤ 2 * d + 5` (linear in `d`).
- `err2ColoredFormula_mem_pcs` constructs an explicit proper coloring `err2ColoredFormula d ∈ (err2Formula d).pcs` whose $2^d$ $\Box$-occurrences color the $d$ shared conjunctions according to the binary representations of $0, \dots, 2^d - 1$.
- `err2_saturated_nestings_ge` proves every saturated colored sequent reachable from `err2ColoredFormula d` under `ColoredProofStep` contains at least $2^d$ distinct nestings.
- `err2_coloredProofSearch_steps_ge` proves `coloredProofSearch` returns `false` after at least $2^d$ recursive calls.
- `err2_refutes_poly_bound` proves that for every `C k : ℕ`, there exist `d` and `φc ∈ (err2Formula d).pcs` with `(⟨∅, err2Formula d⟩).size ≤ 2 * d + 5` whose literal `coloredProofSearch` step count strictly exceeds `C * (size + 1) ^ k`.

### Formalization
Both perspectives on the bound are formalized and proved unconditionally under standard Lean axioms:
1. **Quadratic bound in `StandpointImplication.size` under uncolored `SearchSequent` / `proofSearch` (`ProofSearch.lean`)**: Because `SearchSequent` tracks uncolored subformulae in `φ.subformulas`, repeated occurrences collapse in `toFinset` and `ProofSearch` checks membership directly on uncolored `Formula P S`. Thus `proofSearch_steps_le_sufoCard` proves at most `φ.sufoCard * (1 + Fintype.card S + φ.sufoCard)` steps, `proofSearch_steps_le_size_quadratic` proves at most `I.size * (1 + 2 * I.size)` steps, `err2_repaired_quadratic_bound` confirms quadratic time on `err2Formula d`, `proofThread_totalFormulas_le_quartic` proves $O(|I|^4)$ total formula occurrences, and `standpointLogic_inCoNP` proves $\mathrm{SL}_{\mathcal{V}} \in \mathrm{coNP}$ under `encodeStandpointImplication S`.
2. **Quadratic bound in structural AST size under literal `coloredProofSearch` (`ColoredSearch.lean`)**: Measuring input complexity by structural AST size `Formula.astSize` / `StandpointImplication.astComplexity`, `coloredProofSearch_steps_le_astComplexity` proves the exact bound `φ.astSize * (1 + Fintype.card S + φ.astSize)` for every `φc ∈ φ.pcs`.

## Source & Attribution

- **Title**: *Automating Reasoning with Standpoint Logic via Nested Sequents*
- **Author(s)**: Tim S. Lyon, Lucía Gómez Álvarez
- **Copyright**: Copyright © 2022 Tim S. Lyon, Lucía Gómez Álvarez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02749 (`arXiv:2205.02749v1`); arXiv cs.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Compiled source scope**: Formalizes every compiled definition, running example, figure, algorithm, lemma, theorem, and corollary reached from `Main.tex` (`notation.tex`, `ThesisSymbols.tex`, `introduction.tex`, `ExampleFigure.tex`, `stpoint-logic.tex`, `calculus.tex`, `proofsystemFig.tex`, `proof-search.tex`, `alg1.tex`, `alg2.tex`, `alg3.tex`, and `conclusion.tex`; uncompiled files excluded from `Main.tex` are omitted).
- **Standard Lean axioms**: All declarations in `Papers.arxiv_2205_02749` use only the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).
- **Statement discrepancies and repairs (see [Formalization Notes](#formalization-notes))**: Two subtle discrepancies arise when Algorithms 1–3 (`alg1.tex`–`alg3.tex`) and Theorems 3–4 (`proof-search.tex`) are interpreted literally over input syntax-tree colorings `Formula.pcs` (`def:colored-formula`) and distinct-subformula cardinality `StandpointImplication.size` (`DEF:subformulas`). Both are verified by compiling counterexamples in `Errata.lean` (`err1Implication`, `err2Formula`) and cleanly repaired:
  1. **Component-indexed conjunctive choices (`ProofSearch.lean`, `SearchSequent.lean`)**: Indexing conjunctive branch choices by `(component, subformula)` (`ComponentColoring`) restores full soundness, completeness, and Lemma 2 thread-zipping proof reconstruction (`prove_true_derivable_and_valid`, `prove_eq_true_iff_valid`) while preserving exact quadratic $O(|I|^2)$ termination in distinct-subformula size (`proofSearch_steps_le_size_quadratic`) and $O(|I|^4)$ thread bit-size (`standpointLogic_inCoNP`).
  2. **AST complexity bound for literal coloring (`ColoredSearch.lean`)**: For the literal syntax-tree coloring execution `coloredProofSearch` over `Formula.pcs`, `coloredProofSearch_steps_le_astComplexity` restores a quadratic $O((|\mathcal{S}| + |\varphi|_{\mathrm{AST}})^2)$ bound in structural AST size `astSize` alongside counter-model soundness (`not_valid_of_coloredProofSearch_false`).

## Module Map

### Supporting `PaperLib` Module

- `PaperLib/Computability/Complexity/CoNP.lean` (`Computability`): paper-independent definitions `Computability.IsCoNPHard` and `Computability.IsCoNPComplete`, complement dualities (`isCoNPHard_iff_compl_isNPHard`, `isCoNPComplete_iff_compl_isNPComplete`), `isCoNPComplete_compl_threeSATLanguage`, Karp transfer theorems (`IsCoNPHard.of_compl_threeSAT_reducible`, `IsCoNPComplete.of_compl_threeSAT_reducible`, `IsCoNPComplete.of_manyOneReducible`), collapse characterizations (`IsCoNPComplete.inP_iff_eq`, `pEqNP_iff_inP_of_isCoNPComplete_bool`), and conditional `¬ PEqNP` consequences.

### Paper Modules (`Papers.arxiv_2205_02749`)

- `Papers/arxiv_2205_02749/Syntax.lean`: Sharpening statements `Sharpening`, NNF formulae `Formula`, standpoint implications `StandpointImplication`, derived connectives ($\neg, \to, \top, \bot, \mathcal{I}_s, \mathcal{D}_s$), subformula set `Formula.subformulas`, `Formula.sufoCard`, `Formula.astSize`, `StandpointImplication.size`, `StandpointImplication.astComplexity`, and the colour example `(F1)`–`(F5)`.
- `Papers/arxiv_2205_02749/Semantics.lean`: Standpoint models `StandpointModel`, satisfaction `Formula.Satisfies` and `Sharpening.Satisfies`, validity `ValidUniv` and `Valid`, `standpointLogic`, universe transport, WLOG antecedent simplifications and `StandpointImplication.normalizeStar`, and the 4-precisification colour model `colourFigureModel` + `colour_example_entailment`.
- `Papers/arxiv_2205_02749/Calculus.lean`: Labeled nestings `Nesting`, nested sequents `NestedSequent`, sharpening closure `SharpeningClosure` ($\preceq^*_\Gamma$), formula interpretation `formulaInterpretation`, the 8-rule calculus `NSDeriv` ($\mathsf{NS}(\mathcal{V})$), `example2Deriv`, `sharpeningClosure_implies_satisfies` (Lemma 1), `NSDeriv.soundUniv` (Theorem 1), and `NSDeriv.analytic`.
- `Papers/arxiv_2205_02749/Coloring.lean`: `Color`, `ColoredFormula`, `ColoredFormula.IsProperColoring`, `Formula.pcs`, `ColoredSequent`, saturation `ColoredSequent.IsSaturated`, finite counter-model extraction `ColoredSequent.counterModel`, and Example 4 (`example4_not_satisfies_counterModel`, `example4_not_valid`).
- `Papers/arxiv_2205_02749/ColoredSearch.lean`: Literal syntax-tree colored search relation `ColoredProofStep`, total execution `coloredProofSearch` and `coloredProve`, AST quadratic termination `coloredProofSearch_steps_le_astComplexity`, and counter-model soundness `not_valid_of_coloredProofSearch_false`.
- `Papers/arxiv_2205_02749/SearchSequent.lean`: Ordered-nesting `SearchSequent`, canonical preorder `Formula.subformulaList`, computable reachability `reachInGammaBool`, `SearchSequent.IsSaturated` / `counterModel`, `ComponentColoring`, `FiniteColoring`, deterministic selector `selectRawRule`, `nextSearchStep`, and `proofSearchAux`.
- `Papers/arxiv_2205_02749/ProofSearch.lean`: Component-indexed search `proofSearch`, `proofThread`, `prove`, Theorem 4 quadratic termination (`proofSearch_steps_le_sufoCard`, `proofSearch_steps_le_size_quadratic`) and $O(|I|^4)$ thread bounds (`proofThread_totalFormulas_le_quartic`), Lemma 2 thread-zipping proof reconstruction (`buildProof`, `derivable_of_proofSearch_all_true`), and Theorem 3 correctness (`prove_true_derivable_and_valid`, `prove_false_counterModel_and_not_valid`, `prove_eq_true_iff_valid`, `prove_normalizeStar_eq_true_iff_valid`).
- `Papers/arxiv_2205_02749/Completeness.lean`: General completeness without `[Finite S]` (`NestedSequent.complete`, `StandpointImplication.complete_normalizeStar`, Theorem 2), decidability instances (`proveNormalized`, `instDecidableStandpointImplicationValid`, `instDecidableMemStandpointLogic`, Corollary 1(1)), finite model property (`finite_model_property`, `finite_model_property_fintype`, Corollary 1(2)), and Example 3 (`ex3ZipDeriv`, `ex3_derivable`).
- `Papers/arxiv_2205_02749/Errata.lean`: Compiling counterexamples (`err1Implication`, `err2Formula`) and repair comparisons for the literal `pcs` / `sufoCard` discrepancies.
- `Papers/arxiv_2205_02749/Encoding.lean`: Prefix-free unary encoding `encodeStandpointImplication`, injectivity, polynomial-time Karp reduction `threeSATToStandpoint` from `threeSATLanguageᶜ` to `standpointLogic ℕ star`, `isCoNPHard_standpointLogic`, and separation witness `exists_mem_and_not_mem_standpointLogic`.
- `Papers/arxiv_2205_02749/SimTables.lean`: Precomputed polynomial-time AST, subtree-end, subformula-equality, and normalized reachability tables `simTables` and `firstLT`.
- `Papers/arxiv_2205_02749/SimMachine.lean`: Polynomial-time bit-string simulation step machine `simStepBits` and bounded verifier `proveVerifierBits` (`computableInPolyTime_proveVerifierBits`).
- `Papers/arxiv_2205_02749/SimRel.lean`: Bit-decoded component coloring `coloringOfBits` and simulation invariant `StateRel`.
- `Papers/arxiv_2205_02749/SimSpec.lean`: Lockstep simulation correctness `proveVerifierBits_eq_proofSearch`.
- `Papers/arxiv_2205_02749/Complexity.lean`: Verifier `proveVerifier`, $O(|I|^4)$ bit-state bounds `proofThread_bitSize_le_quartic`, Corollary 1(3) `standpointLogic_inCoNP`, Corollary 1(4) `isCoNPComplete_standpointLogic`, and collapse optimality theorems (`inP_standpointLogic_iff_eq`, `inP_standpointLogic_iff_p_eq_np`, `inNP_standpointLogic_iff_eq`).

## Source-to-Lean Correspondence

| Compiled TeX Item | Location | Lean 4 Declaration(s) |
|:--- |:--- |:--- |
| Running Example 1 (`F1`–`F5`), Fig. 1 | `introduction.tex:14-65`, `ExampleFigure.tex:1-99` | `ColourProp`, `ColourStandpoint`, `colourF1`–`colourF5`, `colourFigureModel`, `colourFigureModel_satisfies_spec`, `colourFigureModel_not_box_C_green`, `colour_example_entailment` |
| Def. 1 (`def:logical-languages`) | `stpoint-logic.tex:77-85` | `Sharpening`, `Formula`, `StandpointImplication` |
| WLOG `star`/cycle elimination | `stpoint-logic.tex:87` | `StandpointImplication.validUniv_iff_filter_rhs_ne_star`, `validUniv_iff_collapse_star_le`, `validUniv_iff_collapse_cycle`, `normalizeStar` |
| Def. 2 (`DEF:subformulas`) & `|Φ|` | `stpoint-logic.tex:100-113`, `proof-search.tex:318` | `Formula.IsSubformula`, `Formula.subformulas`, `Formula.sufoCard`, `Formula.astSize`, `StandpointImplication.size`, `StandpointImplication.astComplexity` |
| Def. 3 (`def:standpoint-models`) | `stpoint-logic.tex:117-119` | `StandpointModel`, `StandpointModel.nonempty_precisification` |
| Def. 4 (`def:semantic-clauses`) | `stpoint-logic.tex:121-154` | `Formula.Satisfies`, `Sharpening.Satisfies`, `StandpointImplication.ValidUniv`, `StandpointImplication.Valid`, `standpointLogic` |
| Nested sequents & labels | `calculus.tex:3-23` | `Nesting`, `NestedSequent`, `NestedSequent.IsFresh`, `NestedSequent.freshLabel` |
| Def. 5 (`def:ref-tra-sharpening-closure`) | `calculus.tex:25-30` | `SharpeningClosure`, `sharpeningClosure_iff_eq_star_or_reachInGamma` |
| Def. 6 (`def:formula-interpretation`) | `calculus.tex:40-45` | `Formula.disjMultiset`, `NestedSequent.formulaInterpretation`, `NestedSequent.ValidUniv`, `NestedSequent.Valid` |
| Calculus $\mathsf{NS}(\mathcal{V})$, Fig. 2 (`fig:calculus`) | `proofsystemFig.tex:1-70`, `calculus.tex:51-70` | `NSDeriv`, `NestedSequent.Derivable`, `NSDeriv.analytic` |
| Example 2 derivation | `calculus.tex:74-90` | `example2Implication`, `example2Sequent`, `example2Deriv`, `example2_validUniv` |
| Lemma 1 (`lem:sprel-implies-sharpening`) | `calculus.tex:96-98` | `sharpeningClosure_implies_satisfies` |
| Theorem 1 (`thm:soundness`) | `calculus.tex:109-111` | `NSDeriv.soundUniv`, `NSDeriv.sound`, `NestedSequent.Derivable.validUniv`, `NestedSequent.Derivable.valid` |
| Theorem 2 | `calculus.tex:142-144` | `NestedSequent.complete`, `NestedSequent.complete_of_ne_star`, `StandpointImplication.complete_normalizeStar`, `Implication.complete_normalizeStar` |
| Def. 7 (`def:colored-formula`) | `proof-search.tex:12-38` | `Color`, `ColoredFormula`, `ColoredFormula.IsProperColoring`, `Formula.pcs`, `ColoredSequent` (and `ComponentColoring` repair) |
| Def. 8 (`def:saturation-conditions`) | `proof-search.tex:43-56` | `ColoredSequent.IsSaturated`, `SearchSequent.IsSaturated` |
| Algs. 1–2 (`alg:Prove`, `alg:Proof-search`) | `alg1.tex:3-11`, `alg2.tex:3-41`, `alg3.tex:4-36` | `coloredProofSearch`, `coloredProve` (literal) and `proofSearch`, `prove`, `proveNormalized` (repaired) |
| Lemma 2 (`lem:build-proof`) | `proof-search.tex:67-71` | `buildProof`, `derivable_of_proofSearch_all_true` (formalization note counterexample `err1_coloredProve_eq_true`) |
| Example 3 & Fig. 3 (`fig:proof-construction-example`) | `proof-search.tex:130-230` | `ex3Formula`, `ex3Phi1`–`ex3Phi3`, `ex3ZipDeriv`, `ex3_derivable`, `ex3_prove_eq_true` |
| Theorem 3 (`thm:correctness`) | `proof-search.tex:233-241` | `prove_true_derivable_and_valid`, `prove_false_counterModel_and_not_valid`, `prove_eq_true_iff_valid`, `prove_normalizeStar_eq_true_iff_valid`, `not_valid_of_coloredProofSearch_false` |
| Example 4 counter-model | `proof-search.tex:285-315` | `example4Implication`, `example4SaturatedSequent`, `example4_not_satisfies_counterModel`, `example4_not_valid` |
| Theorem 4 (`thm:termination`) | `proof-search.tex:322-330` | `proofSearch_steps_le_sufoCard`, `proofSearch_steps_le_size_quadratic`, `coloredProofSearch_steps_le_astComplexity` (formalization note counterexample `err2_refutes_poly_bound`) |
| Corollary 1(1) Decidability | `proof-search.tex:356` | `proveNormalized_eq_true_iff_valid`, `instDecidableStandpointImplicationValid`, `instDecidableMemStandpointLogic` |
| Corollary 1(2) Finite Model Property | `proof-search.tex:357` | `finite_model_property`, `finite_model_property_card_bound`, `finite_model_property_fintype` |
| Corollary 1(3) $\mathrm{coNP}$-membership & optimality | `proof-search.tex:358,365-367` | `proveVerifier`, `computableInPolyTime_proveVerifier`, `proveVerifier_eq_proofSearch`, `proofThread_bitSize_le_quartic`, `standpointLogic_inCoNP`, `inP_standpointLogic_iff_eq`, `inP_standpointLogic_iff_p_eq_np`, `inNP_standpointLogic_iff_eq` |
| Corollary 1(4) $\mathrm{coNP}$-completeness | `proof-search.tex:359` | `isCoNPHard_standpointLogic`, `isCoNPComplete_standpointLogic` |
