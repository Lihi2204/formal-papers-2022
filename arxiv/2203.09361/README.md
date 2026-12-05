# Expressivity of Planning with Horn Description Logic Ontologies (Lean 4 Formalization)

This directory contains a complete Lean 4 formalization of all definitions, theorems, and corollaries from Borgwardt et al., *"Expressivity of Planning with Horn Description Logic Ontologies (Technical Report)"* (`arXiv:2203.09361`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Expressivity of Planning with Horn Description Logic Ontologies (Technical Report)*
- **Author(s)**: Stefan Borgwardt, Jörg Hoffmann, Alisa Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz
- **Copyright**: Copyright © 2022 Stefan Borgwardt, Jörg Hoffmann, Alisa Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09361 (`arXiv:2203.09361`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Statement Map (1:1 Parity with Source Preprint)

All declarations live in `namespace Papers.arxiv_2203_09361` and are exported by `Papers/arxiv_2203_09361.lean`.

| Paper Item (`arXiv:2203.09361`) | Lean Declaration(s) | Module | Summary |
| :--- | :--- | :--- | :--- |
| **Definition 1** (`preliminaries.tex:110`, `def:datalog-rewriting`) | `DatalogNegRewriting` | `Preliminaries.lean` | Stratified Datalog¬-rewriting of a TBox and UCQ with target predicate preserving answers over all finite states |
| **Definition 2** (`preliminaries.tex:151`) | `PDDLDomain`, `PDDLTask`, `PDDLTask.IsPlan`, `PDDLTask.HasPlan` | `Planning.lean` | PDDL domain descriptions and tasks with stratified derived predicates and closed-world semantics |
| **Definition 3** (`preliminaries.tex:219`) | `EKABDomain`, `EKABTask`, `EKABTask.IsPlan`, `EKABTask.HasPlan` | `Planning.lean` | Explicit-input action and knowledge bases (eKABs) with ECQ conditions and open-world consistency checks |
| **Definition 4** (`preliminaries.tex:303`, `def:poly-rewr`) | `CompilationScheme`, `CompilationScheme.IsPolynomial`, `CompilationScheme.IsExponential`, `CompilationScheme.PreservesPlanSizePoly`, `CompilationScheme.PreservesPlanSizeLinear`, `CompilationScheme.PreservesPlanSizeExact` | `Planning.lean` | Compilation schemes `(f_δ, f_o, f_i, f_g)` from eKABs to PDDL with polynomial-time `f_i, f_g`, size bounds, and plan-size preservation |
| **Definition 5** (`generic-compilation.tex:36`, `def:compilation`) | `DomainRewriting`, `RewritingFamily`, `compileDomain`, `DomainRewriting.allConsts`, `compileInit`, `compileGoal` | `GenericCompilationDef.lean` | Generic compilation of Datalog¬-rewritable eKAB domains into PDDL with derived predicates, predicate copies, and `S`/`Orig` domain guards |
| **Theorem 1** (`generic-compilation.tex:63`, `thm:generic-compilation`) | `genericCompilationScheme`, `genericCompilation_preservesPlanSizeExact` | `GenericCompilation.lean` | Definition 5 yields a valid `CompilationScheme` preserving plan size exactly (`|π'| = |π| + 1`) |
| **Theorem 2** (`polynomial-compilation.tex:29`, `thm:polynomial-compilation`) | `hornALCHOIQ_ucq_poly_datalogNeg_rewritable`, `hornALCHOIQ_ekab_domainRewriting` | `HornALCHOIQRewriting.lean` | Polynomial-size stratified Datalog¬-rewriting (`≤ 5000 · S^7`) for UCQs over normal-form Horn-$\mathcal{ALCHOIQ}$ TBoxes (and induced polynomial eKAB compilation) |
| **Theorem 3** (`no-compilation.tex:14`, `thm:poly-step-pddl-exptime`) | `polyStepPDDL_exptime_complete`, `oneStepPDDL_exptime_complete` | `PDDLComplexity.lean` | `ExpTime`-completeness of polynomial-step (and 1-step) PDDL planning with derived predicates (`PolyTimeComplete @EXP encPDDLTask`) |
| **Theorem 4** (`no-compilation.tex:24`, `thm:one-step-horn-sroiq-twoexptime`) | `oneStepHornSROIQ_twoExpTime_complete` (`oneStepHornSROIQ_mem_TwoEXP`, `oneStepHornSROIQ_hard_TwoEXP`) | `HornSROIQ.lean` (`HornSROIQUpper.lean`, `HornSROIQHard.lean`) | `2ExpTime`-completeness of 1-step Horn-$\mathcal{SROIQ}$ eKAB planning (`PolyTimeComplete @TwoEXP encEKABTask`) |
| **Theorem 5** (`no-compilation.tex:44`, `thm:horn-sroiq-no-polynomial-compilation`) | `hornSROIQ_no_poly_compilation` | `HornSROIQHard.lean` | No polynomial compilation scheme from Horn-$\mathcal{SROIQ}$ eKABs to PDDL preserving plan size polynomially (proved unconditionally) |
| **Corollary 1** (`no-compilation.tex:73`) | `hornSROIQ_iq_no_poly_datalogNeg_rewriting` | `HornSROIQCor.lean` | No polynomial-size stratified Datalog¬-rewritings for unary instance queries (IQs) over Horn-$\mathcal{SROIQ}$ TBoxes (proved unconditionally) |
| **Theorem 6** (`no-compilation.tex:82`, `thm:sh-alci-no-polynomial-compilation`) | `sh_alci_no_poly_compilation` (`sh_no_poly_compilation`, `alci_no_poly_compilation`) | `SHAndALCI.lean` (`SH.lean`, `ALCI.lean`) | No polynomial compilation scheme from $\mathcal{SH}$ or $\mathcal{ALCI}$ eKABs to PDDL preserving plan size polynomially (proved unconditionally) |

## Architecture & Upstream Dependencies

The formalization builds directly on Mathlib and the `Cslib` / `CslibFrontier` multi-tape Turing machine and complexity library:

- **Upstream `Cslib` / `CslibFrontier` carriers and theorems**: `Turing.MultiTapeTM`, `Turing.MultiTapeNTM`, `Turing.MultiTapeTM.Universal`, `Cslib.Complexity.EXP`, `Cslib.Complexity.DTIME`, `Cslib.Complexity.ASPACE`, `Cslib.Complexity.PolyTimeComplete`, `Cslib.Complexity.PolyTimeHard`, `Cslib.Complexity.ComputableInPolyTime`, `Cslib.Complexity.TwoEXP` (defined via `DTIME`), Chandra–Kozen–Stockmeyer alternation simulations (`Alternation.DeterministicTime`, `Alternation.TimeInSpace`), and `EXP` padding lemmas (`EXP.Padding`).
- **Core Logic & Planning (`Preliminaries.lean`, `Planning.lean`)**: First-order formulas, CQs, UCQs, ECQs, stratified Datalog¬ programs and their least Herbrand models, PDDL and eKAB transition semantics, and explicit binary encodings (`encPDDLTask`, `encEKABTask`, `encDatalogProgram`).
- **Generic Compilation (`GenericCompilationDef.lean`, `GenericCompilationSim.lean`, `GenericCompilation.lean`)**: Predicate-renaming copy rules, `S`/`Orig` domain-guarding action, exact plan-size simulation, and Theorem 1.
- **Horn-$\mathcal{ALCHOIQ}$ Polynomial Rewriting (`HornALCHOIQ*.lean`, 12 modules)**: Canonical-model soundness and completeness, filtration graph construction, 5-stratum Datalog¬ translation (`S0`–`S2` and filtration/answer strata), polynomial size bound, and Theorem 2.
- **Complexity Classes & PDDL `ExpTime`-Completeness (`ComplexityClasses.lean`, `PDDL*.lean`, 7 modules)**: `TwoEXP = AEXPSPACE`, unconditional separation `TwoEXP_not_subset_EXPPoly`, uniform non-compilability transfer lemma, PDDL Datalog evaluation in `EXP`, generic multi-tape TM encoding in PDDL, and Theorem 3.
- **Horn-$\mathcal{SROIQ}$ Complexity & Non-Compilability (`HornSROIQ*.lean`, 40 modules)**: Alternating exponential-space TM encoding in Horn-$\mathcal{SROIQ}$ (Theorem 4 hardness and Theorem 5), stratification compression and Corollary 1, regular role NFA construction, TBox unfolding into Horn-$\mathcal{ALCHOIQ}$, forest canonical model and Markov-state automaton CQ evaluation, stack ECQ evaluation, and polynomial-time decider on double-exponentially padded inputs (Theorem 4 upper bound).
- **Non-Horn DLs $\mathcal{SH}$ and $\mathcal{ALCI}$ (`DL*.lean`, `SH*.lean`, `ALCI*.lean`, `SHAndALCI.lean`, 12 modules)**: Shared ATM exponential-tree-counter framework, concrete $\mathcal{SH}$ and $\mathcal{ALCI}$ TBox constructions with semantic model soundness/completeness, and Theorem 6.

## Formalization Notes

1. **Guarding Effect Variables and ECQ Quantifiers in Definition 5 (`generic-compilation.tex:36–57`)**:
   In the source statement of Definition 5, the action preconditions are guarded against auxiliary constants `f_o(Δ) \ O` via `S ∧ ¬N(x̄)` on action parameters `x̄`, whereas effect conditions `cond` are translated to `cond'_{T'}` without explicitly adding `¬N(ȳ)` on effect variables `ȳ` (or guarding existential quantifiers inside ECQs). When `f_o(Δ)` introduces a fresh auxiliary constant outside `O`, an unguarded universally quantified effect variable `y` (or an unguarded existential ECQ quantifier) can instantiate over that auxiliary constant and fire an effect that cannot fire in the original eKAB. The formalization adds the `Orig` guard to action parameters, effect variables, and ECQ quantifiers in `compileDomain` (`GenericCompilationDef.lean`), establishing Theorem 1 cleanly while also shipping the compiling witness `Papers.arxiv_2203_09361.genericCompilation_unguarded_counterexample` (`GenericCompilation.lean`) demonstrating that an unguarded effect can indeed create a spurious PDDL plan on a well-formed eKAB task that has no plan.

2. **Unconditional Proof of Theorems 5, 6, and Corollary 1 (`no-compilation.tex:44–85`)**:
   In the source preprint, Theorems 5, 6, and Corollary 1 are stated under the complexity-theoretic assumption $\mathsf{ExpTime}^{\mathsf{NP}} \neq \mathsf{ExpTime}$, deduced from $\mathsf{2ExpTime} \subseteq \mathsf{ExpTime}/\mathsf{poly}$ via Buhrman–Homer (1992). In Lean, we directly establish the unconditional separation `TwoEXP ⊈ EXP/poly` (`TwoEXP_not_subset_EXPPoly` in `ComplexityClasses.lean`) by diagonalizing in `TwoEXP` over all `EXP` machines and polynomial-length advice strings. Consequently, `hornSROIQ_no_poly_compilation`, `hornSROIQ_iq_no_poly_datalogNeg_rewriting`, and `sh_alci_no_poly_compilation` hold unconditionally (strictly strengthening the conditional statements in the preprint).

3. **Standing Assumptions and Normal Forms**:
   Following `preliminaries.tex` ("Additional Assumptions", lines 263–296), eKAB and PDDL tasks are formalized with finite object domains `O = O_0` and single-atom closed-world goals `g(c̄)`. Description logic TBoxes for Horn-$\mathcal{ALCHOIQ}$, Horn-$\mathcal{SROIQ}$, $\mathcal{SH}$, and $\mathcal{ALCI}$ are represented via standard normal-form structured TBox types with explicit translation `toTBox : _ → TBox` into first-order sentences (`FOFormula`), so that every DL domain class is literally a subset of `EKABDomain`.
