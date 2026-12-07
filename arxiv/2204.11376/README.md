# Model Repair via Symmetry (`arXiv:2204.11376`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Model Repair via Symmetry*
- **Author(s)**: Paul Attie, William Cocke
- **Copyright**: Copyright © 2022 Paul Attie, William Cocke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11376 (`arXiv:2204.11376v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Paul Attie and William Cocke, *Model Repair via Symmetry* (`arXiv:2204.11376`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Every definition, lemma, theorem, and concrete running example from the compiled paper (`main.tex`, Sections 3–7 and Appendix A) is formalized in Lean 4 inside `namespace Papers.arxiv_2204_11376`, reusing `Mathlib` order/lattice/group-action libraries (`CompleteLattice`, `Sublattice`, `CompleteSublattice`, `GaloisConnection`, `GaloisInsertion`, `OrderIso`, `Subgroup`, `Equiv.Perm`, `MulAction`) and `Cslib` transition-system foundations (`Cslib.LTS`, `Cslib.ωSequence`, `Cslib.LTS.OmegaExecution`, `Cslib.LTS.IsBisimulation`).

## Module Structure

- `Papers/arxiv_2204_11376/Defs.lean`: CTL syntax (`CTLFormula`), derived operators (`AU`, `EU`, `AF`, `EF`, `AG`, `EG`), maximal propositional subformulae (`maxPropSubformulae`), finite total Kripke structures (`KripkeStructure`, bridged to `Cslib.LTS` and `Cslib.LTS.OmegaExecution`), paths, reachability, and CTL semantics (`Satisfies`, `Models`).
- `Papers/arxiv_2204_11376/Substructure.lean`: Substructure relation (`IsSubstructure`), substructure lattice `Λ_M` (`Substructure`, `CompleteLattice`), explicit union join (`isLeast_sup`), meet existence (`exists_largest_common_substructure`), and generated substructures (`generatedBy`).
- `Papers/arxiv_2204_11376/Symmetry.lean`: State-mappings (`StateMapping`), `G`-closed substructures (`IsGClosed`, `gClosedCompleteSublattice`, `GClosedSubstructure`), representative maps (`RepMap`, `exists_repMap`), quotient structures (`KripkeStructure.quotient`), and the Path Correspondence Theorem (`path_correspondence_forward`, `path_correspondence_backward`, and finite-path counterparts).
- `Papers/arxiv_2204_11376/Correspondence.lean`: Quotient/lifting Galois insertion (`quotientMap`, `liftSubstructure`, `quotientMapLiftGaloisInsertion`), surjectivity (`quotientMap_surjective`), join preservation (`quotientMap_sup`), `G`-maximal substructures (`IsGMaximal`, `gMaximalCompleteSublattice`, `GMaximalSubstructure`), and the `G`-Maximal Lattice Correspondence Theorem (`gMaximalOrderIso`).
- `Papers/arxiv_2204_11376/Bisimulation.lean`: `G`-invariant CTL formulae (`IsGInvariant`), `G`-bisimulation (`IsGBisimulationBetween`, `IsGBisimulation`, bridged to `Cslib.LTS.IsBisimulation`), canonical quotient bisimulation (`canonicalRel_isGBisimulation`), CTL transfer (`qbisim_ctl_iff`, `quotient_satisfies_iff`, `quotient_models_iff`), representative-map independence (`quotient_satisfies_repMap_indep`, `quotient_models_repMap_indep`), repairs (`IsRepair`), and the Repair Correspondence Theorem (`repair_correspondence_satisfies`, `repair_correspondence_models`, `isRepair_quotient_iff`, `isRepair_lift_iff`).
- `Papers/arxiv_2204_11376/ConcurrentProgram.lean`: Concurrent programs (`GlobalState`, `Guard`, `Assignment`, `ProcessAction`, `ConcurrentProgram`), process-permutation symmetries (`IsPermSymmetry`, `permSubgroup`), guard/assignment/action extraction (`extractedGuard`, `extractedAssign`, `extractedAction`, `extractProgram`), global state transition diagram (`extractedKripke`), `correctRepair_bisimulation`, `correctRepair_models`, and reachability preservation (`extractedKripke_allReachable`).
- `Papers/arxiv_2204_11376/ExtractionCounterexamples.lean`: Counterexamples showing necessity of injective per-process local labeling (`noninjective_locLabel_counterexample`) and full `G`-closure (`partialClosure_counterexample`) in Section 6.2.
- `Papers/arxiv_2204_11376/Examples.lean`: Example Box (`box_gClosed_card`, `box_quotient_states_ncard`, `box_quotientMap_not_inf_hom`) and the Section 5.3 asymmetric-repair witness (`exists_repair_without_gClosed_repair`).
- `Papers/arxiv_2204_11376/MutexExamples.lean`: Two-process mutual exclusion (`mutex2_not_models_spec`, `mutex2_end_to_end_repair`) and `N`-process mutual exclusion (`mutexN_states_ncard`, `mutexN_quotient_states_ncard`, `mutexN_not_models_spec`, `mutexN_end_to_end_repair`, and literal-specification counterparts `mutexNSpecLiteral`, `not_isGInvariant_mutexNSpecLiteral`, `mutexN_not_models_specLiteral`, `mutexN_end_to_end_repair_literal`).

## Main Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition `defn:structure` (L478), Appendix A `def:kripke_semantics` (L1395) | `KripkeStructure`, `CTLFormula`, `KripkeStructure.Satisfies`, `KripkeStructure.Models` |
| Definition `defn:substructure` (L571) | `KripkeStructure.IsSubstructure`, `Substructure` |
| Lemma `lem:str_union` (L619) | `Substructure.isLeast_sup`, `Substructure.sup_states`, `Substructure.sup_init`, `Substructure.sup_rel_iff` |
| Lemma (Meet existence, L634) | `Substructure.exists_largest_common_substructure`, `Substructure.isGreatest_inf` |
| Definition `defn:lattice_substructures` (L651) | `Substructure.instCompleteLattice`, `Substructure.SubstructureLattice` |
| Definition (State-mapping, L703) | `StateMapping`, `StateMapping.instGroup` |
| Definition (`G`-closed, L714) | `IsGClosed`, `isGClosed_iff_stateMapping` |
| Lemma `lem:g-closedlattice` (L718), Definition `Λ_{M,G}` (L739) | `IsGClosed.sup`, `IsGClosed.inf`, `gClosedSublattice`, `gClosedCompleteSublattice`, `GClosedSubstructure` |
| Definition (Representative map, L806) | `RepMap`, `RepMap.exists_repMap` |
| Definition (Quotient structure, L818) | `KripkeStructure.quotient` |
| Theorem `thm:path-correspondence` (L844) | `KripkeStructure.path_correspondence_forward`, `KripkeStructure.path_correspondence_backward`, `KripkeStructure.finite_path_correspondence_forward`, `KripkeStructure.finite_path_correspondence_backward` |
| Lemma `lem:closed_are_surjective` (L865) | `quotientMap_surjective`, `quotientMapLiftGaloisInsertion` |
| Lemma (Quotient map respects join, L877) | `quotientMap_sup`, `quotientMapSupHom` |
| Definition (`G`-maximal, L905) | `IsGMaximal`, `isGMaximal_iff_eq_lift` |
| Lemmas `lem:G-maximal_join` (L913) & `lem:G-maximal_meet` (L921) | `IsGMaximal.sup`, `IsGMaximal.inf`, `gMaximalSublattice`, `gMaximalCompleteSublattice` |
| Theorem `thm:correspondence` (L937) | `gMaximalOrderIso`, `gMaximalOrderIso_map_sup`, `gMaximalOrderIso_map_inf`, `gMaximalOrderIso_galoisConnection` |
| Definition (`G`-invariant, L959) | `IsGInvariant` |
| Lemma `lem:eval_pre` (L963) | `quotient_satisfies_repMap_indep`, `quotient_models_repMap_indep` |
| Definition `def:qbisim` (L984) | `IsGBisimulationBetween`, `IsGBisimulation`, `IsGBisimulationBetween.iff_cslib` |
| Lemma `lem:qbisim` (L1010) | `canonicalRel_isGBisimulation` |
| Lemma `lem:qbisimCTL` (L1046) | `qbisim_ctl_iff`, `IsGBisimulationBetween.satisfies_iff` |
| Lemma `lem:qequivCTL` (L1083) | `quotient_satisfies_iff`, `quotient_models_iff` |
| Definition (Repair, L1100), Theorem `thm:repair` (L1107) | `IsRepair`, `repair_correspondence_satisfies`, `repair_correspondence_models`, `isRepair_quotient_iff`, `isRepair_lift_iff` |
| Theorem `thm:correctRepair` (L1243) | `correctRepair_bisimulation`, `extractedKripke_allReachable`, `noninjective_locLabel_counterexample`, `partialClosure_counterexample` |
| Lemma `lem:correctRepair` (L1264) | `correctRepair_models` |
| Examples (`exbox`, `ex:box_gclosed`, `ex:box_quo`, L875, L1131, `sec:mutex2`, `sec:mutex3`) | `BoxExample.box_gClosed_card`, `BoxExample.box_quotient_states_ncard`, `BoxExample.box_quotientMap_not_inf_hom`, `AsymExample.exists_repair_without_gClosed_repair`, `Mutex2Example.mutex2_end_to_end_repair`, `MutexNExample.mutexN_states_ncard`, `MutexNExample.mutexN_quotient_states_ncard`, `MutexNExample.mutexN_end_to_end_repair`, `MutexNExample.mutexN_end_to_end_repair_literal` |

## Formalization Notes

- **Definition of `G`-closed substructures (Section 5.1, `main.tex:715`)**: The formal definition follows the primary clause stating that `G` is a group of state-mappings of the substructure `N`, i.e., every `g ∈ G` preserves both `N.states` and `N.rel` (proved equivalent to restricting every `g ∈ G` to a `StateMapping` of `N` in `isGClosed_iff_stateMapping`). The trailing gloss "i.e., for every `g ∈ G` and `s ∈ N_S` we have `g(s) ∈ N_S`" omits transition preservation, which is used throughout the proof of Lemma `lem:g-closedlattice` (`main.tex:729,733`) and yields the exact count of `10` `G`-closed substructures in Example `ex:box_gclosed` (`BoxExample.box_gClosed_card`).
- **Initial states of nonempty substructures (Section 4, `main.tex:571–590`)**: Because Definition `defn:substructure` defines substructures between Kripke structures (which have nonempty initial state sets by Definition `defn:structure`) and Section 4 then adjoins the empty substructure for lattice completeness, `Substructure M` requires `states.Nonempty → (M.init ∩ states).Nonempty`. This prevents nonempty substructures with no initial states from vacuously satisfying arbitrary CTL formulae in `IsRepair` while preserving all lattice, Galois-connection, and correspondence theorems.
- **Concurrent program extraction (Section 6.2, `main.tex:1198–1268`)**:
  1. For a quotient transition `(q₁, q₂)` in `N'`, the corresponding concrete step in `M` is a single-process transition `s →ᵢ t` projecting to `(q₁, q₂)` under `ϑ_G` (as noted in Section 7.1, `main.tex:1294–1295`, where the quotient transition `(S6, S1)` represents the concrete transition `(S6, S2)`). `ValidLiftSelection` captures any valid choice of single-process concrete lifts, with `allLifts` collecting all of them.
  2. The claim at `main.tex:1214` ("When `Pᵢ` is in local state `sᵢ`, the guard `B` checks that the current global state is actually `s`") implicitly requires that per-process local atomic-proposition labels distinguish distinct local states (`hInj : Function.Injective locLabel`). `noninjective_locLabel_counterexample` constructs a 2-process witness where `locLabel` is non-injective and `extractedGuard_unique_state`, `G`-bisimulation, and `M' ⊨ f` all fail.
  3. Taking the full `G`-closure of extracted actions (`main.tex:1231`, formalized in `extractProgram`) yields a `G`-closed concurrent program whose global state transition diagram `M'` is `G`-bisimilar to `N'` and satisfies `M' ⊨ f` (`correctRepair_bisimulation`, `correctRepair_models`). By contrast, `partialClosure_counterexample` constructs a 2-process, 2-local-state witness under whole-set `G`-application `P_part = ⋃_{π ∈ S} π(AC)` (`1 ∈ S ⊆ H`, with `S = {1}` on a valid lift selection `L`) where `M`, `N'`, and `M_part` are all total and `AllReachable`, and every local state of every process acquires a reachable outgoing action in `P_part`, yet `G`-bisimulation (`thm:correctRepair`) and `M_part ⊨ f` (`lem:correctRepair`) both fail.
- **`N`-process mutual exclusion specification (Section 7.2, `main.tex:1332`)**: The paper writes `⋀_{i ≠ j} AG ¬(Cᵢ ∧ Cⱼ)` (`MutexNExample.mutexNSpecLiteral`), whose individual maximal propositional subformulae `¬(Cᵢ ∧ Cⱼ)` are not individually invariant under `S_N` for `N ≥ 3` under Definition 5.17 (`IsGInvariant`, proved formally in `MutexNExample.not_isGInvariant_mutexNSpecLiteral`). The CTL-equivalent reformulation `AG (⋀_{i ≠ j} ¬(Cᵢ ∧ Cⱼ))` (`MutexNExample.mutexNSpec`) is `S_N`-invariant (`MutexNExample.mutexNSpec_isGInvariant`), allowing `isRepair_lift_iff` and `correctRepair_models` to apply directly and transfer via `satisfies_mutexNSpecLiteral_iff_mutexNSpec` and `models_mutexNSpecLiteral_iff_mutexNSpec` to `mutexNSpecLiteral` (`mutexN_not_models_specLiteral`, `mutexN_end_to_end_repair_literal`).
