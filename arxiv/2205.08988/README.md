# Formalization of Advanced VOs Semantics and VO Refinement (`arXiv:2205.08988`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalization of Advanced VOs semantics and VO Refinement*
- **Author(s)**: Sebastian Stock, Fabian Vu, David Geleßus, Atif Mashkoor, Michael Leuschel, Alexander Egyed
- **Copyright**: Copyright © 2022 Sebastian Stock, Fabian Vu, David Geleßus, Atif Mashkoor, Michael Leuschel, Alexander Egyed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08988 (`arXiv:2205.08988v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the Event-B refinement, non-linear refinement (alternate view abstraction
and instantiation refinement), validation obligation (VO) semantics, and railway interlocking
demonstration from Stock, Vu, Geleßus, Mashkoor, Leuschel, and Egyed (`arXiv:2205.08988`,
`main.tex`). All theorems are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Cslib.LTS`
(`Cslib.Foundations.Semantics.LTS.{Basic,Bisimulation,Execution,HasTau,Simulation,TraceEq}`) as
the underlying labeled transition system semantics.

## Module Structure

| Module | Source sections / listings | Main contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2205_08988.Refinement` | §§2–4 (`main.tex:82-428`) | `EventBMachine` on `Cslib.LTS`, `EventLabel` (`HasTau`), `EventBRefines` and weak-simulation equivalence, `AlternateViewAbstraction`, flattening soundness and conservative gluing bisimulation, shared-variable decomposition conflict vs. independent recomposition, instantiation chains and abstraction commutation, `ValidationObligation` (`⊆`, `⊂`, `=`), `traceReplayTask`, `stateProjectionTask`, and VO transfer theorems. |
| `Papers.arxiv_2205_08988.TrainContext` | §5.2 Listings 2–3 (`main.tex:578-636`) | Generic interlocking context `TrainCtx0` (`@axm1`–`@axm13`), acyclicity theorems from `@axm10`, concrete 14-block / 10-route instantiation `beebookCtx` (`train_ctx0_beebook`), bijectivity and route-reversal symmetry, and full classification of REQ2 non-conflicting route pairs (`(R1, R10)`, `(R2, R5)`). |
| `Papers.arxiv_2205_08988.TrainMachines` | §§5.1–5.2 Listing 1 (`main.tex:445-575`) | Interlocking machines `train0Machine`, `train1Machine`, and `train1BeebookMachine`, Event-B refinement `train1_refines_train0` (with `point_positionning` / `route_formation` as `skip` and `BACK_MOVE_1` / `BACK_MOVE_2` refining `BACK_MOVE`), and `train1_route_freeing_implies_formed`. |
| `Papers.arxiv_2205_08988.TrainTraces` | §§5.1–5.2 (`main.tex:472-515, 646-686`) | Constructive REQ1 trace refinement (`VO1 → VO1.1`) for any chain route (`train1_req1_vo11_and_vo1`, `vo1_beebook_R1`, `vo1_beebook_R8`) and REQ2 concurrent full-route occupancy/freeing (`VO2`: `train1_vo2_concurrent_nonConflicting`, `vo2_beebook_R2_R5`, `vo2_beebook_R1_R10`). |
| `Papers.arxiv_2205_08988.TrainAbstraction` | §5.3 Listings 4–7 (`main.tex:691-913`) | `train_routes_ctx` (`RoutesStatus`), `trainRoutesMachine`, gluing invariants `@glue1`–`@glue3` (`TrainRoutesGluing`), flattened machine `train1FlattenMachine`, bisimulation with `train_1`, alternate view abstraction theorems, REQ3/VO3 cyclic status theorem, exact VO3 → VO3.1 translation formula (`vo31StatusTranslation`) and transfer to `train_1` / `train_1_beebook` (`R8`), Listing 7 formalization-note witness, and joint non-vacuity. |

## Main Results

All declarations live in `namespace Papers.arxiv_2205_08988`:

- **Event-B Refinement & `Cslib.LTS` Weak Simulation (§§2–4)**:
  - `eventBRefines_iff_weak_simulation`: characterizes `EventBRefines` via `Cslib.LTS.IsSimulation` into `A.liftedLTS.saturate`.
  - `EventBRefines.refl`, `EventBRefines.trans`, `EventBRefines.project_mTr`, `EventBRefines.project_trace`: reflexivity, chain transitivity, and stuttering trace projection.
  - `alternateViewAbstraction_iff_refines`, `alternateViewAbstraction_of_flattened_refinement`, `conservative_gluing_bisimilar`, `conservative_gluing_traceEq`: soundness of alternate view abstraction via flattening and conservative functional gluing (`main.tex:327-349, 378, 878`).
  - `decomposition_shared_invariant_conflict`, `independent_decomposition_recomposes`: formalization of the `a ∈ [1, 5]` shared-variable conflict (`main.tex:248-253`) vs. independent-variable recomposition (`main.tex:252`).
  - `instantiation_refinement_chain`, `instantiation_preserves_abstraction`: instantiation of refinement chains (`main.tex:408-411`) and commutation with alternate view abstraction (`main.tex:389-393`).
  - `vo_subset_imp_satisfies`, `vo_ssubset_imp_satisfies`, `vo_equiv_of_eq`, `vo_trace_refinement_sound`, `vo_projection_transfer_of_abstraction`: VO inclusion/transformation and refinement/abstraction transfer (`main.tex:213-223, 376-380, 498-509, 878-905`).
- **Generic & Instantiated Interlocking Contexts (Listings 2–3)**:
  - `TrainCtx0.nxt_ne_self`, `TrainCtx0.nxt_acyclic`: consequences of `@axm10`.
  - `beebookCtx`, `beebook_isRoutePath`, `beebookCtx_bijective`, `beebook_reverse_symmetry`: verification of all 13 axioms of `train_ctx0` on `train_ctx0_beebook` (`main.tex:578-636`).
  - `beebook_nonConflicting_iff`, `beebook_nonConflicting_R1_R10`, `beebook_nonConflicting_R2_R5`: full classification of REQ2 non-conflicting pairs (`main.tex:651`).
- **Interlocking Refinement, VO1/VO1.1, and VO2 (Listing 1, §§5.1–5.2)**:
  - `train1_refines_train0`, `train1Beebook_refines_train0Beebook`: Event-B refinement with stuttering (`point_positionning`, `route_formation`) and event splitting (`BACK_MOVE_1`/`2`).
  - `train1_req1_vo11_and_vo1`, `vo1_beebook_R1`, `vo1_beebook_R8`: constructive REQ1 trace refinement (`main.tex:472-515`).
  - `train1_vo2_concurrent_nonConflicting`, `vo2_beebook_R2_R5`, `vo2_beebook_R1_R10`: concurrent full-route occupancy and freeing for REQ2 (`main.tex:646-686`).
- **Alternate View Abstraction `train_routes`, VO3, and VO3.1 (Listings 4–7, §5.3)**:
  - `trainRoutes_deterministic`, `trainRoutes_req3_step`, `trainRoutes_req3_cycle_of_mTr`, `trainRoutes_satisfies_vo3`: determinism and REQ3 cyclic route-status behavior on `train_routes`.
  - `trainRoutesGluing_iff_eq_gluedStatus`, `glue1_of_glue2_glue3`: uniqueness of the functional gluing invariant `@glue1`–`@glue3`.
  - `train1Flatten_bisimilar_train1`, `train1Flatten_traceEq_train1`, `train1Flatten_refines_trainRoutes`, `trainRoutes_abstracts_train1`, `trainRoutes_abstracts_train1_gluing`, `trainRoutes_abstracts_train1Beebook`: flattening bisimulation, refinement, and alternate view abstraction soundness.
  - `vo31StatusTranslation_eq_singleton`, `train1_vo31_req3_projection`, `train1Beebook_vo31_R8_projection`, `train1Beebook_R8_dotted_stuttering_witness`: exact correctness of the VO3 → VO3.1 translation formula (`main.tex:885, 899`) and transfer to `train_1` / `train_1_beebook` (`R8`).
  - `nonvacuity_complete_interlocking_system`: unconditional joint non-vacuity witness on the 14-block, 10-route Beebook model.

## Formalization Notes

1. **Omitted invariants and events in Listing 7 (`train_1_merged`, `main.tex:795-848`)**:
   Listing 7 (`arXiv:2205.08988`, `main.tex:795-848`) prints six concrete invariants
   (`@inv1.1`–`@inv2.2`) and three gluing invariants (`@glue1`–`@glue3`) while eliding the
   remaining invariants and train-movement events (`FRONT_MOVE_1/2`, `BACK_MOVE_1/2`,
   `point_positionning`) with `...` (`main.tex:805, 814, 843-847`). To discharge the
   guard-strengthening proof obligation of `route_freeing` (`r ∈ resrt \ ran(rsrtbl)` implying
   `rs(r) = formed`, i.e. `r ∈ frm`), the omitted unformed-route invariant
   `inv2_3 : rtbl ▷ (resrt \ frm) ⊆ rsrtbl` from Abrial's full `train_1` model is required.
   The theorem `Papers.arxiv_2205_08988.listing7_printed_invariants_insufficient_for_route_freeing`
   exhibits a concrete state on `beebookCtx` satisfying all six printed invariants and
   `@glue1`–`@glue3` in which `route_freeing` is enabled for `R1` while `rs(R1) = reserved ≠ formed`.
   In the full `Train1Inv`, `inv2_3` is proved inductive across all eight events and yields
   `train1_route_freeing_implies_formed` unconditionally.
2. **Minor notation clarifications in the compiled source**:
   - At `main.tex:554`, the prose mentions "14 blocks (`A` to `J`)", whereas Listing 3 (`@axm44`,
     `main.tex:610-613`) explicitly lists the 14 blocks `A` through `N`; the formalization follows
     Listing 3 (`BeebookBlock`).
   - At `main.tex:838`, `@grd2` of `route_formation` prints
     `rsrtbl~[{r}] \ranres nxt(r) = rsrtbl~[{r}] \domres TRK`; since `rsrtbl~[{r}]` is a set of
     blocks acting on the left of `nxt(r)`, the formalization uses the domain-restricted guard
     `∀ b, s.rsrtbl b = some r → s.trk b = ctx.nxt r b` (`rsrtbl~[{r}] ◁ nxt(r) = rsrtbl~[{r}] ◁ TRK`).
   - At `main.tex:885, 899`, the first two set-difference clauses in the VO3.1 translation display
     omit `\setminus` (`\ `), while the third uses `\setminus`; all three are formalized as set
     difference in `vo31StatusTranslation`.
