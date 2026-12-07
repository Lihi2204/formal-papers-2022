# Trace Refinement in B and Event-B (`arXiv:2207.14043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Trace Refinement in B and Event-B* by Sebastian Stock, Atif Mashkoor, Michael Leuschel, and Alexander Egyed (`arXiv:2207.14043`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.*`).

## Source & Attribution

- **Title**: *Trace Refinement in B and Event-B*
- **Author(s)**: Sebastian Stock, Atif Mashkoor, Michael Leuschel, Alexander Egyed
- **Copyright**: Copyright © 2022 Sebastian Stock, Atif Mashkoor, Michael Leuschel, Alexander Egyed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14043 (`arXiv:2207.14043v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algorithms, semantic properties, and the running Traffic Light refinement model of `arXiv:2207.14043` (`main.tex`), proved under standard Lean axioms:

- **Section 2.1 & 3.2 (Traffic Light refinement model, `main.tex:114–120, 172`)**: Formalization of the abstract Boolean traffic light machine (`@inv3`), the concrete four-phase German color machine (`@inv7`, `@inv8`, `activateSystem` refining `skip`, and `setCarsColors` stuttering), safety invariant preservation, validity of the abstract trace `INITIALISATION → set_cars(TRUE) → set_cars(FALSE)`, and minimum-length Event-B trace refinement of length 5.
- **Section 3 (Trace refinement concept & simulation asymmetry, `main.tex:158–178`)**: Valid traces via `Cslib.LTS.Execution`, concrete-to-abstract trace lifting under Back–Wright simulation (`Cslib.LTS.IsSimulation`), both non-implications between simulation and trace refinability, classical 1:1 B trace refinement (properties 1–3), Event-B trace refinement with operation renaming/`1:n` alternatives (`alt`), `skip` events, and stuttering, CSP-style transition hiding via `hideEventBLTS` and `Cslib.LTS.SMTr` (Section 7, `main.tex:427`), and transitivity along refinement chains (Section 5, `main.tex:313, 356`).
- **Section 4.1 (Simplified B machines, interleaving `M_A ∥ M_C`, and Algorithm 1 `alg:algB`, `main.tex:184–239`)**: Machine tuple `M(R, V, I, Op)`, operations `op(N, In, Ou, B)`, parallel substitution `B₁ ∥ B₂`, interleaved machine `M_I = M_A ∥ M_C`, projection simulation (`Cslib.LTS.IsSimulationMap`), coupled invariant preservation (`Cslib.LTS.MTrInv`), and exact soundness and completeness of BERT Algorithm 1 (`mem_bertB_iff`).
- **Section 4.2 (Algorithm 2 `alg:algEB` for Event-B, `main.tex:242–297`)**: Breadth-first trace refinement with cycle/livelock pruning (`t \ entry(2)`), exact BFS frontier invariant (`mem_bertEBIter_iff`), soundness (`bertEBResultAt_sound`), cycle-free shortest-path completeness (`shortest_eventBRefinesFrom_implies_partialEventBRefines`), exact minimum-length optimality and zero-added-behavior guarantee (`bertEB_halts_and_minimal_at`, `bertEB_complete_and_minimal`, `bertEB_zero_added_behavior_of_direct`), and guaranteed termination on finite transition spaces (`bertEB_halts_of_finite`, `mem_bertEBFinite_iff`).
- **Section 3.2 & 4.3 (Convergence, divergence, and practical optimizations, `main.tex:176–178, 299–304`)**: Event-B convergent `ℕ`-variants imply `Cslib.LTS.Terminating` on the hidden-step LTS and guarantee termination of Algorithm 2 even on infinite state spaces (`bertEB_halts_of_convergent_variant`); without convergence, an infinite-state machine with a `Cslib.LTS.OmegaExecution` causes Algorithm 2 to diverge (`bertEB_diverges_without_convergence`); per-step candidate deduplication preserves the exact search frontier (`mem_bertEBDedupIter_iff`, `mem_bertBDedup_iff`); and depth-bounded mixed breadth/depth-first search with backtracking (`directFirstSearch`) is sound (`directFirst_sound`), complete up to the depth bound (`directFirst_complete_of_le`, `directFirst_complete_of_finite`), backtracks out of dead-end direct branches (`directFirst_backtracks_on_dead_end`), and is not always minimal (`directFirst_not_minimal`).

The empirical ProB runtime benchmarks on external automotive specifications (Section 5, Tables 1–2, `main.tex:305–408`) are experimental tool evaluations rather than mathematical theorems and are outside the formal proof scope; the abstract/concrete refinement-chain structure of Section 5 is captured by `IsBTraceRefinement.trans` and `EventBRefinesFrom.trans`.

## Formalized Results

| Source section / item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2207_14043.*`) | Summary |
| :--- | :--- | :--- |
| §3 (`main.tex:160–161`) | `concreteTrace_to_abstractTrace_of_simulation` | Back–Wright `Cslib.LTS.IsSimulation` lifts every concrete trace to an abstract trace. |
| §3 (`main.tex:161`) | `simulation_not_implies_abstractTrace_refinable`, `traceRefinable_not_implies_simulation` | Both non-implications between machine simulation and abstract trace refinability. |
| §3.1 (`main.tex:165`) | `IsBTraceRefinement`, `isBTraceRefinement_iff_index`, `IsBTraceRefinement.trans` | 1:1 distinguishable, order- and length-preserving B trace refinement and transitivity. |
| §3.2 (`main.tex:174–178`), §7 (`main.tex:427`) | `EventBRefinesFrom`, `EventBRefinesFrom.exists_strictMono_embedding`, `hideEventBLTS`, `EventBRefinesFrom.to_sMTr`, `EventBRefinesFrom.trans` | Event-B trace refinement with `alt`/`skip`/stuttering, CSP-style `Cslib.LTS.SMTr` hiding, and chain transitivity. |
| §4.1 (`main.tex:188–203`) | `Machine`, `Machine.toLTS`, `Machine.interleave`, `Machine.interleave_isSimulationMap_left`, `Machine.interleave_preserves_invariants`, `Machine.interleave_trace_refines_projection` | Simplified B machine `M(R, V, I, Op)`, interleaved `M_A ∥ M_C`, and projection semantics. |
| §4.1 Alg. 1 (`alg:algB`, `main.tex:205–239`) | `bertB`, `mem_bertB_iff`, `bertB_eq_nil_iff`, `bertB_interleave_projects_to_abstract` | Exact soundness and completeness of BERT Algorithm 1 for B and interleaved machines. |
| §4.2 Alg. 2 (`alg:algEB`, `main.tex:246–297`) | `bertEBIter`, `bertEBFinite`, `mem_bertEBIter_iff`, `bertEBResultAt_sound`, `bertEB_halts_and_minimal_at`, `bertEB_complete_and_minimal`, `bertEB_zero_added_behavior_of_direct`, `mem_bertEBFinite_iff` | Exact BFS frontier characterization, soundness, cycle-free completeness, minimum-length optimality, and finite-space termination. |
| §3.2 & §4.3 (`main.tex:176–178, 301`) | `HasConvergentVariant.hiddenLTS_terminating`, `bertEB_halts_of_convergent_variant`, `bertEB_diverges_without_convergence` | Event-B convergent-variant termination on infinite state spaces vs. divergence (`Cslib.LTS.OmegaExecution`). |
| §4.3 (`main.tex:303`) | `mem_bertBDedup_iff`, `mem_bertEBDedupIter_iff`, `directFirst_sound`, `directFirst_complete_of_le`, `directFirst_complete_of_finite`, `directFirst_backtracks_on_dead_end`, `directFirst_not_minimal` | Deduplication invariance and backtracking mixed direct-first search (soundness, completeness, and non-minimality). |
| §2.1 & §3.2 (`main.tex:114–120, 172`), §7 (`main.tex:427`) | `trafficAbstract_safety_inv`, `trafficConcrete_safety_inv`, `trafficAbstractTrace_valid`, `trafficConcrete_bertEB_minimal`, `trafficExpectedConcreteTrace_to_sMTr`, `bLight_interleave_bertB_witness` | Traffic Light Event-B case study (exact length-5 minimal refinement and `SMTr` hiding) and classical B interleaving witness. |

## Formalization Notes

1. **Livelock-pruning filter in Algorithm 2 (Algorithm 2, line 21, `main.tex:280`, `arXiv:2207.14043`)**:
   - In `main.tex:246`, the prose states *"We remove every transition we have already seen from the found solutions to avoid being livelocked as we made no progress in reducing the task size"*, and line 21 carries the comment `% Remove all solutions leading into livelock`. However, the displayed formula on line 21 (`main.tex:280`) prints set intersection `t ← t ∩ entry(2)` rather than set difference `t ← t \ entry(2)`.
   - Under the literal intersection formula (`Papers.arxiv_2207_14043.bertEBStepEntryLiteralInter`), whenever `entry(2) = ∅` (as at initialization and after every direct match at line 18), the hidden branch is permanently empty (`literalInter_hidden_empty_of_empty_seen`), so literal Algorithm 2 fails to find any refinement whenever a `skip` or stuttering step is required (`literalInter_incomplete_when_hidden_required`), including on the paper's own Traffic Light trace (`trafficConcrete_literalInter_fails`). Conversely, if `entry(2)` starts nonempty containing a `skip` self-loop, literal `t ∩ entry(2)` retains that self-loop indefinitely and livelocks (`literalInter_livelock_of_nonempty_seen`).
   - Replacing `t ∩ entry(2)` by the prose-consistent set difference `t \ entry(2)` (`tran ∉ entry.seen` in `bertEBStepEntry`) restores full soundness, cycle-free completeness, minimum-length optimality, and termination on finite or convergent Event-B machines (`bertEB_complete_and_minimal`, `bertEB_halts_of_finite`, `bertEB_halts_of_convergent_variant`, `trafficConcrete_bertEB_minimal`).

2. **Hidden-branch transition predicate in Algorithm 2 (Algorithm 2, line 20, `main.tex:278–279`, `arXiv:2207.14043`)**:
   - Line 20 prints `(op' ∈ skip ∨ op' ∈ alt(tOp)) ∧ cS --op/M_C--> s' ∧ s' ⊑ cS` (where `tOp` refers to `op` from line 11, the transition label should be `op'` rather than `op`, and line 25 writes `mewEntry` for `newEntry`).
   - Moreover, as proved in `Papers.arxiv_2207_14043.valLe_antisymm_of_same_domain`, on two full interleaved valuations sharing the same variable domain `V_A ∪ V_C`, valuation inclusion `valLe s' cS` forces `s' = cS`. Under equality stuttering (`stutter := Eq`), Algorithm 2 cannot take any state-changing `skip` or stuttering transition (`eqStutter_incomplete_when_concrete_evolves`), and fails on the Traffic Light case study (`trafficConcrete_eqStutter_fails`). Formalizing the stuttering condition as abstract-state preservation (`stutter : StateC → StateC → Prop`, instantiated to `SameAbstract V_A` / `trafficStutter` comparing only the abstract projection) faithfully captures Section 2.1 and Section 3.2 (`main.tex:119–120, 172`).

## Module Layout

- `Papers/arxiv_2207_14043/Defs.lean`: `Transition`, `Trace`, `lastState`, `ValidTrace` (on `Cslib.LTS.Execution`), `IsBTraceRefinement`, `EventBRefinesFrom`, `HiddenOp`/`hideEventBLTS` (`Cslib.LTS.SMTr` hiding bridge), and transitivity.
- `Papers/arxiv_2207_14043/Machine.lean`: `Valuation`, `valLe`, `restrict`, `Machine`, `Machine.toLTS`, `Machine.interleave` (`M_A ∥ M_C`), and Back–Wright simulation asymmetry (`Cslib.LTS.IsSimulation`).
- `Papers/arxiv_2207_14043/BertB.lean`: Algorithm 1 (`bertB`), exact soundness and completeness (`mem_bertB_iff`), deduplication (`bertBDedup`), and interleaved-machine specialization.
- `Papers/arxiv_2207_14043/BertEventB.lean`: Algorithm 2 (`bertEBIter`, `bertEBFinite`), `PartialEventBRefines`, soundness, cycle-free completeness, exact minimum-length optimality, and finite-space termination.
- `Papers/arxiv_2207_14043/BertEventBAnalysis.lean`: Convergent-variant termination (`Cslib.LTS.Terminating`), divergence without convergence (`Cslib.LTS.OmegaExecution`), deduplication invariance, depth-bounded backtracking mixed direct-first search, and literal line 20–21 counterexamples.
- `Papers/arxiv_2207_14043/TrafficLight.lean`: Traffic Light Event-B case study (including `SMTr` hiding and literal counterexamples) and classical B interleaved-machine non-degenerate joint witnesses.
