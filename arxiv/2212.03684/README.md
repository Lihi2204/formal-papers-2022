# A Decision Diagram Operation for Reachability (`arXiv:2212.03684v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Decision Diagram Operation for Reachability* by Sebastiaan Brand, Thomas Bäck, and Alfons Laarman (`arXiv:2212.03684v1`, DOI `10.1007/978-3-031-27481-7_29`).

All definitions, algorithms, theorems, corollaries, complexity analyses, and concrete examples in Sections 1–3 and Appendix A of the source paper are formalized and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Section 4 of the source paper consists solely of empirical benchmark evaluations and contains no formal mathematical claims.

## Source & Attribution

- **Title**: *A Decision Diagram Operation for Reachability*
- **Author(s)**: Sebastiaan Brand, Thomas Bäck, Alfons Laarman
- **Copyright**: Copyright © 2022 Sebastiaan Brand, Thomas Bäck, Alfons Laarman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.03684v1 (`arXiv:2212.03684v1`); DOI: https://doi.org/10.1007/978-3-031-27481-7_29
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2212_03684.lean`](Papers/arxiv_2212_03684/) | Public umbrella re-exporting all six submodules. |
| [`Defs.lean`](Papers/arxiv_2212_03684/Defs.lean) | Ordered multi-valued and binary decision diagrams (`ROMDD`, `ROBDD`, `QuasiMDD`, `QuasiROBDD`, `StrictQuasiMDD`), interleaved variable ordering `(x_1, x_1', ..., x_n, x_n')`, Shannon cofactors, and Bryant / quasi-reduced canonicity theorems. |
| [`SymbolicTS.lean`](Papers/arxiv_2212_03684/SymbolicTS.lean) | Exact DAG / `Cslib.BranchingPrograms.BranchingProgram` bridge, `Cslib.LTS` symbolic transition-system reachability, Knaster–Tarski least fixpoint characterization (`OrderHom.lfp`), local-to-global transition relation extension, and schedule-invariant well-founded fixpoint loops. |
| [`Operations.lean`](Papers/arxiv_2212_03684/Operations.lean) | Canonical `makeNode`, `ofFun`, `union`, `inter`, relational `image` (Eq. 3), Shannon decomposition of `image`, and symbolic BFS reachability (`reachBfs`, Algorithm A1). |
| [`ReachMdd.lean`](Papers/arxiv_2212_03684/ReachMdd.lean) | Full Appendix A equivalence chain: `ReachBfs` (A1) = `ReachShannonBfs` (A2) = `ReachInnerBfs` (A3) = `ReachMdd` (Algorithm 3 / A4), Theorem 1 (`reachMdd_correct`), arbitrary schedule permutation invariance (`reachMddPerm_correct`), and quasi-ROBDD Corollary 1. |
| [`ReachBdd.lean`](Papers/arxiv_2212_03684/ReachBdd.lean) | Bryant-reduced `ReachRomdd`, Algorithm 1 (`ReachBdd`) with Corollary 1 (`reachBdd_correct`), and Algorithm 2 (`ReachBddPar`) with `reachBddPar_correct`. |
| [`Analysis.lean`](Papers/arxiv_2212_03684/Analysis.lean) | Section 3.2 ideal-case `n`-bit counter analysis (`1` loop iteration, `≤ n` memoized calls vs. `2^n - 1` BFS iterations), bad-case flip-extended relation `R' = (x_0 ⊕ x_0') ∧ R` reduction to BFS (`2^(n - 1)` loop-iteration lower bound), Figures 1–2 concrete examples, and unconditional non-degenerate witnesses. |

## Main Results & Source Mapping

All declarations live inside `namespace Papers.arxiv_2212_03684`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Sec. 2.1–2.3, Eq. (1)–(2) (`main.tex:359-466`) | `DecisionDiagram`, `DecisionDiagram.eval`, `DecisionDiagram.cofactor`, `DecisionDiagram.ROMDD`, `DecisionDiagram.ROBDD`, `DecisionDiagram.QuasiMDD`, `DecisionDiagram.QuasiROBDD`, `DecisionDiagram.IsReduced.eq_of_eval_eq`, `DecisionDiagram.IsQuasiReduced.eq_of_eval_eq`, `DecisionDiagram.IsStrictQuasi.eq_of_eval_eq`, `DecisionDiagram.toBranchingProgram` | Ordered MDDs/BDDs, Shannon semantics, cofactors, Bryant & quasi-reduced canonicity, and exact `Cslib.BranchingPrograms.BranchingProgram` DAG correspondence. |
| Sec. 2.4–2.5, Eq. (3) (`main.tex:540-628`) | `interleave`, `relImage`, `reachableStates`, `reachableStates_eq_lfp`, `mem_reachableStates_iff_lts_canReach`, `extendLocalRel`, `relImage_global_of_local`, `DecisionDiagram.QuasiMDDAt.image`, `DecisionDiagram.ROMDDAt.image` | Interleaved relation encoding, symbolic image & reachability as `OrderHom.lfp` and `Cslib.LTS.CanReach`, local-to-global relation extension, and relational `Image`. |
| Appendix A, Alg. A1 (`main.tex:930-935, 1205-1210`) | `DecisionDiagram.QuasiMDDAt.reachBfs`, `DecisionDiagram.QuasiMDDAt.stateSet_reachBfs`, `DecisionDiagram.ROMDDAt.reachBfs`, `DecisionDiagram.ROMDDAt.stateSet_reachBfs` | Symbolic BFS least-fixpoint reachability and correctness. |
| Appendix A, Alg. A2–A3 (`main.tex:1221-1255`) | `DecisionDiagram.QuasiMDDAt.reachShannonBfs`, `DecisionDiagram.QuasiMDDAt.reachShannonBfs_eq_reachBfs`, `DecisionDiagram.QuasiMDDAt.reachInnerBfs`, `DecisionDiagram.QuasiMDDAt.reachInnerBfs_eq_reachShannonBfs` | Shannon-decomposed BFS and inner-loop BFS equivalences. |
| Sec. 3.3 & App. A, Alg. 3 & **Theorem 1** (`main.tex:905-950, 1267-1322`) | `DecisionDiagram.QuasiMDDAt.reachMdd`, `DecisionDiagram.QuasiMDDAt.reachMddAt_eq_reachInnerBfs`, `DecisionDiagram.QuasiMDDAt.reachMdd_correct`, `DecisionDiagram.QuasiMDDAt.reachMddPerm_correct`, `DecisionDiagram.ROMDDAt.reachRomdd_correct` | Recursive `ReachMdd` with all four terminal base cases, equivalence to `ReachInnerBfs`, correctness `(ReachMdd S R).stateSet = reachableStates S.stateSet R.toRel` for both quasi-reduced and Bryant-reduced MDDs, and invariance under arbitrary loop schedules. |
| Sec. 3.1, Alg. 1 & **Corollary 1** (`main.tex:706-745, 943-950`) | `DecisionDiagram.ROBDD.reachBdd`, `DecisionDiagram.ROBDD.reachBdd_correct`, `DecisionDiagram.ROBDD.reachBdd_eq_reachRomdd`, `DecisionDiagram.QuasiMDDAt.quasiROBDD_reachBdd_correct` | Recursive `ReachBdd` on ROBDDs (and quasi-ROBDDs) and correctness as the binary specialization of Theorem 1. |
| Sec. 3.1, Alg. 2 (`main.tex:748-754`) | `DecisionDiagram.ROBDD.reachBddPar`, `DecisionDiagram.ROBDD.reachBddPar_correct`, `DecisionDiagram.ROBDD.reachBddPar_eq_reachBdd` | Parallelizable `ReachBddPar` variant and full correctness / equivalence to `ReachBdd`. |
| Sec. 3.2, Ideal Case (`main.tex:777-831`) | `counterInit`, `counterRel`, `counterRelAt_relCofactor_00_eq_11`, `counter_seed_eq_init`, `counter_reachBddLoopSteps_eq_one`, `counter_memoizedCalls_card_le`, `counter_memoizedCalls_closed`, `counter_reachBfsSteps_eq` | On the `n`-bit binary counter: `R[00] = R[11]`, exact seed-state cache hit, `1` loop iteration per level, `≤ n` closed memoized subcalls vs. `2^n - 1` BFS iterations. |
| Sec. 3.2, Bad Case (`main.tex:833-854`) | `flipExtendRel`, `flipExtendRel_relCofactor_00`, `flipExtendRel_relCofactor_11`, `flipExtendRel_relCofactor_01`, `flipExtendRel_relCofactor_10`, `flipExtendRel_reachBddParLoopStep_eq_bfsStep`, `flipExtendRel_reachBddParLoopSteps_eq_bfsSteps`, `flipExtendRel_counter_reachBddLoopSteps_ge` | On `R' = (x_0 ⊕ x_0') ∧ R`: exact 4-block decomposition, step-for-step equality of `ReachBddPar` to BFS, and `2^(n - 1)` loop-iteration lower bound for sequential `ReachBdd` on the flip-extended counter. |
| Fig. 1–2 & Non-Degenerate Witnesses (`main.tex:405-470`) | `fig1Bdd`, `fig1Bdd_card`, `fig1Bdd_isomorphic_subfunctions`, `fig1Bdd_redundant_subfunction`, `fig2Mdd`, `fig2Mdd_card`, `fig2Mdd_shared_subfunction`, `reachMdd_nondegenerate_witness`, `reachBdd_nondegenerate_witness` | Concrete Figure 1 BDD and Figure 2 MDD examples plus unconditional non-degenerate multi-state witnesses for Theorem 1 and Corollary 1. |

## Formalization Notes

- **Constant-reduced quasi-MDD convention (`IsQuasiReduced`) alongside `StrictQuasiMDD`**: In `Defs.lean`, `QuasiMDD` and `QuasiROBDD` adopt the constant-reduced quasi-reduced invariant `IsQuasiReduced`, which forbids level skipping at non-terminal nodes while allowing constant `0`/`1` terminal leaves at arbitrary levels. This convention directly supports all four terminal base cases of Algorithm 3 (`S = 0`, `R = 0`, `S = 1`, and `R = 1 ∧ S ≠ 0`) at every recursion level while retaining full canonicity (`IsQuasiReduced.eq_of_eval_eq`). The strict quasi-reduced invariant (`IsStrictQuasi` / `StrictQuasiMDD`), where leaves appear only at the bottom level, is also formalized together with its canonicity theorem (`IsStrictQuasi.eq_of_eval_eq`).
- **Nonempty variable domain (`[NeZero m]`)**: Multi-valued canonicity and MDD reachability results explicitly assume `[NeZero m]` (`m ≥ 1`), ensuring the domain `Fin m` is nonempty so constant functions and non-terminal nodes are uniquely determined.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries:
- **`Mathlib`**: `OrderHom.lfp` (`Mathlib.Order.FixedPoints`), `Relation.ReflTransGen` (`Mathlib.Logic.Relation`), `Equiv` / `Function.update`, `Fin` / `Finset` / `Fintype`.
- **`Cslib`**: `Cslib.LTS`, `Cslib.LTS.Relation.toLTS`, `Cslib.LTS.setImage`, `Cslib.LTS.setImageMultistep`, `Cslib.LTS.CanReach`, and `Relation.RelatesInSteps`.
- **`CslibFrontier`**: `Cslib.BranchingPrograms.BranchingProgram` and `Cslib.BranchingPrograms.BranchingProgram.Graph` (`CslibFrontier.Computability.BranchingProgram.Basic`).
