# Regression verification of unbalanced recursive functions with multiple calls (long version)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chaked R. J. Sayedoff and Ofer Strichman, *Regression verification of
unbalanced recursive functions with multiple calls (long version)* (`arXiv:2207.14364`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Regression verification of unbalanced recursive functions with multiple calls (long version)*
- **Author(s)**: Chaked R. J. Sayedoff, Ofer Strichman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.14364 (`arXiv:2207.14364v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All definitions, proof rules, propositions, verification algorithms, complexity bounds, and all six
examples (plus Fig. `fig:f1f2cond`) from `main.tex` are formalized in
`namespace Papers.arxiv_2207_14364` with zero `sorry`s and full universe polymorphism
(`α : Type u`, `β : Type v`).

Upstream carriers reused directly:

- `Cslib.FreeM` and `Cslib.FreeM.foldFreeM` (`Cslib.Foundations.Control.Monad.Free`,
  `Cslib.Foundations.Control.Monad.Free.Fold`) model loop-free recursive function bodies as
  computation trees over self-calls `CallF α β`.
- `Part` and `OmegaCompletePartialOrder` (`Mathlib.Order.OmegaCompletePartialOrder`) construct the
  Kleene least fixed-point denotational semantics `sem f : α → Part β` of every recursive function
  from the ω-Scott continuous one-step functional `stepFun f`.

### Modules

- [`Papers/arxiv_2207_14364.lean`](Papers/arxiv_2207_14364/): root export module.
- [`Papers/arxiv_2207_14364/Defs.lean`](Papers/arxiv_2207_14364/Defs.lean): recursive-function bodies, Kleene least
  fixed-point semantics `sem`, finite pruned call-tree unrollings (`UnrollPlan`, `unrollBody`),
  semantic preservation of unrolling (`sem_unroll`), base/step domain split, and Definitions 1–3.
- [`Papers/arxiv_2207_14364/Soundness.lean`](Papers/arxiv_2207_14364/Soundness.lean): soundness of Eq. (1) (Hoare's
  recursion rule), Eq. (2) (`(PART-EQ)`), Proposition 1 (`(PATH-PART-EQ)`), Proposition 2 and
  Algorithms 1–2 (`(PATH-BASE-EQUIV)` / `(PATH-STEP-EQUIV)`, two-step `GetBaseCasePrecondition`,
  symbolic execution), Section 3.1.1 call-tree complexity separation, Algorithm 3
  (`FindSyncUnrolling`) and shift-equivariant global lifting, and Proposition 3 / Algorithm 4
  (`(FULL-PART-EQ)` / `ProvePartEq`).
- [`Papers/arxiv_2207_14364/Examples.lean`](Papers/arxiv_2207_14364/Examples.lean): Examples 1–4 (`sum1`/`sum2`,
  `fib1`/`fib2`, `fig:f1f2susetup`, `pascal1`/`pascal2`).
- [`Papers/arxiv_2207_14364/MultiPathExamples.lean`](Papers/arxiv_2207_14364/MultiPathExamples.lean): Examples 5–6
  (`switch1`/`switch2`, `red1`/`red2`) and Section 5 (`cond1`/`cond2`, Fig. `fig:f1f2cond`).

## Correspondence to `arXiv:2207.14364` (`main.tex`)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2207_14364` |
| :--- | :--- |
| Partial equivalence (§1, L58–64) | `PartialEquiv`, `PartialEquivOn`, `sem_eq_of_partialEquiv_of_dom` |
| Eq. (1) Hoare's recursion rule (`eqn:parteq`, L111–113) | `SatisfiesSpec`, `hoare_recursion_sound`, `sum1_ge_input` |
| Eq. (2) `(PART-EQ)` (`eq:rvtrule`, L118–127) | `PartEqRelationalPremise`, `StepEquivUF`, `partEq_relational_sound`, `partEq_uf_implies_relational`, `partEq_sound` |
| Definition 1 (`def:relatedcalls`, L129–132) | `IsRelatedCall`, `exists_relatedCall_of_inSync` |
| Example 1 (`ex:main`, Fig. `fig:sump`, L135–192) | `sum1`, `sum2`, `sum1_sum2_inSync`, `sum1_sum2_stepEquivUF`, `sum1_sum2_partialEquiv`, `sum1_sum2_sem_eq` |
| Definition 2 (`def:sync`, L201–203) | `InSync` |
| Example 2 (`ex:unroll`, Fig. `fig:f1f2`, L218–263) | `fib1`, `fib2`, `fibUnroll`, `fib1_fib2_not_inSync`, `fib1_call_three_no_related`, `fib1_fib2_isSyncUnrolling`, `fib1_fib2_unroll_not_inSync_at_three`, `fib1_fib2_partialEquiv`, `fib1_fib2_sem_eq` |
| Definition 3 (`def:Sync-Unrolling`, L266–268) | `UnrollPlan`, `UnrollPair`, `unrollBody`, `IsSyncUnrollingOn`, `IsSyncUnrolling` |
| Proposition 1 (`prop:pathsound`, L333–340) | `PathBaseEquiv`, `PathStepEquiv`, `pathPartEq_sound`, `pathPartEq_sound_baseCaseDomain` |
| Proposition 2 (`prop:premisesound`, L348–356) | `sem_unroll`, `provePathBaseEquiv_sound`, `pathStepEquiv_step_sound`, `pathPremises_sound`, `fib1_fib2_partialEquiv_via_pathPremises` |
| Algorithm 1 & `GetBaseCasePrecondition` (`alg:ExtendedBaseProof`, Figs. `fig:gbc-1`, `fig:f1f2bc`, L366–460) | `blockBody`, `getNaturalBaseCase`, `getNaturalBaseCase_eq_baseInputs`, `getBaseCasePrecondition`, `baseCaseDomain_eq_getBaseCasePrecondition`, `DepthBoundedSymExec`, `depthBoundedSymExec_sound`, `SymExecPath`, `SymExecCover`, `symExecCover_sound`, `provePathBaseEquiv_sound`, `fib1_naturalBaseCase`, `fib1_bcpc`, `fib2_bcpc` |
| Example 3 (`fig:pascal`, L466–502) | `pascal1`, `pascal2`, `pascalUnroll`, `pascal1_pascal2_isSyncUnrolling`, `pascal1_pascal2_partialEquiv`, `pascal1_pascal2_sem_eq`, `pascal_bcpc_unbounded_depth`, `pascal_not_depthBoundedSymExec` |
| Complexity comparison (§3.1.1, L537–546) | `callTreeNodes`, `callTreeLeaves`, `callTreeNodes_ge_pow`, `callTreeNodes_mul_sub_one`, `symExec_lt_cbmc_bound` |
| Algorithm 2 (`alg:StepCaseProof`, L551–567) | `PathStepEquiv`, `pathStepEquiv_step_sound` |
| Algorithm 3 (`alg:Findunrolling`, L633–655) | `FindSyncUnrollingWitness`, `findSyncUnrolling_witness_mem_stepCaseDomain`, `ShiftEquivariantOn`, `findSyncUnrolling_global_sync_of_shiftEquivariant` |
| Example 4 (`fig:f1f2susetup`, L657–718) | `fib_findSyncUnrolling_witness`, `fib_findSyncUnrolling_blocked_le_five` |
| Example 5 (`fig:f1f2switch`, L723–764) | `switch1`, `switch2`, `switch1_switch2_sem_eq`, `switch1_switch2_unroll_fails_stepEquiv` |
| Example 6 (`fig:redundentcalls`, L767–806) | `red1`, `red2`, `redDeepUnroll`, `red1_red2_sem_eq`, `red1_red2_shallow_not_sync`, `red1_red2_deep_sync_on_ge_five`, `red1_red2_deep_fails_stepEquiv_at_six` |
| Section 5 Proposition (`(FULL-PART-EQ)`, L850–873) | `partDomain`, `fullPartEq_sound_cover`, `fullPartEq_sound`, `fullPartEq_sound_feasible`, `cond1_cond2_partialEquiv_via_fullPartEq` |
| Algorithm 4 (`alg:provemcr`, Fig. `fig:checkfeasibility`, Fig. `fig:f1f2cond`, L817–934) | `checkFeasibility_iff_disjoint`, `provePartEq`, `provePartEq_sound`, `cond1`, `cond2`, `cond1_cond2_partialEquiv_via_provePartEq`, `cond1_cond2_sem_eq` |

## Formalization Notes

All three formal propositions (`prop:pathsound`, `prop:premisesound`, and the Section 5 soundness
proposition for `(FULL-PART-EQ)`) hold unconditionally as stated when function restriction
`f|_a` in `(FULL-PART-EQ)` restricts the top-level entry input (with the proof proceeding by
simultaneous strong induction on call depth across all path pairs). Two minor informal remarks in
the compiled examples of `arXiv:2207.14364` are refined with compiling witnesses:

1. **Example 4 (`main.tex:716`, Fig. `fig:f1f2susetup`)**: The prose remarks that CBMC finds a
   counterexample for any `n > 2`. Because `assume(n > 2)` is checked at entry of every recursive
   call in Fig. `fig:f1f2susetup` (including the recorded leaf `n - 3`), any `n ≤ 5` is blocked by
   the guard (`Papers.arxiv_2207_14364.fib_findSyncUnrolling_blocked_le_five`), whereas every
   `n ≥ 6` yields a valid counterexample extracting `fibUnroll`
   (`Papers.arxiv_2207_14364.fib_findSyncUnrolling_witness`).
2. **Example 6 (`main.tex:769`, Fig. `fig:redundentcalls`)**: While the shallow unrolling
   `fibUnroll` cannot equalize leaf call sets due to the redundant `t2(n - 1)` call
   (`Papers.arxiv_2207_14364.red1_red2_shallow_not_sync`), unrolling both calls of `t1` once and
   `t2(n - 1)` once (`redDeepUnroll`) does equalize leaf call sets to `{n - 2, n - 3, n - 4}` for
   all `n ≥ 5` (`Papers.arxiv_2207_14364.red1_red2_deep_sync_on_ge_five`). Consistent with the
   example's takeaway, that sync-unrolling still fails the UF step-case check on even `n ≥ 6`
   because `t2` discards `r1` (`Papers.arxiv_2207_14364.red1_red2_deep_fails_stepEquiv_at_six`).
