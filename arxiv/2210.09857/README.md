# Compositional Reasoning for Side-effectful Iterators and Iterator Adapters (`arXiv:2210.09857`)

Lean 4 formalization of the specification methodology, soundness theory, iterator and iterator
adapter specifications, type-dependent out-of-band contract refinement rules, and client
verifications from *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*
(`arXiv:2210.09857v1`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*
- **Author(s)**: Aurel Bílý, Jonas Hansen, Peter Müller, Alexander J. Summers
- **Copyright**: Copyright © 2022 Aurel Bílý, Jonas Hansen, Peter Müller, Alexander J. Summers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09857 (`arXiv:2210.09857v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2210_09857` and build on canonical upstream
carriers from `Mathlib` (`Relation.ReflTransGen`), `Cslib` (`Cslib.LTS`, `List.IsChainFromTo`,
`Relation.RelatesInSteps`), and `CslibFrontier` (`Cslib.DataStructure.StateTransitionSpec`,
`Cslib.DataStructure.StateTransitionSpec.Hoare`).

| Module | Source sections (`main.tex`) | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2210_09857.Defs` | §§3.1–3.3, 4.1–4.3, 6.1–6.2 | `IterImpl`, `IteratorSpec` (`produced`, `completed`, `step`, `leadsto`), proof obligations `Q₁`–`Q₅`, `ClosureSpec`, `CallDesc`, `IterCallDesc`, `MethodContract`, `Refines` |
| `Papers.arxiv_2210_09857.Soundness` | §§3.2–3.3, 4.3, 6.2, 7 | Equivalence of `Q₄` forms, global and valid-state multi-step soundness, extra-mutator soundness, Hoare loop rules, closure chain history-invariant soundness, type-dependent contract soundness |
| `Papers.arxiv_2210_09857.Iterators` | §§3.4, 4.1, 4.4, 5.1, Table 1 | `allFalse`, `Counter` (spec, clients, and formalization-note witnesses), `VecIntoIter`, `OptionIntoIter`, generic `Double<I>` adapter and client |
| `Papers.arxiv_2210_09857.Adapters` | §§3.1, 3.4, 5.2–5.3, Table 1 | Generic `Map<I, F>` (nested call descriptions, `st`-trace `leadsto`, bridge to `leadsto ∧ hist_inv`, non-stationary counterexample), `Filter<I, F>`, `Zip<I₁, I₂>` |
| `Papers.arxiv_2210_09857.Clients` | §§1, 5.2–5.3 | Single-`Map` side-effect client, chained `Map(Map(...))` counterexample and repaired verification, unbounded `sum_vec`, Section 1 `VecIntoIter → Map → Filter` chain, and joint non-vacuity witnesses |
| `Papers.arxiv_2210_09857` | Umbrella | Public re-export of all five modules |

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2210_09857` |
| :--- | :--- |
| `Q₄` append vs. prefix-length-last (§3.3 L290 vs. §4.3 L432–436, §6.2 L790–794) | `obligationQ4_iff_prefix`, `IteratorSpec.SatisfiesObligations.produced_eq_append_toList` |
| Global multi-step soundness via reflexive-transitive closure of `step` (§3.2 L272, §3.3 L280, §7 L812) | `soundness_global_mtr`, `soundness_global_canReach` |
| Valid-state inductive soundness, fused completion, and arbitrary intermediate pairs (§3.2, §7) | `soundness_valid_mtr`, `soundness_valid_fused_suffix`, `soundness_valid_chain`, `soundness_valid_relatesInSteps` |
| Generalization to additional mutating methods maintaining `leadsto` (§7 L814) | `withMutatorsLTS`, `soundness_with_mutators` |
| Compositional Hoare loop-invariant rules and finite termination (§3.2 L275, §3.3 L295) | `hoare_next_valid`, `hoare_repeat_leadsto`, `stepN_reaches_completed` |
| Closure multi-step history-invariant soundness (§3.4 L322, §5.3 L738) | `closure_chain_histInv`, `closure_chain_stateInv` |
| Behavioural-subtyping soundness of type-dependent contracts & erroneous contract refutation (§6.2 L771–805) | `MethodContract.Refines.satisfies_base`, `globalIteratorSpecContract_refines_trivial`, `validIter_satisfies_iteratorSpecContract`, `erroneousAlwaysSome_refuted_of_completed`, `counter_refutes_erroneousAlwaysSome` |
| `Counter` specification and three clients (§3.4 L302–316, §4.4 L446–542) | `counterPartialSpec_wellFormed`, `counter_next_satisfies_stepV1`, `counter_new_valid`, `counter_validIter`, `counter_client_nonempty`, `counter_client_exact`, `counter_client_loop` |
| `VecIntoIter`, `OptionIntoIter`, and generic `Double<I>` adapter (§5.1 L558–596, Table 1) | `vecIter_validIter`, `vecIter_drain_produced`, `optionIter_validIter`, `double_validIter`, `double_stepN_produced_eq_map`, `double_counter_client` |
| Generic `Map<I, F>` with nested call descriptions & ghost trace `st` (§5.2 L604–628, §5.3 L654–707) | `mapStepNested_implies_singleAdapter`, `map_next_preserves_with_pre`, `map_validIter`, `map_stationary`, `mapTraceLeadsto_to_chains`, `mapTraceLeadsto_implies_prev_and_histInv` |
| Generic `Filter<I, F>` and `Zip<I₁, I₂>` adapters (§3.1 L261, §5.1 L551, Table 1) | `filter_validIter`, `filter_pure_stepN_produced`, `filterTerminationMeasure`, `zip_validIter`, `zip_stepN_produced_eq_zip` |
| Section 5.2 single-`Map` side-effect client (§5.2 L636–644) | `sec52_map_side_effect_client` |
| Section 5.3 chained `Map(Map(Counter(2), cl_1), cl_2)` (§5.3 L676–685) | `sec53_chained_map_client`, `chained_map_literal_body_counterexample` |
| Section 5.3 unbounded `sum_vec` verification (§5.3 L715–738) | `sec53_sum_vec_correct` |
| Section 1 motivating chain `vec.iter().map(...).filter(< 10).collect()` (§1 L125–147) | `sec1_motivating_chain_general`, `sec1_motivating_chain_example` |
| Unconditional joint non-vacuity witnesses | `methodology_joint_nonvacuity`, `global_wellFormed_joint_nonvacuity` |

## Scope Notes

The empirical Prusti/Viper benchmark timings in Table 1 (`main.tex:823-851`) and Rust syntax/borrowing
engineering descriptions (§2, §6.1 syntax) are outside the mathematical theorem scope. Every
iterator and adapter type evaluated in Table 1 (`counter`, `double`, `filter`, `map`,
`option_intoiter`, `vec_intoiter`, `zip`) is formalized at the mathematical snapshot level.

## Formalization Notes

Three minor statement discrepancies in `main.tex` (`arXiv:2210.09857v1`)
were identified during formalization; each is documented with a compiling counterexample theorem
under standard Lean axioms together with the corresponding sharp repair:

1. **Chained `Map` closure body mismatch (`main.tex:678-683`, Section 5.3):**
   In the two-adapter `Map` client, `cl_1` is annotated with
   `#[ensures(sum == old(sum) + arg && result == arg + 1)]` (line 678) and the client asserts
   `map_iter_2.next().unwrap() == 2` (line 683), while the printed closure body reads
   `|arg| { sum += arg; arg * 2 }` (line 679). On the first element `arg = 0`, the literal body
   returns `0 * 2 = 0 ≠ 0 + 1`, violating its own postcondition and causing `map_iter_2.next()` to
   return `some 0 ≠ some 2` (`Papers.arxiv_2210_09857.chained_map_literal_body_counterexample`).
   Replacing the body expression with `arg + 1` matches the `#[ensures]` contract and makes the
   client verification hold compositionally (`Papers.arxiv_2210_09857.sec53_chained_map_client`).

2. **Post-completion state stationarity for `Map.leadsto` (`main.tex:692-707`, Section 5.3):**
   Proof obligations `Q₁`–`Q₅` (`main.tex:282-293`) require a completed iterator to preserve
   `produced` (`Q₃`) and remain completed (`Q₅`), but do not require its internal state snapshot to
   remain unchanged. However, `Map.leadsto` simultaneously requires `i_p.st.is_prefix_of(i_c.st)`
   (line 694), `i_c.st.len() == i_c.produced().len() + 1` (line 695), and
   `i_c.st.last() === (i_c.f, i_c.prev_iter)` (line 696). If a completed predecessor mutates an
   internal field while returning `none`, `i_c.produced` stays unchanged (`Q₃`), forcing
   `i_c.st = i_p.st` and hence contradicting `i_c.st.last().2 = i_c.prev_iter`
   (`Papers.arxiv_2210_09857.map_leadsto_nonstationary_counterexample`). Adding the natural
   completion-stationarity condition `IsStationaryOnCompleted` (`completed s → (next s).1 = s`),
   which holds for `Counter`, `VecIntoIter`, `OptionIntoIter`, `Double`, `Filter`, and is preserved
   by `Map` itself (`Papers.arxiv_2210_09857.map_stationary`), restores full compositional
   soundness (`Papers.arxiv_2210_09857.map_validIter`).

3. **`Counter` constructor domain and abridged `step` vs. `leadsto` (`main.tex:456-457, 514-525`,
   Section 4.4):**
   - `Counter::new(end)` carries `#[ensures(Iterator::leadsto(&result, &result))]` (line 456) with
     no precondition on `end`, whereas `leadsto` requires `0 ≤ i_c.pos ∧ i_c.pos ≤ i_c.end + 1`
     (line 520). For `end = -2` and `pos = 0`, `0 ≤ -1` fails
     (`Papers.arxiv_2210_09857.counter_new_neg_two_not_valid`); the sharp precondition is
     `-1 ≤ end` (`Papers.arxiv_2210_09857.counter_new_valid`).
   - In lines 514–516, `Counter.step` is simplified to `!i_p.completed() ==> (i_c.pos == i_p.pos + 1)`
     by moving `i_p.end == i_c.end` and `produced` invariants into `leadsto`. Consequently,
     `Counter.step` together with `Q₂`–`Q₅` does not by itself imply `Counter.leadsto`
     (`Papers.arxiv_2210_09857.counter_abridged_step_not_implies_leadsto`), whereas the concrete
     `Counter.next` implementation directly preserves `Counter.leadsto` as a postcondition (as
     noted in Section 8, `main.tex:821`; `Papers.arxiv_2210_09857.counter_validIter`).
