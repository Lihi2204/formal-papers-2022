# A Formal Framework for Distributed Cyber-Physical Systems (`arXiv:2207.01048`)

Lean 4 (`v4.36.0`) formalization of Benjamin Lion, Farhad Arbab, and Carolyn Talcott, *A Formal Framework for Distributed Cyber-Physical Systems* (`arXiv:2207.01048`). All definitions, lemmas, theorems, counterexamples, and application results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A Formal Framework for Distributed Cyber-Physical Systems*
- **Author(s)**: Benjamin Lion, Farhad Arbab, Carolyn Talcott
- **Copyright**: Copyright © 2022 Benjamin Lion, Farhad Arbab, Carolyn Talcott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01048 (`arXiv:2207.01048`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2207_01048` and are re-exported by `Papers/arxiv_2207_01048.lean`. Infinite streams build directly on `Cslib.ωSequence` (`Cslib.Foundations.Data.OmegaSequence.Defs`).

- [`Papers/arxiv_2207_01048/TES.lean`](Papers/arxiv_2207_01048/TES.lean): positive real timestamps `PosReal`, Timed-Event Streams `TES` over an event universe `𝔼`, derivative `TES.deriv`, timestamp domain `TES.dom`, time lookup `TES.atTime`, stream containment `TES.Contained` (`TES.containmentPartialOrder`), interleaving union `TES.union` (`σ ∪ τ`), and silent-observation insertion (`TES.insertSilentAfter`, `TES.insertSilentHead`).
- [`Papers/arxiv_2207_01048/Component.lean`](Papers/arxiv_2207_01048/Component.lean): components `Component` (`C = (E, L)`), unit `1`, empty `0`, free component, binary and indexed unions, refinement `Component.Refines` (Lemma 1), containment `Component.Contained` (Lemma 2 + non-antisymmetry counterexample), interaction signatures `InteractionSignature`, algebraic product `Component.prod` (with distributivity over same-interface unions), synchronous product `syncProd` (`⋈`) with commutativity and associativity, and the counterexample plus sharp repair for Lemma 3.
- [`Papers/arxiv_2207_01048/Division.lean`](Papers/arxiv_2207_01048/Division.lean): divisibility (`RightDivisible`, `LeftDivisible`, `Divisible`), quotient sets (`rightQuotients`, `leftQuotients`), choice-function division (`rightDivision`, `leftDivision`), the Table 2 counterexample (`exists_quotients_no_lower_bound_sync`), Theorem 1 (`quotients_finite_has_lowerBound`, `quotients_nonempty_finite_has_lowerBound`), and the counterexample plus exact sharp characterization for Lemma 4.
- [`Papers/arxiv_2207_01048/Conformance.lean`](Papers/arxiv_2207_01048/Conformance.lean): conformance (`RightConformant`, `LeftConformant`, `Conformant`), coordinator sets (`rightCoordinators`, `leftCoordinators`), principal coordinators (`rightPrincipalCoordinator`, `leftPrincipalCoordinator`), generalized Theorem 2 (`leftCoordinators_has_upperBound`, `coordinators_finite_has_upperBound`), and non-degenerate intended-domain witnesses (`theorem1_nonvacuous_witness`, `theorem2_nonvacuous_witness`) using `strictSyncSig`.
- [`Papers/arxiv_2207_01048/Applications.lean`](Papers/arxiv_2207_01048/Applications.lean): roaming robots (`robotComponent`), field and grid interfaces (`fieldInterface`, `gridInterface`, `nonOverlappingSquares`), field–robot interaction signature (`fieldRobotSig`, `fieldRobotProd_comm`), grid approximation divisibility (`gridApproximation_divisible`), update pruning (`pruneUncomposable`, `update_pruning_preserves_syncProd`, `update_pruning_strict_quotient`), global sorting coordination (`globalCoordinator_sorted`), and the 3-robot minimalist coordination comparison (`no_single_robot_sorting_coordinator`, `minimalist_coordinator_conforms`).

## Correspondence with `main.tex`

| Source item (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2207_01048` | Status |
| :--- | :--- | :--- |
| TES, `σ'`, `pr₁`, `pr₂`, `σ(t)`, `dom(σ)` (L98–102) | `TES`, `TES.deriv`, `TES.pr₁`, `TES.pr₂`, `TES.atTime`, `TES.dom`, `TES.over` | Faithful |
| Definition 1: Component (L109–112) | `Component` | Faithful |
| Example 1: Roaming robots (L120–150) | `Direction`, `CPSEvent`, `robotInterface`, `robotComponent`, `robotComponent_behavior_nonempty` | Faithful |
| Example 2: Field (L157–174) | `fieldInterface`, `nonOverlappingSquares`, `nonOverlappingSquares_of_abs_gt_one` | Faithful |
| Definition 2: Refinement (L194–197) | `Component.Refines` | Faithful |
| Lemma 1 (`lemma:po-ref`, L198–204, 787–790) | `Component.refinementPartialOrder` | Faithful |
| Definition 3: Containment (L207–211) | `TES.Contained`, `TES.containmentPartialOrder`, `Component.Contained` | Faithful |
| Lemma 2 (`lemma:po-cont`, L213–220, 791–806) | `Component.containmentPreorder`, `Component.containmentPartialOrder` | Faithful |
| Remark: non-antisymmetry without antichain (L222–226) | `Component.exists_contained_mutual_ne` | Faithful |
| Definition 4: Product (L245–251) | `InteractionSignature`, `Component.prod` | Faithful |
| Example 4: Synchronous signature `Σ_sync`, `⋈` (L264–292) | `TES.union`, `syncRel`, `syncSig`, `syncProd`, `syncProd_comm`, `syncProd_assoc` | Faithful |
| Example 5: Field–Robot signature `Σ_RF` (L293–306, 537) | `fieldRobotMatch`, `fieldRobotRel`, `fieldRobotSig`, `fieldRobotProd_comm` | Faithful |
| Definition 5: Monotonicity (L319–323) | `IsMonotonicProd` | Faithful |
| Lemma 3 (`lemma:comp`, L331–337, 809–815) | `not_isMonotonicProd_syncProd`, `exists_syncProd_not_refines_nonempty`, `syncProd_refines_of_inter_eq`, `syncProd_refines_of_interface_eq`, `exists_not_syncProd_refines_of_mem_sdiff_inter` | Clarified with counterexample & sharp repair (see Formalization Notes) |
| Definitions 6–8: Divisibility, quotients, division (L353–374) | `RightDivisible`, `LeftDivisible`, `Divisible`, `rightQuotients`, `leftQuotients`, `IsChoiceFun`, `exists_choiceFun`, `rightDivision`, `leftDivision` | Faithful |
| Table 2 counterexample (L386–405) | `exists_quotients_no_lower_bound_sync` | Faithful (see Formalization Notes) |
| Theorem 1 (`th:div`, L412–437) | `quotients_finite_has_lowerBound`, `quotients_nonempty_finite_has_lowerBound`, `theorem1_nonvacuous_witness` | Faithful |
| `1`, `0`, silent-observation closure (L449–451) | `Component.unit`, `Component.zero`, `ClosedUnderSingleInteriorSilentInsertion`, `ClosedUnderSingleSilentInsertion`, `ClosedUnderSilentInsertion` | Faithful |
| Lemma 4 (`lemma:unit`, L454–466) | `exists_singleSilent_unit_not_mem_rightQuotients`, `exists_singleSilent_unit_not_mem_rightQuotients_nonempty`, `unit_mem_rightQuotients_sync_iff`, `unit_mem_rightQuotients_sync`, `exists_choiceFun_rightDivision_self_eq_unit` | Clarified with counterexample & exact iff repair (see Formalization Notes) |
| Definitions 9–11: Conformance & coordinators (L483–502) | `RightConformant`, `LeftConformant`, `Conformant`, `rightCoordinators`, `leftCoordinators`, `rightPrincipalCoordinator`, `leftPrincipalCoordinator`, `rightQuotients_diff_zero_subset_leftCoordinators` | Faithful |
| Theorem 2 (`th:conf`, L517–522, 818–845) | `leftCoordinators_nonempty_has_upperBound`, `leftCoordinators_has_upperBound`, `coordinators_finite_has_upperBound`, `theorem2_nonvacuous_witness` | Generalizes (see Formalization Notes) |
| Section 4.1–4.3 & Section 5.1 applications (L546–709) | `gridApproximation_divisible`, `pruneUncomposable`, `update_pruning_preserves_syncProd`, `update_pruning_strict_quotient`, `sortedComponent`, `globalCoordinator_sorted`, `no_single_robot_sorting_coordinator`, `minimalist_coordinator_conforms`, `syncProd_behavior_of_disjoint` | Faithful |

## Formalization Notes

1. **Monotonicity of the synchronous product `⋈` (Lemma 3, `lemma:comp`, `main.tex:331-334` and `main.tex:809-815`, `arXiv:2207.01048`)**:
   Under Definition 2 (`B ⊑ A ↔ E_B ⊆ E_A ∧ L_B ⊆ L_A`) and Example 4 (`(σ, τ) ∈ R_sync(E_1, E_2) ↔ ∀ t, σ(t) ∩ E_2 = τ(t) ∩ E_1`), enlarging the interface from `E_B` to `E_A` strengthens the synchronization constraint with `C` on any event in `(E_A \ E_B) ∩ E_C`. Consequently, the literal statement of Lemma 3 does not hold whenever `𝔼` is nonempty:
   - `not_isMonotonicProd_syncProd` disproves `IsMonotonicProd syncProd` for every nonempty event type `𝔼`, and `exists_syncProd_not_refines_nonempty` exhibits a non-degenerate counterexample with nonempty interfaces and non-silent behaviors whenever `𝔼` has two distinct events.
   - `syncProd_refines_of_inter_eq` proves the sharp repair: if `B ⊑ A` and `A.interface ∩ C.interface = B.interface ∩ C.interface` (in particular when `B.interface = A.interface`, `syncProd_refines_of_interface_eq`), then `B ⋈ C ⊑ A ⋈ C`.
   - `exists_not_syncProd_refines_of_mem_sdiff_inter` proves the sharpness converse: whenever `(E_A \ E_B) ∩ E_C` is nonempty, monotonicity fails for suitable components on those interfaces.

2. **Unit divisibility and silent-observation closure (Lemma 4, `lemma:unit`, `main.tex:451-461`, `arXiv:2207.01048`)**:
   The informal definition of closure under insertion of silent observations in `main.tex:451` specifies inserting a single silent observation `(∅, t)` strictly between consecutive timestamps `t_1 < t < t_2` (and contains a minor typographical swap of `σ` and `τ` in the shifted indices). Even if single-step insertion is strengthened to permit insertion before `t_0` as well (`ClosedUnderSingleSilentInsertion`), single-step closure only implies closure under finitely many insertions, whereas forming `σ ∪ τ` for an arbitrary stream `τ ∈ TES(∅)` can insert infinitely many silent observations simultaneously:
   - `exists_singleSilent_unit_not_mem_rightQuotients` and the nonempty-interface, non-silent variant `exists_singleSilent_unit_not_mem_rightQuotients_nonempty` prove that single-step silent-observation closure does not imply `1 ∈ A /*_{Σ_sync} A`.
   - `unit_mem_rightQuotients_sync_iff` and `unit_mem_rightQuotients_sync` establish the exact necessary and sufficient condition: `1 ∈ A /*_{Σ_sync} A` holds if and only if `A` is closed under arbitrary (non-Zeno) silent-observation insertion (`ClosedUnderSilentInsertion A`, characterized equivalently via domain extensions preserving `atTime` in `closedUnderSilentInsertion_iff`).

3. **Generalization of Theorem 2 (`th:conf`, `main.tex:517-522` and `main.tex:818-845`, `arXiv:2207.01048`)**:
   The statement of Theorem 2 assumes that `×_{(R, ⊕)}` is commutative, associative, idempotent, and monotonic, and restricts to finite subsets of coordinators. As the union-distributivity argument in `main.tex:822-828` shows, associativity, idempotency, monotonicity, and finiteness are not needed: `leftCoordinators_has_upperBound` and `rightCoordinators_nonempty_has_upperBound` hold for arbitrary (possibly infinite) families of same-interface coordinators under any interaction signature `sig`, and `coordinators_finite_has_upperBound` specializes this directly to commutative products and finite subsets.

4. **Idempotency of `⋈` and silent observations (`main.tex:528`, `arXiv:2207.01048`)**:
   The prose remark at `main.tex:528` observes that `⋈` satisfies the hypotheses of Theorems 1 and 2. On arbitrary components containing silent observations `(∅, t)` at distinct timestamps, `⋈` is not idempotent (`exists_not_syncProd_idem`), because two traces with identical time-indexed observables `σ(t) = τ(t)` but different silent timestamps merge to a trace containing the union of their silent timestamps. We prove that `⋈` is both idempotent and same-interface refinement-decreasing (`C ⋈ D ⊑ C`, hence `C ⋈ D ≤ C`) on components with no silent observations (`syncProd_idem_of_noSilentObs`, `syncProd_refines_left_of_noSilentObs`) as well as on components closed under arbitrary silent-observation insertion (`syncProd_idem_of_closedUnderSilentInsertion`, `syncProd_refines_left_of_closedUnderSilentInsertion`).

5. **Minor presentation clarifications in examples (`main.tex:171, 386-405`, `arXiv:2207.01048`)**:
   - In Table 2 (`main.tex:386-405`), instantiating the symbolic timestamps `t_1, t_2, ...` with two distinct timestampings `{1, 2, ...}` and `{2, 3, ...}` yields the intended free-interleaving obstruction proving `exists_quotients_no_lower_bound_sync` (whereas with a single fixed timestamping, a singleton component over `{2}` at that same timestamping would compose synchronously with `B` to yield `A`).
   - In Example 2 (`main.tex:171`), the physical non-overlap condition for unit squares of side 1 is formalized faithfully as disjointness of the 2D squares `[x - 1/2, x + 1/2] × [y - 1/2, y + 1/2]` and `[u - 1/2, u + 1/2] × [v - 1/2, v + 1/2]` (`nonOverlappingSquares`), rather than requiring simultaneous disjointness of both coordinate projections.
