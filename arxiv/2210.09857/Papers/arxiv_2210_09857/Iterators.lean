module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurea Bílá, Jonas Hansen, Peter Müller,
   Alexander J. Summers, "Compositional Reasoning for Side-effectful Iterators and Iterator
   Adapters", arXiv:2210.09857, https://arxiv.org/abs/2210.09857. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09857.Soundness

import Mathlib.Data.List.Basic

/-!
# Concrete Iterators and the `Double` Iterator Adapter

This module formalizes the concrete iterators and simple iterator adapter presented in:

* Aurea Bílá, Jonas Hansen, Peter Müller, Alexander J. Summers,
  *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*, `arXiv:2210.09857`
  (`main.tex`, Sections 3.4, 4.1, 4.4, 5.1, and Table 1).

## Main definitions

* `allFalse`: ghost sequence predicate from Section 4.1 (`main.tex:382-384`).
* `CounterState`, `counterImpl`, `counterSpec`, `counterStepV1`, `counterPartialSpec`: the
  `Counter` iterator from Sections 3.4 (`main.tex:302-316`) and 4.4 (`main.tex:446-542`).
* `VecIterState`, `vecIterImpl`, `vecIterSpec`: polymorphic `Vec::into_iter` iterator
  (Section 5.3 `main.tex:730`, Table 1 `vec_intoiter`).
* `OptionIterState`, `optionIterImpl`, `optionIterSpec`: polymorphic `Option::into_iter` iterator
  (Table 1 `option_intoiter`).
* `DoubleState`, `doubleImpl`, `doubleSpec`, `doubleAbridgedLeadsto`: generic `Double<I>` adapter
  from Section 5.1 (`main.tex:558-596`, Table 1 `double`).

## Main results

* `counter_validIter`, `counter_new_valid`, `counter_stationary`, `counter_hasTerminationMeasure`,
  and the three client verifications `counter_client_nonempty` (`main.tex:486-488`),
  `counter_client_exact` (`main.tex:505-509`), and `counter_client_loop` (`main.tex:532-538`).
* Formalization-note witnesses `counter_new_neg_two_not_valid` (`main.tex:456-457, 520`) and
  `counter_abridged_step_not_implies_leadsto` (`main.tex:514-525`).
* `vecIter_validIter`, `vecIter_drain_produced`, `optionIter_validIter`.
* `double_validIter`, `double_produced_eq_map`, and `double_counter_client` (`main.tex:587-593`).
-/

public section

namespace Papers.arxiv_2210_09857

universe u

/-! ### Specification Language Example (Section 4.1, `main.tex:382-384`) -/

/-- Ghost function `all_false(x: GhostSeq<bool>)` from `main.tex:382-384`. -/
public def allFalse (xs : List Bool) : Prop :=
  ∀ idx (h : idx < xs.length), xs[idx] = false

/-- Equivalence of `allFalse` with elementwise membership. -/
public theorem allFalse_iff_forall_mem (xs : List Bool) :
    allFalse xs ↔ ∀ b ∈ xs, b = false := by
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact h i hi
  · intro h i hi
    exact h xs[i] (List.getElem_mem hi)

/-! ### The `Counter` Iterator (Sections 3.4 and 4.4) -/

/-- Snapshot state of the `Counter` iterator (`main.tex:451-454` with ghost field `produced` per
`main.tex:300`). -/
@[ext]
public structure CounterState where
  /-- Current counter position `pos`. -/
  pos : ℤ
  /-- Inclusive upper bound `end`. -/
  endBound : ℤ
  /-- Ghost sequence of elements yielded so far. -/
  produced : List ℤ

namespace CounterState

/-- Constructor `Counter::new(end)` (`main.tex:456-457`) starting at position `0` with empty
`produced` history. -/
@[expose, simps]
public def new (endBound : ℤ) : CounterState where
  pos := 0
  endBound := endBound
  produced := []

end CounterState

/-- Operational `next` implementation for `Counter` (`main.tex:461-468`). -/
@[expose, simps]
public def counterImpl : IterImpl CounterState ℤ where
  next s :=
    if s.pos ≤ s.endBound then
      (⟨s.pos + 1, s.endBound, s.produced ++ [s.pos]⟩, some s.pos)
    else
      (s, none)

/-- Section 4.4 initial `step` specification (`main.tex:493-499`), prior to moving `end` invariance
and `produced` properties into `leadsto`. -/
public def counterStepV1 (i_p i_c : CounterState) (r : Option ℤ) : Prop :=
  (i_p.pos ≤ i_p.endBound → i_c.pos = i_p.pos + 1 ∧ r = some i_p.pos) ∧
  i_p.endBound = i_c.endBound

/-- Full Section 4.4 specification of `Counter` (`main.tex:478-480, 514-525`). -/
@[expose, simps]
public def counterSpec : IteratorSpec CounterState ℤ where
  produced s := s.produced
  completed s := ¬ (s.pos ≤ s.endBound)
  step i_p i_c _ := i_p.pos ≤ i_p.endBound → i_c.pos = i_p.pos + 1
  leadsto i_p i_c :=
    i_p.endBound = i_c.endBound ∧
    i_p.pos ≤ i_c.pos ∧
    0 ≤ i_c.pos ∧
    i_c.pos ≤ i_c.endBound + 1 ∧
    i_c.produced.length = i_c.pos.toNat ∧
    ∀ x : ℤ, 0 ≤ x → x < i_c.pos → i_c.produced[x.toNat]? = some x

/-- Section 3.4 partial specification of `Counter` (`main.tex:306-312`), modelling monotonic
counter evolution `C_k.ctr ≤ C_l.ctr` with globally well-formed `leadsto`. -/
@[expose, simps]
public def counterPartialSpec : IteratorSpec CounterState ℤ where
  produced s := s.produced
  completed s := ¬ (s.pos ≤ s.endBound)
  step i_p i_c r :=
    (i_p.pos ≤ i_p.endBound → i_c.pos = i_p.pos + 1 ∧ r = some i_p.pos) ∧
    (¬ (i_p.pos ≤ i_p.endBound) → i_c.pos = i_p.pos ∧ r = none)
  leadsto i_p i_c := i_p.pos ≤ i_c.pos

/-- Section 3.4's `counterPartialSpec.leadsto` (`C_k.ctr ≤ C_l.ctr`) is globally well-formed:
it includes the reflexive, transitive closure of `step`. -/
public theorem counterPartialSpec_wellFormed : counterPartialSpec.LeadsToWellFormed := by
  refine counterPartialSpec.leadsToWellFormed_of_refl_trans_step (fun _ => le_refl _)
    (fun _ _ _ => le_trans) ?_
  intro s s' r hstep
  simp only [counterPartialSpec_step] at hstep
  by_cases hle : s.pos ≤ s.endBound
  · have h1 := (hstep.1 hle).1
    simp only [counterPartialSpec_leadsto]
    omega
  · have h2 := (hstep.2 hle).1
    simp only [counterPartialSpec_leadsto]
    omega

/-- `counterImpl.next` satisfies Section 4.4's initial `counterStepV1` (`main.tex:493-499`). -/
public theorem counter_next_satisfies_stepV1 (s : CounterState) :
    counterStepV1 s (counterImpl.next s).1 (counterImpl.next s).2 := by
  by_cases hle : s.pos ≤ s.endBound
  · refine ⟨fun _ => ?_, ?_⟩ <;> simp [hle]
  · refine ⟨fun h => absurd h hle, ?_⟩
    simp [hle]

/-- `Counter::new(endBound)` satisfies `counterSpec.Valid` (`leadsto(&result, &result)`) whenever
`-1 ≤ endBound` (covering empty range `-1` and all non-negative bounds; `main.tex:456-457, 520`). -/
public theorem counter_new_valid (endBound : ℤ) (hend : -1 ≤ endBound) :
    counterSpec.Valid (CounterState.new endBound) := by
  rw [counterSpec.valid_iff]
  simp only [counterSpec_leadsto, CounterState.new_pos, CounterState.new_endBound,
    CounterState.new_produced]
  exact ⟨trivial, le_refl _, le_refl _, by omega, rfl, fun x hx0 hxlt => by omega⟩

/-- Formalization-note witness (`main.tex:456-457, 520`): without the precondition `-1 ≤ end`,
`Counter::new(-2)` fails `counterSpec.leadsto(&result, &result)` because `0 ≤ -2 + 1` is false. -/
public theorem counter_new_neg_two_not_valid :
    ¬ counterSpec.Valid (CounterState.new (-2)) := by
  rw [counterSpec.valid_iff]
  intro h
  have hle : (0 : ℤ) ≤ (-2 : ℤ) + 1 := h.2.2.2.1
  omega

/-- Formalization-note witness (`main.tex:514-525`): the simplified `counterSpec.step` together
with `Q₂`–`Q₅` does not by itself imply `counterSpec.leadsto` (because `step` omits `end`
preservation), whereas concrete `counterImpl.next` preserves `leadsto` directly. -/
public theorem counter_abridged_step_not_implies_leadsto :
    ∃ s s' : CounterState, ∃ r : Option ℤ,
      counterSpec.Valid s ∧
      counterSpec.SatisfiesObligations s s' r ∧
      ¬ counterSpec.leadsto s s' := by
  let s : CounterState := CounterState.new 2
  let s' : CounterState := ⟨1, 99, [0]⟩
  refine ⟨s, s', some 0, counter_new_valid 2 (by omega), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [counterSpec.obligationQ1_iff]
      intro _
      rfl
    · rw [counterSpec.obligationQ2_iff]
      constructor
      · intro hc
        exfalso
        exact hc (by decide : (0 : ℤ) ≤ 2)
      · intro hnone
        cases hnone
    · rw [counterSpec.obligationQ3_iff]
      intro hc
      exfalso
      exact hc (by decide : (0 : ℤ) ≤ 2)
    · rw [counterSpec.obligationQ4_iff]
      intro _
      exact ⟨0, rfl, rfl⟩
    · rw [counterSpec.obligationQ5_iff]
      intro hc
      exfalso
      exact hc (by decide : (0 : ℤ) ≤ 2)
  · intro hlead
    have hend : (2 : ℤ) = 99 := hlead.1
    omega

/-- `counterSpec.leadsto` is transitive. -/
public theorem counter_leadsto_trans {s₁ s₂ s₃ : CounterState}
    (h₁₂ : counterSpec.leadsto s₁ s₂) (h₂₃ : counterSpec.leadsto s₂ s₃) :
    counterSpec.leadsto s₁ s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, le_trans h₁₂.2.1 h₂₃.2.1, h₂₃.2.2.1, h₂₃.2.2.2.1,
    h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2⟩

/-- Full verification of `Counter` (`main.tex:451-525`): `counterImpl` satisfies `Q₁`–`Q₅`,
preserves `counterSpec.leadsto`, and has transitive right-validating `leadsto`. -/
public theorem counter_validIter : counterSpec.ValidIter counterImpl where
  leadsto_trans := counter_leadsto_trans
  leadsto_valid_right := fun {s₁ s₂} h => by
    rw [counterSpec.valid_iff]
    exact ⟨rfl, le_refl _, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  next_obligations := fun s _ => by
    by_cases hle : s.pos ≤ s.endBound
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [counterSpec.obligationQ1_iff]
        intro _
        simp [hle]
      · rw [counterSpec.obligationQ2_iff]
        simp [hle]
      · rw [counterSpec.obligationQ3_iff]
        intro hc
        exact absurd hle hc
      · rw [counterSpec.obligationQ4_iff]
        intro _
        exact ⟨s.pos, by simp [hle], by simp [hle]⟩
      · rw [counterSpec.obligationQ5_iff]
        intro hc
        exact absurd hle hc
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [counterSpec.obligationQ1_iff]
        intro h
        exact absurd h hle
      · rw [counterSpec.obligationQ2_iff]
        simp [hle]
      · rw [counterSpec.obligationQ3_iff]
        intro _
        simp [hle]
      · rw [counterSpec.obligationQ4_iff]
        intro hnc
        exact absurd hle hnc
      · rw [counterSpec.obligationQ5_iff]
        intro _
        simp [hle]
  next_leadsto := fun s hs => by
    rw [counterSpec.valid_iff] at hs
    rcases hs with ⟨_, _, hpos0, hpos_le, hlen, hget⟩
    by_cases hle : s.pos ≤ s.endBound
    · simp only [counterImpl_next, hle, ↓reduceIte, counterSpec_leadsto]
      refine ⟨trivial, by omega, by omega, by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, hlen]
        omega
      · intro x hx0 hxlt
        by_cases hlt : x < s.pos
        · have hx_lt : x.toNat < s.produced.length := by omega
          rw [List.getElem?_append_left hx_lt]
          exact hget x hx0 hlt
        · have hxeq : x = s.pos := by omega
          subst hxeq
          rw [List.getElem?_append_right (by omega)]
          simp [hlen]
    · simp only [counterImpl_next, hle, ↓reduceIte, counterSpec_leadsto]
      exact ⟨trivial, le_refl _, hpos0, hpos_le, hlen, hget⟩

/-- `Counter` is stationary on completed states. -/
public theorem counter_stationary :
    counterImpl.IsStationaryOnCompleted counterSpec.completed counterSpec.Valid := by
  rw [counterImpl.isStationaryOnCompleted_iff]
  intro s _ hc
  change ¬ (s.pos ≤ s.endBound) at hc
  simp [hc]

/-- `Counter` terminates in at most `(s.endBound + 1 - s.pos).toNat` steps. -/
public def counterTerminationMeasure :
    counterImpl.HasTerminationMeasure counterSpec.completed counterSpec.Valid where
  measure s := (s.endBound + 1 - s.pos).toNat
  decreases := fun s _ hnc => by
    have hle : s.pos ≤ s.endBound := by
      change ¬ ¬ (s.pos ≤ s.endBound) at hnc
      exact not_not.mp hnc
    simp only [counterImpl_next, hle, ↓reduceIte]
    omega

/-- Concrete refutation of Section 6.2's erroneous out-of-band contract
`#[ensures(result.is_some())]` (`main.tex:771-777`) using `Counter::new(-1)`. -/
public theorem counter_refutes_erroneousAlwaysSome :
    ¬ (MethodContract.erroneousAlwaysSome (S := CounterState) (Item := ℤ)).Satisfies
        counterImpl.next := by
  refine erroneousAlwaysSome_refuted_of_completed counter_validIter
    (counter_new_valid (-1) (le_refl _)) ?_
  change ¬ ((0 : ℤ) ≤ -1)
  omega

/-- Section 4.4 client 1 (`main.tex:486-488`): `Counter::new(2).next().is_some()`. -/
public theorem counter_client_nonempty :
    (counterImpl.next (CounterState.new 2)).2.isSome = true := by
  have hv := counter_validIter.next_obligations
    (CounterState.new 2) (counter_new_valid 2 (by omega))
  have hnc : ¬ counterSpec.completed (CounterState.new 2) := by
    change ¬ ¬ ((0 : ℤ) ≤ 2)
    omega
  obtain ⟨v, hr, _⟩ := hv.exists_some_of_not_completed hnc
  rw [hr]
  rfl

/-- Section 4.4 client 2 (`main.tex:505-509`):
`Counter::new(1)` yields `some 0`, `some 1`, `none`. -/
public theorem counter_client_exact :
    (counterImpl.stepN 3 (CounterState.new 1)).2 = [some 0, some 1, none] := by
  rfl

/-- Section 4.4 looping client (`main.tex:532-538`), proved purely from `counterSpec.ValidIter`:
starting from `Counter::new(90)`, reading `val_pre`, performing `n < 80` additional `next` calls
in a loop (each returning `some`), and then calling `next` once more yields `some val_post` with
`val_pre < val_post`. -/
public theorem counter_client_loop {impl : IterImpl CounterState ℤ}
    (hv : counterSpec.ValidIter impl) (n : ℕ) (hn : n < 80) :
    let p1 := impl.next (CounterState.new 90)
    let pLoop := impl.stepN n p1.1
    let pFinal := impl.next pLoop.1
    ∃ val_pre val_post : ℤ,
      p1.2 = some val_pre ∧
      (∀ r ∈ pLoop.2, r.isSome = true) ∧
      pFinal.2 = some val_post ∧
      val_pre < val_post := by
  intro p1 pLoop pFinal
  have hv0 : counterSpec.Valid (CounterState.new 90) := counter_new_valid 90 (by omega)
  have hob1 := hv.next_obligations (CounterState.new 90) hv0
  have hlead01 : counterSpec.leadsto (CounterState.new 90) p1.1 :=
    hv.next_leadsto (CounterState.new 90) hv0
  have hv1 : counterSpec.Valid p1.1 := hv.leadsto_valid_right hlead01
  have hnc0 : ¬ counterSpec.completed (CounterState.new 90) := by
    change ¬ ¬ ((0 : ℤ) ≤ 90)
    omega
  obtain ⟨val_pre, hr1, hprod1⟩ := hob1.exists_some_of_not_completed hnc0
  have hpos1 : p1.1.pos = 1 :=
    ((counterSpec.obligationQ1_iff _ _ _).mp hob1.q1) (by decide : (0 : ℤ) ≤ 90)
  have hval_pre_eq : val_pre = 0 := by
    have hget0 : p1.1.produced[0]? = some 0 := hlead01.2.2.2.2.2 0 (le_refl _) (by omega)
    have hp1 : p1.1.produced = [val_pre] := by simpa using hprod1
    rw [hp1] at hget0
    simpa using hget0
  -- Loop invariant: after `k ≤ n` calls from `p1.1`, `pos = k + 1`, `endBound = 90`, `Valid`,
  -- and every yielded item is `some`.
  have hloop : ∀ k : ℕ, k ≤ n →
      let q := impl.stepN k p1.1
      counterSpec.Valid q.1 ∧ q.1.endBound = 90 ∧ q.1.pos = (k : ℤ) + 1 ∧
      ∀ r ∈ q.2, r.isSome = true := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hv1, hlead01.1.symm, hpos1, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hvk, hendk, hposk, hmemk⟩
      have hsplit := impl.stepN_add k 1 p1.1
      have hnc_k : ¬ counterSpec.completed (impl.stepN k p1.1).1 := by
        change ¬ ¬ ((impl.stepN k p1.1).1.pos ≤ (impl.stepN k p1.1).1.endBound)
        omega
      have hob_k := hv.next_obligations (impl.stepN k p1.1).1 hvk
      have hlead_k := hv.next_leadsto (impl.stepN k p1.1).1 hvk
      obtain ⟨v_k, hr_k, _⟩ := hob_k.exists_some_of_not_completed hnc_k
      have hpos_next : (impl.next (impl.stepN k p1.1).1).1.pos = (k : ℤ) + 2 := by
        have hstep := ((counterSpec.obligationQ1_iff _ _ _).mp hob_k.q1) (by omega)
        omega
      have hend_next : (impl.next (impl.stepN k p1.1).1).1.endBound = 90 :=
        hlead_k.1.symm.trans hendk
      have hstep1 : (impl.stepN (k + 1) p1.1).1 = (impl.next (impl.stepN k p1.1).1).1 := by
        have h := congrArg Prod.fst hsplit
        simpa [IterImpl.stepN_succ, IterImpl.stepN_zero] using h
      have hstep2 : (impl.stepN (k + 1) p1.1).2 =
          (impl.stepN k p1.1).2 ++ [(impl.next (impl.stepN k p1.1).1).2] := by
        have h := congrArg Prod.snd hsplit
        simpa [IterImpl.stepN_succ, IterImpl.stepN_zero] using h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep1]
        exact hv.leadsto_valid_right hlead_k
      · rw [hstep1]
        exact hend_next
      · rw [hstep1, hpos_next]
        push_cast
        omega
      · intro r hr
        rw [hstep2] at hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hmemk r h1
        · rcases List.mem_singleton.mp h2 with rfl
          rw [hr_k]
          rfl
  rcases hloop n (le_refl _) with ⟨hvLoop, hendLoop, hposLoop, hmemLoop⟩
  change counterSpec.Valid pLoop.1 at hvLoop
  change pLoop.1.endBound = 90 at hendLoop
  change pLoop.1.pos = (n : ℤ) + 1 at hposLoop
  change ∀ r ∈ pLoop.2, r.isSome = true at hmemLoop
  have hncLoop : ¬ counterSpec.completed pLoop.1 := by
    change ¬ ¬ (pLoop.1.pos ≤ pLoop.1.endBound)
    omega
  have hobFinal := hv.next_obligations pLoop.1 hvLoop
  have hleadFinal := hv.next_leadsto pLoop.1 hvLoop
  obtain ⟨val_post, hrFinal, hprodFinal⟩ := hobFinal.exists_some_of_not_completed hncLoop
  have hposFinal : (impl.next pLoop.1).1.pos = pLoop.1.pos + 1 :=
    ((counterSpec.obligationQ1_iff _ _ _).mp hobFinal.q1) (by omega)
  have hval_post_eq : val_post = pLoop.1.pos := by
    have hget : (impl.next pLoop.1).1.produced[pLoop.1.pos.toNat]? = some pLoop.1.pos :=
      hleadFinal.2.2.2.2.2 pLoop.1.pos (by omega) (by omega)
    have hlenLoop : pLoop.1.produced.length = pLoop.1.pos.toNat :=
      ((counterSpec.valid_iff _).mp hvLoop).2.2.2.2.1
    have hpFinal : (impl.next pLoop.1).1.produced = pLoop.1.produced ++ [val_post] := hprodFinal
    rw [hpFinal, List.getElem?_append_right (by omega)] at hget
    simpa [hlenLoop] using hget
  refine ⟨val_pre, val_post, hr1, hmemLoop, hrFinal, by omega⟩

/-! ### The `VecIntoIter` Iterator (Section 5.3 `line 730`, Table 1 `vec_intoiter`) -/

/-- Snapshot state of `Vec::into_iter` over a mathematical sequence `data : List α`
(`main.tex:730`, Table 1 `vec_intoiter`). -/
@[ext]
public structure VecIterState (α : Type u) where
  /-- Underlying vector elements. -/
  data : List α
  /-- Current index in `data`. -/
  pos : ℕ
  /-- Ghost sequence of elements yielded so far. -/
  produced : List α

namespace VecIterState

/-- Initial state of `vec.into_iter()` at position `0`. -/
@[expose, simps]
public def new {α : Type u} (data : List α) : VecIterState α where
  data := data
  pos := 0
  produced := []

end VecIterState

/-- Operational `next` implementation for `VecIntoIter`. -/
@[expose, simps]
public def vecIterImpl (α : Type u) : IterImpl (VecIterState α) α where
  next s :=
    if h : s.pos < s.data.length then
      (⟨s.data, s.pos + 1, s.produced ++ [s.data[s.pos]]⟩, some s.data[s.pos])
    else
      (s, none)

/-- Specification of `VecIntoIter` (`produced`, `completed`, `step`, `leadsto`). -/
@[expose, simps]
public def vecIterSpec (α : Type u) : IteratorSpec (VecIterState α) α where
  produced s := s.produced
  completed s := s.data.length ≤ s.pos
  step i_p i_c r :=
    i_p.data = i_c.data ∧
    (∀ h : i_p.pos < i_p.data.length, i_c.pos = i_p.pos + 1 ∧ r = some i_p.data[i_p.pos]) ∧
    (i_p.data.length ≤ i_p.pos → i_c = i_p ∧ r = none)
  leadsto i_p i_c :=
    i_p.data = i_c.data ∧
    i_p.pos ≤ i_c.pos ∧
    i_c.pos ≤ i_c.data.length ∧
    i_c.produced = i_c.data.take i_c.pos

/-- `VecIterState.new data` satisfies `vecIterSpec.Valid`. -/
public theorem vecIter_new_valid {α : Type u} (data : List α) :
    (vecIterSpec α).Valid (VecIterState.new data) := by
  rw [(vecIterSpec α).valid_iff]
  exact ⟨rfl, le_refl _, Nat.zero_le _, rfl⟩

/-- `vecIterSpec.leadsto` is transitive. -/
public theorem vecIter_leadsto_trans {α : Type u} {s₁ s₂ s₃ : VecIterState α}
    (h₁₂ : (vecIterSpec α).leadsto s₁ s₂) (h₂₃ : (vecIterSpec α).leadsto s₂ s₃) :
    (vecIterSpec α).leadsto s₁ s₃ :=
  ⟨h₁₂.1.trans h₂₃.1, le_trans h₁₂.2.1 h₂₃.2.1, h₂₃.2.2.1, h₂₃.2.2.2⟩

/-- Full verification of `VecIntoIter`. -/
public theorem vecIter_validIter (α : Type u) :
    (vecIterSpec α).ValidIter (vecIterImpl α) where
  leadsto_trans := vecIter_leadsto_trans
  leadsto_valid_right := fun {s₁ s₂} h => by
    rw [(vecIterSpec α).valid_iff]
    exact ⟨rfl, le_refl _, h.2.2.1, h.2.2.2⟩
  next_obligations := fun s _ => by
    by_cases h : s.pos < s.data.length
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(vecIterSpec α).obligationQ1_iff]
        simp [h, Nat.not_le.mpr h]
      · rw [(vecIterSpec α).obligationQ2_iff]
        simp [h, Nat.not_le.mpr h]
      · rw [(vecIterSpec α).obligationQ3_iff]
        intro hc
        exact absurd hc (Nat.not_le.mpr h)
      · rw [(vecIterSpec α).obligationQ4_iff]
        intro _
        exact ⟨s.data[s.pos], by simp [h], by simp [h]⟩
      · rw [(vecIterSpec α).obligationQ5_iff]
        intro hc
        exact absurd hc (Nat.not_le.mpr h)
    · have hge : s.data.length ≤ s.pos := Nat.le_of_not_lt h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(vecIterSpec α).obligationQ1_iff]
        simp [h]
      · rw [(vecIterSpec α).obligationQ2_iff]
        simp [h, hge]
      · rw [(vecIterSpec α).obligationQ3_iff]
        intro _
        simp [h]
      · rw [(vecIterSpec α).obligationQ4_iff]
        intro hnc
        exact absurd hge hnc
      · rw [(vecIterSpec α).obligationQ5_iff]
        intro hc
        simpa [h] using hc
  next_leadsto := fun s hs => by
    rw [(vecIterSpec α).valid_iff] at hs
    rcases hs with ⟨_, _, hpos_le, hprod⟩
    by_cases h : s.pos < s.data.length
    · simp only [vecIterImpl_next, h, ↓reduceDIte, vecIterSpec_leadsto]
      refine ⟨trivial, Nat.le_succ _, by omega, ?_⟩
      rw [hprod, List.take_succ_eq_append_getElem h]
    · simp only [vecIterImpl_next, h, ↓reduceDIte, vecIterSpec_leadsto]
      exact ⟨trivial, le_refl _, hpos_le, hprod⟩

/-- `VecIntoIter` is stationary on completed states. -/
public theorem vecIter_stationary (α : Type u) :
    (vecIterImpl α).IsStationaryOnCompleted (vecIterSpec α).completed (vecIterSpec α).Valid := by
  rw [(vecIterImpl α).isStationaryOnCompleted_iff]
  intro s _ hc
  have hnot : ¬ s.pos < s.data.length := Nat.not_lt.mpr hc
  simp [hnot]

/-- Termination measure `data.length - pos` for `VecIntoIter`. -/
@[expose]
public def vecIterTerminationMeasure (α : Type u) :
    (vecIterImpl α).HasTerminationMeasure (vecIterSpec α).completed (vecIterSpec α).Valid where
  measure s := s.data.length - s.pos
  decreases := fun s _ hnc => by
    have hlt : s.pos < s.data.length := Nat.lt_of_not_ge hnc
    simp only [vecIterImpl_next, hlt, ↓reduceDIte]
    omega

/-- Formula for `vecIterTerminationMeasure.measure`. -/
@[simp]
public theorem vecIterTerminationMeasure_measure (α : Type u) (s : VecIterState α) :
    (vecIterTerminationMeasure α).measure s = s.data.length - s.pos :=
  rfl

/-- Draining `VecIterState.new data` for `data.length` steps reaches completion with
`produced = data`. -/
public theorem vecIter_drain_produced {α : Type u} (data : List α) :
    let s_fin := ((vecIterImpl α).stepN data.length (VecIterState.new data)).1
    (vecIterSpec α).completed s_fin ∧ s_fin.produced = data := by
  intro s_fin
  have hcomp : (vecIterSpec α).completed s_fin := by
    have h := stepN_reaches_completed (vecIter_validIter α) (vecIterTerminationMeasure α)
      (vecIter_new_valid data)
    simpa [vecIterTerminationMeasure] using h
  have hvalid : (vecIterSpec α).Valid s_fin :=
    (soundness_valid_stepN (vecIter_validIter α) (vecIter_new_valid data) data.length).1
  have hlead : (vecIterSpec α).leadsto (VecIterState.new data) s_fin :=
    (soundness_valid_stepN (vecIter_validIter α) (vecIter_new_valid data) data.length).2.1
  have hdata : s_fin.data = data := hlead.1.symm
  have hpos_le : s_fin.pos ≤ s_fin.data.length := ((vecIterSpec α).valid_iff _).mp hvalid |>.2.2.1
  have hpos_eq : s_fin.pos = data.length := by
    change s_fin.data.length ≤ s_fin.pos at hcomp
    rw [hdata] at hcomp hpos_le
    omega
  have hprod : s_fin.produced = s_fin.data.take s_fin.pos :=
    ((vecIterSpec α).valid_iff _).mp hvalid |>.2.2.2
  refine ⟨hcomp, ?_⟩
  rw [hprod, hdata, hpos_eq, List.take_length]

/-! ### The `OptionIntoIter` Iterator (Table 1 `option_intoiter`) -/

/-- Snapshot state of `Option::into_iter` yielding zero or one element (Table 1). -/
@[ext]
public structure OptionIterState (α : Type u) where
  /-- Remaining optional element. -/
  remaining : Option α
  /-- Ghost sequence of yielded elements (`[]` or `[v]`). -/
  produced : List α

namespace OptionIterState

/-- Initial state of `opt.into_iter()`. -/
@[expose, simps]
public def new {α : Type u} (opt : Option α) : OptionIterState α where
  remaining := opt
  produced := []

end OptionIterState

/-- Operational `next` implementation for `OptionIntoIter`. -/
@[expose, simps]
public def optionIterImpl (α : Type u) : IterImpl (OptionIterState α) α where
  next s :=
    match s.remaining with
    | some v => (⟨none, s.produced ++ [v]⟩, some v)
    | none => (s, none)

/-- Specification of `OptionIntoIter`. -/
@[expose, simps]
public def optionIterSpec (α : Type u) : IteratorSpec (OptionIterState α) α where
  produced s := s.produced
  completed s := s.remaining = none
  step i_p i_c r :=
    match i_p.remaining with
    | some v => i_c.remaining = none ∧ r = some v
    | none => i_c = i_p ∧ r = none
  leadsto i_p i_c :=
    i_p.produced <+: i_c.produced ∧
    i_p.produced ++ i_p.remaining.toList = i_c.produced ++ i_c.remaining.toList

/-- `OptionIterState.new opt` is valid. -/
public theorem optionIter_new_valid {α : Type u} (opt : Option α) :
    (optionIterSpec α).Valid (OptionIterState.new opt) := by
  rw [(optionIterSpec α).valid_iff]
  exact ⟨List.prefix_refl _, rfl⟩

/-- Full verification of `OptionIntoIter`. -/
public theorem optionIter_validIter (α : Type u) :
    (optionIterSpec α).ValidIter (optionIterImpl α) where
  leadsto_trans := fun {s₁ s₂ s₃} h₁₂ h₂₃ =>
    ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  leadsto_valid_right := fun {s₁ s₂} _ => by
    rw [(optionIterSpec α).valid_iff]
    exact ⟨List.prefix_refl _, rfl⟩
  next_obligations := fun s _ => by
    cases hr : s.remaining with
    | none =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(optionIterSpec α).obligationQ1_iff]
        simp [hr]
      · rw [(optionIterSpec α).obligationQ2_iff]
        simp [hr]
      · rw [(optionIterSpec α).obligationQ3_iff]
        intro _
        simp [hr]
      · rw [(optionIterSpec α).obligationQ4_iff]
        intro hnc
        exact absurd hr hnc
      · rw [(optionIterSpec α).obligationQ5_iff]
        intro _
        simp [hr]
    | some v =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(optionIterSpec α).obligationQ1_iff]
        simp [hr]
      · rw [(optionIterSpec α).obligationQ2_iff]
        simp [hr]
      · rw [(optionIterSpec α).obligationQ3_iff]
        intro hc
        simp only [optionIterSpec_completed, hr] at hc
        cases hc
      · rw [(optionIterSpec α).obligationQ4_iff]
        intro _
        exact ⟨v, by simp [hr], by simp [hr]⟩
      · rw [(optionIterSpec α).obligationQ5_iff]
        intro hc
        simp only [optionIterSpec_completed, hr] at hc
        cases hc
  next_leadsto := fun s _ => by
    cases hr : s.remaining with
    | none =>
      simp [hr]
    | some v =>
      simp only [optionIterImpl_next, hr, optionIterSpec_leadsto]
      exact ⟨⟨[v], rfl⟩, by simp⟩

/-- `OptionIntoIter` is stationary on completed states. -/
public theorem optionIter_stationary (α : Type u) :
    (optionIterImpl α).IsStationaryOnCompleted
      (optionIterSpec α).completed (optionIterSpec α).Valid := by
  rw [(optionIterImpl α).isStationaryOnCompleted_iff]
  intro s _ hc
  simp only [optionIterSpec_completed] at hc
  simp [hc]

/-! ### The Generic `Double<I>` Iterator Adapter (Section 5.1, `main.tex:558-596`) -/

/-- State of the `Double<I>` adapter wrapping any integer iterator `I` (`main.tex:558-560`). -/
@[ext]
public structure DoubleState (State : Type u) where
  /-- Wrapped predecessor iterator state `prev_iter`. -/
  prevIter : State
  /-- Ghost sequence of doubled elements yielded so far. -/
  produced : List ℤ

namespace DoubleState

/-- Constructor `Double::new(prev_iter)` (`main.tex:588`). -/
@[expose, simps]
public def new {State : Type u} (prevIter : State) : DoubleState State where
  prevIter := prevIter
  produced := []

end DoubleState

/-- Operational `next` implementation for `Double<I>` (`main.tex:563-565`). -/
@[expose, simps]
public def doubleImpl {State : Type u} (prev : IterImpl State ℤ) :
    IterImpl (DoubleState State) ℤ where
  next d :=
    let p := prev.next d.prevIter
    match p.2 with
    | some v => (⟨p.1, d.produced ++ [v * 2]⟩, some (v * 2))
    | none => (⟨p.1, d.produced⟩, none)

/-- The abridged `leadsto` predicate written in Section 5.1 (`main.tex:574-578`). -/
public def doubleAbridgedLeadsto {State : Type u} (prevSpec : IteratorSpec State ℤ)
    (_d_p d_c : DoubleState State) : Prop :=
  ∃ hlen : d_c.produced.length = (prevSpec.produced d_c.prevIter).length,
    ∀ (idx : ℕ) (h : idx < d_c.produced.length),
      d_c.produced[idx] = (prevSpec.produced d_c.prevIter)[idx]'(hlen ▸ h) * 2

/-- Characterisation of `doubleAbridgedLeadsto` as `d_c.produced = (prev.produced).map (· * 2)`. -/
public theorem doubleAbridgedLeadsto_iff_map {State : Type u} (prevSpec : IteratorSpec State ℤ)
    (d_p d_c : DoubleState State) :
    doubleAbridgedLeadsto prevSpec d_p d_c ↔
      d_c.produced = (prevSpec.produced d_c.prevIter).map (· * 2) := by
  constructor
  · rintro ⟨hlen, hget⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    simp [hget i hi]
  · intro heq
    refine ⟨by simp [heq], fun i hi => ?_⟩
    simp [heq]

/-- Full compositional specification of `Double<I>` (`main.tex:571-581`), combining
`prevSpec.leadsto` with Section 5.1's `doubleAbridgedLeadsto`. -/
@[expose, simps]
public def doubleSpec {State : Type u} (prevSpec : IteratorSpec State ℤ) :
    IteratorSpec (DoubleState State) ℤ where
  produced d := d.produced
  completed d := prevSpec.completed d.prevIter
  step d_p d_c r :=
    (∃ v, prevSpec.step d_p.prevIter d_c.prevIter (some v) ∧ r = some (v * 2)) ∨
    (prevSpec.step d_p.prevIter d_c.prevIter none ∧ r = none)
  leadsto d_p d_c :=
    prevSpec.leadsto d_p.prevIter d_c.prevIter ∧ doubleAbridgedLeadsto prevSpec d_p d_c

/-- `DoubleState.new s` is valid whenever `s` is a valid predecessor state with empty `produced`. -/
public theorem double_new_valid {State : Type u} {prevSpec : IteratorSpec State ℤ} {s : State}
    (hs : prevSpec.Valid s) (hprod : prevSpec.produced s = []) :
    (doubleSpec prevSpec).Valid (DoubleState.new s) := by
  rw [(doubleSpec prevSpec).valid_iff]
  refine ⟨(prevSpec.valid_iff s).mp hs, ?_⟩
  rw [doubleAbridgedLeadsto_iff_map]
  simp [hprod]

/-- Compositional verification of `Double<I>` (`main.tex:558-596`): for ANY verified predecessor
iterator `prevSpec.ValidIter prev`, `Double` is a verified iterator without inspecting the
predecessor's implementation. -/
public theorem double_validIter {State : Type u} {prev : IterImpl State ℤ}
    {prevSpec : IteratorSpec State ℤ} (hv : prevSpec.ValidIter prev) :
    (doubleSpec prevSpec).ValidIter (doubleImpl prev) where
  leadsto_trans := fun {d₁ d₂ d₃} h₁₂ h₂₃ =>
    ⟨hv.leadsto_trans h₁₂.1 h₂₃.1, h₂₃.2⟩
  leadsto_valid_right := fun {d₁ d₂} h => by
    rw [(doubleSpec prevSpec).valid_iff]
    exact ⟨(prevSpec.valid_iff _).mp (hv.leadsto_valid_right h.1), h.2⟩
  next_obligations := fun d hd => by
    rw [(doubleSpec prevSpec).valid_iff] at hd
    have hprev : prevSpec.Valid d.prevIter := (prevSpec.valid_iff _).mpr hd.1
    have hob := hv.next_obligations d.prevIter hprev
    cases hr : (prev.next d.prevIter).2 with
    | none =>
      have hcomp : prevSpec.completed d.prevIter := by
        have h := hob
        rw [hr] at h
        exact h.completed_of_none
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(doubleSpec prevSpec).obligationQ1_iff]
        right
        refine ⟨?_, by simp [hr]⟩
        have h1 := (prevSpec.obligationQ1_iff _ _ _).mp hob.q1
        simpa [hr] using h1
      · rw [(doubleSpec prevSpec).obligationQ2_iff]
        simp [hr, hcomp]
      · rw [(doubleSpec prevSpec).obligationQ3_iff]
        intro _
        simp [hr]
      · rw [(doubleSpec prevSpec).obligationQ4_iff]
        intro hnc
        exact absurd hcomp hnc
      · rw [(doubleSpec prevSpec).obligationQ5_iff]
        intro hc
        have h5 := (prevSpec.obligationQ5_iff _ _).mp hob.q5 hc
        simpa [hr] using h5
    | some v =>
      have hnc : ¬ prevSpec.completed d.prevIter := by
        have h := hob
        rw [hr] at h
        exact h.not_completed_of_some
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(doubleSpec prevSpec).obligationQ1_iff]
        left
        refine ⟨v, ?_, by simp [hr]⟩
        have h1 := (prevSpec.obligationQ1_iff _ _ _).mp hob.q1
        simpa [hr] using h1
      · rw [(doubleSpec prevSpec).obligationQ2_iff]
        simp [hr, hnc]
      · rw [(doubleSpec prevSpec).obligationQ3_iff]
        intro hc
        exact absurd hc hnc
      · rw [(doubleSpec prevSpec).obligationQ4_iff]
        intro _
        exact ⟨v * 2, by simp [hr], by simp [hr]⟩
      · rw [(doubleSpec prevSpec).obligationQ5_iff]
        intro hc
        exact absurd hc hnc
  next_leadsto := fun d hd => by
    rw [(doubleSpec prevSpec).valid_iff] at hd
    have hprev : prevSpec.Valid d.prevIter := (prevSpec.valid_iff _).mpr hd.1
    have hob := hv.next_obligations d.prevIter hprev
    have hlead := hv.next_leadsto d.prevIter hprev
    have hmap : d.produced = (prevSpec.produced d.prevIter).map (· * 2) :=
      (doubleAbridgedLeadsto_iff_map prevSpec d d).mp hd.2
    have hprod_step := hob.produced_eq_append_toList
    cases hr : (prev.next d.prevIter).2 with
    | none =>
      simp only [doubleImpl_next, hr, doubleSpec_leadsto]
      refine ⟨hlead, (doubleAbridgedLeadsto_iff_map prevSpec _ _).mpr ?_⟩
      simp [hprod_step, hr, hmap]
    | some v =>
      simp only [doubleImpl_next, hr, doubleSpec_leadsto]
      refine ⟨hlead, (doubleAbridgedLeadsto_iff_map prevSpec _ _).mpr ?_⟩
      simp [hprod_step, hr, hmap]

/-- `Double` preserves completion stationarity. -/
public theorem double_stationary {State : Type u} {prev : IterImpl State ℤ}
    {prevSpec : IteratorSpec State ℤ} (hv : prevSpec.ValidIter prev)
    (hstat : prev.IsStationaryOnCompleted prevSpec.completed prevSpec.Valid) :
    (doubleImpl prev).IsStationaryOnCompleted
      (doubleSpec prevSpec).completed (doubleSpec prevSpec).Valid := by
  rw [(doubleImpl prev).isStationaryOnCompleted_iff]
  intro d hd hc
  rw [(doubleSpec prevSpec).valid_iff] at hd
  have hprev : prevSpec.Valid d.prevIter := (prevSpec.valid_iff _).mpr hd.1
  have hr : (prev.next d.prevIter).2 = none :=
    (hv.next_obligations d.prevIter hprev).result_none_of_completed hc
  have hfst : (prev.next d.prevIter).1 = d.prevIter := hstat.next_fst hprev hc
  simp only [doubleImpl_next, hr, hfst]

/-- Section 5.1 client (`main.tex:587-593`): `Double::new(Counter::new(2))` yields
`some 0`, `some 2`, `some 4`, and then `none`. -/
public theorem double_counter_client :
    ((doubleImpl counterImpl).stepN 4 (DoubleState.new (CounterState.new 2))).2 =
      [some 0, some 2, some 4, none] := by
  rfl

/-- Compositional produced-sequence identity for `Double` over any valid iterator after `n` steps:
`produced` equals `(prev.produced).map (· * 2)`. -/
public theorem double_stepN_produced_eq_map {State : Type u} {prev : IterImpl State ℤ}
    {prevSpec : IteratorSpec State ℤ} (hv : prevSpec.ValidIter prev)
    {s₀ : State} (hs₀ : prevSpec.Valid s₀) (hprod₀ : prevSpec.produced s₀ = []) (n : ℕ) :
    let dₙ := ((doubleImpl prev).stepN n (DoubleState.new s₀)).1
    dₙ.produced = (prevSpec.produced dₙ.prevIter).map (· * 2) := by
  intro dₙ
  have hlead := (soundness_valid_stepN (double_validIter hv) (double_new_valid hs₀ hprod₀) n).2.1
  exact (doubleAbridgedLeadsto_iff_map prevSpec _ _).mp hlead.2

end Papers.arxiv_2210_09857
