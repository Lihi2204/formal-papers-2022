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

public import CslibFrontier.DataStructure.StateTransition.Hoare
public import Papers.arxiv_2210_09857.Defs

import Mathlib.Data.List.Basic

/-!
# Soundness of the Iterator Specification Methodology and Type-Dependent Contracts

This module proves the core soundness theorems for the specification and verification methodology
of:

* Aurea Bílá, Jonas Hansen, Peter Müller, Alexander J. Summers,
  *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*, `arXiv:2210.09857`
  (`main.tex`, Sections 3.2–3.3, 4.3, 6.2, and 7).

## Main results

* `obligationQ4_iff_prefix`: equivalence between Section 3.3's append formulation of `Q₄`
  (`main.tex:290`) and Section 4.3 / 6.2's prefix-length-last formulation (`main.tex:432-436, 790`).
* `soundness_global_mtr` and `soundness_global_canReach`: global soundness for multi-step iterator
  executions (`Cslib.LTS.MTr` / `Cslib.LTS.CanReach`) when `leadsto` includes the reflexive,
  transitive closure of `step` (`main.tex:280, 812`).
* `soundness_valid_mtr`, `soundness_valid_chain`, and `soundness_valid_relatesInSteps`: valid-state
  inductive soundness proving `leadsto` holds between *any* earlier and later states along an
  execution trace (`List.IsChainFromTo` and `Relation.RelatesInSteps`), together with `produced`
  accumulation, prefix monotonicity, and fused completion.
* `soundness_with_mutators`: Section 7 generalization (`main.tex:814`) to iterators with additional
  mutating methods maintaining `leadsto` as a two-state invariant.
* `hoare_next_valid`, `hoare_repeat_leadsto`, and `drain_reaches_completed`: compositional Hoare
  verification rules on `Cslib.DataStructure.StateTransitionSpec.Hoare` (Section 3.2 `line 275`).
* `closure_chain_histInv` and `closure_chain_stateInv`: history-invariant soundness over closure
  call chains via `List.IsChainFromTo.reflTransGen`.
* `MethodContract.Refines.satisfies_base`, `globalIteratorSpecContract_refines_trivial`, and
  `erroneousAlwaysSome_refuted_of_completed`: behavioural-subtyping soundness for Section 6.2
  type-dependent out-of-band contracts (`main.tex:767-806`).
-/

public section

namespace Papers.arxiv_2210_09857

universe u v w

/-! ### Proof-Obligation Equivalences and Single-Step Consequences (Sections 3.3, 4.3) -/

section Obligations

variable {State : Type u} {Item : Type v} {spec : IteratorSpec State Item}

/-- Equivalence between Section 3.3's append formulation of `Q₄` (`main.tex:290`) and Section 4.3
/ 6.2's prefix-length-last formulation (`main.tex:432-436, 790-794`). -/
public theorem obligationQ4_iff_prefix (spec : IteratorSpec State Item)
    (s s' : State) (r : Option Item) :
    spec.ObligationQ4 s s' r ↔ spec.ObligationQ4Prefix s s' r := by
  rw [spec.obligationQ4_iff, spec.obligationQ4Prefix_iff]
  refine imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hr, hp⟩
    have hne : spec.produced s' ≠ [] := by
      rw [hp]
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil v [])
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [hp, List.getLast_append_singleton, hr]
    · simp [hp]
    · exact ⟨[v], hp.symm⟩
  · rintro ⟨hne, hr, hlen, ⟨t, ht⟩⟩
    have htlen : t.length = 1 := by
      have h1 : (spec.produced s).length + t.length = (spec.produced s).length + 1 := by
        rw [← List.length_append, ht, hlen]
      omega
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp htlen
    refine ⟨v, ?_, ht.symm⟩
    have hlast : (spec.produced s').getLast hne = v := by
      simp [← ht]
    rw [hr, hlast]

/-- Under `Q₂`, `Q₃`, and `Q₄`, each transition appends `r.toList` to `produced`. -/
public theorem IteratorSpec.SatisfiesObligations.produced_eq_append_toList
    {s s' : State} {r : Option Item} (h : spec.SatisfiesObligations s s' r) :
    spec.produced s' = spec.produced s ++ r.toList := by
  classical
  by_cases hc : spec.completed s
  · have hr : r = none := (spec.obligationQ2_iff s r).mp h.q2 |>.mp hc
    have hp : spec.produced s' = spec.produced s := (spec.obligationQ3_iff s s').mp h.q3 hc
    simp [hr, hp]
  · obtain ⟨v, hr, hp⟩ := (spec.obligationQ4_iff s s' r).mp h.q4 hc
    simp [hr, hp]

/-- Under `Q₂`–`Q₄`, `produced` grows monotonically with respect to list prefix (`<+:`). -/
public theorem IteratorSpec.SatisfiesObligations.produced_prefix
    {s s' : State} {r : Option Item} (h : spec.SatisfiesObligations s s' r) :
    spec.produced s <+: spec.produced s' :=
  ⟨r.toList, h.produced_eq_append_toList.symm⟩

/-- Under `Q₂`, calling `next` in a completed state returns `none`. -/
public theorem IteratorSpec.SatisfiesObligations.result_none_of_completed
    {s s' : State} {r : Option Item} (h : spec.SatisfiesObligations s s' r)
    (hc : spec.completed s) :
    r = none :=
  ((spec.obligationQ2_iff s r).mp h.q2).mp hc

/-- Under `Q₂` and `Q₄`, calling `next` in a non-completed state returns `some v` and appends `v`
to `produced`. -/
public theorem IteratorSpec.SatisfiesObligations.exists_some_of_not_completed
    {s s' : State} {r : Option Item} (h : spec.SatisfiesObligations s s' r)
    (hnc : ¬ spec.completed s) :
    ∃ v, r = some v ∧ spec.produced s' = spec.produced s ++ [v] :=
  (spec.obligationQ4_iff s s' r).mp h.q4 hnc

/-- Under `Q₂`, receiving `some v` guarantees the prestate was not completed. -/
public theorem IteratorSpec.SatisfiesObligations.not_completed_of_some
    {s s' : State} {v : Item} (h : spec.SatisfiesObligations s s' (some v)) :
    ¬ spec.completed s := by
  intro hc
  have hnone := h.result_none_of_completed hc
  cases hnone

/-- Under `Q₂`, receiving `none` guarantees the prestate was completed. -/
public theorem IteratorSpec.SatisfiesObligations.completed_of_none
    {s s' : State} (h : spec.SatisfiesObligations s s' none) :
    spec.completed s :=
  ((spec.obligationQ2_iff s none).mp h.q2).mpr rfl

end Obligations

/-! ### Global Soundness of the Methodology (Sections 3.2–3.3, 7) -/

section GlobalSoundness

variable {State : Type u} {Item : Type v}

private theorem reduceOption_nil : ([] : List (Option Item)).reduceOption = [] := rfl

private theorem reduceOption_cons (r : Option Item) (rs : List (Option Item)) :
    (r :: rs).reduceOption = r.toList ++ rs.reduceOption := by
  cases r <;> rfl

/-- Section 7 global soundness (`main.tex:280, 812`): if `leadsto` includes the reflexive,
transitive closure of `step` and `next` satisfies `Q₁`–`Q₅` at every state, then every multi-step
execution `impl.toLTS.MTr s₀ rs sₙ` preserves `leadsto`, accumulates `produced` as
`produced s₀ ++ rs.reduceOption`, maintains prefix monotonicity, and enforces fused completion. -/
public theorem soundness_global_mtr (impl : IterImpl State Item) (spec : IteratorSpec State Item)
    (hwf : spec.LeadsToWellFormed)
    (hnext : ∀ s, spec.SatisfiesObligations s (impl.next s).1 (impl.next s).2)
    {s₀ sₙ : State} {rs : List (Option Item)}
    (hmtr : impl.toLTS.MTr s₀ rs sₙ) :
    Relation.ReflTransGen spec.stepRel s₀ sₙ ∧
    spec.leadsto s₀ sₙ ∧
    spec.produced sₙ = spec.produced s₀ ++ rs.reduceOption ∧
    spec.produced s₀ <+: spec.produced sₙ ∧
    (spec.completed s₀ →
      spec.completed sₙ ∧ spec.produced sₙ = spec.produced s₀ ∧ ∀ r ∈ rs, r = none) := by
  induction hmtr with
  | @refl s =>
    refine ⟨Relation.ReflTransGen.refl,
      (spec.leadsToWellFormed_iff.mp hwf) s s Relation.ReflTransGen.refl,
      by simp [reduceOption_nil], List.prefix_refl _, fun hc => ⟨hc, rfl, by simp⟩⟩
  | @stepL s₁ r s₂ rs' s₃ htr _ ih =>
    change impl.next s₁ = (s₂, r) at htr
    have hob : spec.SatisfiesObligations s₁ s₂ r := by
      have h := hnext s₁
      simpa [htr] using h
    rcases ih with ⟨hrt23, _, hprod23, hpref23, hcomp23⟩
    have hstep12 : spec.stepRel s₁ s₂ :=
      (spec.stepRel_iff s₁ s₂).mpr ⟨r, (spec.obligationQ1_iff s₁ s₂ r).mp hob.q1⟩
    have hrt13 : Relation.ReflTransGen spec.stepRel s₁ s₃ :=
      Relation.ReflTransGen.head hstep12 hrt23
    have hlead13 : spec.leadsto s₁ s₃ := (spec.leadsToWellFormed_iff.mp hwf) s₁ s₃ hrt13
    have hprod12 : spec.produced s₂ = spec.produced s₁ ++ r.toList :=
      hob.produced_eq_append_toList
    have hprod13 : spec.produced s₃ = spec.produced s₁ ++ (r :: rs').reduceOption := by
      rw [hprod23, hprod12, reduceOption_cons, List.append_assoc]
    have hpref13 : spec.produced s₁ <+: spec.produced s₃ :=
      hob.produced_prefix.trans hpref23
    refine ⟨hrt13, hlead13, hprod13, hpref13, fun hc1 => ?_⟩
    have hrnone : r = none := hob.result_none_of_completed hc1
    have hc2 : spec.completed s₂ := (spec.obligationQ5_iff s₁ s₂).mp hob.q5 hc1
    have hp12 : spec.produced s₂ = spec.produced s₁ := (spec.obligationQ3_iff s₁ s₂).mp hob.q3 hc1
    rcases hcomp23 hc2 with ⟨hc3, hp23, hmem⟩
    refine ⟨hc3, hp23.trans hp12, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hrnone
    · exact hmem x hx'

/-- Reachability corollary (`Cslib.LTS.CanReach`): any state reachable from `s₀` by calls to `next`
satisfies `spec.leadsto s₀ sₙ`. -/
public theorem soundness_global_canReach (impl : IterImpl State Item)
    (spec : IteratorSpec State Item)
    (hwf : spec.LeadsToWellFormed)
    (hnext : ∀ s, spec.SatisfiesObligations s (impl.next s).1 (impl.next s).2)
    {s₀ sₙ : State} (hreach : impl.toLTS.CanReach s₀ sₙ) :
    spec.leadsto s₀ sₙ := by
  rcases hreach with ⟨rs, hmtr⟩
  exact (soundness_global_mtr impl spec hwf hnext hmtr).2.1

end GlobalSoundness

/-! ### Valid-State Inductive Soundness and Arbitrary Intermediate States (Sections 3.2, 7) -/

section ValidSoundness

variable {State : Type u} {Item : Type v}

/-- Valid-state soundness theorem (`main.tex`, Sections 3.2, 4.4, 5.3, 7): for any verified
iterator `spec.ValidIter impl`, every multi-step execution `impl.toLTS.MTr s₀ rs sₙ` from a valid
initial state `spec.Valid s₀` preserves validity, satisfies `spec.leadsto s₀ sₙ`, accumulates
`produced` faithfully, and enforces fused completion. -/
public theorem soundness_valid_mtr {impl : IterImpl State Item} {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) {s₀ sₙ : State} {rs : List (Option Item)}
    (hs₀ : spec.Valid s₀) (hmtr : impl.toLTS.MTr s₀ rs sₙ) :
    spec.Valid sₙ ∧
    spec.leadsto s₀ sₙ ∧
    spec.produced sₙ = spec.produced s₀ ++ rs.reduceOption ∧
    spec.produced s₀ <+: spec.produced sₙ ∧
    (spec.completed s₀ →
      spec.completed sₙ ∧ spec.produced sₙ = spec.produced s₀ ∧ ∀ r ∈ rs, r = none) := by
  induction hmtr with
  | @refl s =>
    exact ⟨hs₀, (spec.valid_iff s).mp hs₀, by simp [reduceOption_nil], List.prefix_refl _,
      fun hc => ⟨hc, rfl, by simp⟩⟩
  | @stepL s₁ r s₂ rs' s₃ htr _ ih =>
    change impl.next s₁ = (s₂, r) at htr
    have hlead12 : spec.leadsto s₁ s₂ := by
      have h := hv.next_leadsto s₁ hs₀
      simpa [htr] using h
    have hs₂ : spec.Valid s₂ := hv.leadsto_valid_right hlead12
    have hob : spec.SatisfiesObligations s₁ s₂ r := by
      have h := hv.next_obligations s₁ hs₀
      simpa [htr] using h
    rcases ih hs₂ with ⟨hs₃, hlead23, hprod23, hpref23, hcomp23⟩
    have hlead13 : spec.leadsto s₁ s₃ := hv.leadsto_trans hlead12 hlead23
    have hprod12 : spec.produced s₂ = spec.produced s₁ ++ r.toList :=
      hob.produced_eq_append_toList
    have hprod13 : spec.produced s₃ = spec.produced s₁ ++ (r :: rs').reduceOption := by
      rw [hprod23, hprod12, reduceOption_cons, List.append_assoc]
    have hpref13 : spec.produced s₁ <+: spec.produced s₃ :=
      hob.produced_prefix.trans hpref23
    refine ⟨hs₃, hlead13, hprod13, hpref13, fun hc1 => ?_⟩
    have hrnone : r = none := hob.result_none_of_completed hc1
    have hc2 : spec.completed s₂ := (spec.obligationQ5_iff s₁ s₂).mp hob.q5 hc1
    have hp12 : spec.produced s₂ = spec.produced s₁ := (spec.obligationQ3_iff s₁ s₂).mp hob.q3 hc1
    rcases hcomp23 hc2 with ⟨hc3, hp23, hmem⟩
    refine ⟨hc3, hp23.trans hp12, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hrnone
    · exact hmem x hx'

/-- Fused-iterator suffix property (`main.tex:254, 292`): if a multi-step trace from a valid state
yields `none` at index `k`, then every subsequent call `j ≥ k` in the trace also yields `none`. -/
public theorem soundness_valid_fused_suffix {impl : IterImpl State Item}
    {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) {s₀ sₙ : State} {rs : List (Option Item)}
    (hs₀ : spec.Valid s₀) (hmtr : impl.toLTS.MTr s₀ rs sₙ)
    {k j : ℕ} (hkj : k ≤ j) (hj : j < rs.length) (hnone : rs[k]'(lt_of_le_of_lt hkj hj) = none) :
    rs[j]'hj = none := by
  have hsplit : rs = rs.take k ++ rs.drop k := (List.take_append_drop k rs).symm
  rw [hsplit] at hmtr
  obtain ⟨s_k, hmtr₁, hmtr₂⟩ := Cslib.LTS.MTr.split hmtr
  have hsk : spec.Valid s_k := (soundness_valid_mtr hv hs₀ hmtr₁).1
  have hdrop_ne : rs.drop k ≠ [] := by
    intro hnil
    have : rs.length ≤ k := List.drop_eq_nil_iff.mp hnil
    omega
  cases hdrop : rs.drop k with
  | nil => exact absurd hdrop hdrop_ne
  | cons r_k rs_tail =>
    have hrk : r_k = none := by
      have hget : (rs.drop k)[0]'(by rw [hdrop]; simp) = rs[k]'(lt_of_le_of_lt hkj hj) := by
        simp [List.getElem_drop]
      simpa [hdrop, hnone] using hget
    rw [hdrop, hrk] at hmtr₂
    obtain ⟨s_k1, htr, hmtr₃⟩ := Cslib.LTS.MTr.cons_iff.mp hmtr₂
    change impl.next s_k = (s_k1, none) at htr
    have hob : spec.SatisfiesObligations s_k s_k1 none := by
      have h := hv.next_obligations s_k hsk
      simpa [htr] using h
    have hcomp_k : spec.completed s_k := hob.completed_of_none
    have hcomp_k1 : spec.completed s_k1 := (spec.obligationQ5_iff s_k s_k1).mp hob.q5 hcomp_k
    have hsk1 : spec.Valid s_k1 := by
      have h := hv.next_leadsto s_k hsk
      rw [htr] at h
      exact hv.leadsto_valid_right h
    have hall := (soundness_valid_mtr hv hsk1 hmtr₃).2.2.2.2 hcomp_k1
    by_cases hkj_eq : k = j
    · subst hkj_eq
      exact hnone
    · have hmem : rs[j]'hj ∈ rs_tail := by
        have hpos : j - k < (rs.drop k).length := by
          rw [List.length_drop]
          omega
        have hget : (rs.drop k)[j - k]'hpos = rs[j]'hj := by
          simp [List.getElem_drop, Nat.add_sub_of_le hkj]
        rw [← hget]
        have hidx : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
        rcases hidx with ⟨m, hm⟩
        have hm_lt : m < rs_tail.length := by
          have : (rs.drop k).length = rs_tail.length + 1 := by simp [hdrop]
          omega
        have hget2 : (rs.drop k)[j - k]'hpos = rs_tail[m]'hm_lt := by
          simp [hdrop, hm]
        rw [hget2]
        exact List.getElem_mem hm_lt
      exact hall.2.2 _ hmem

/-- `stepN` corollary of `soundness_valid_mtr`. -/
public theorem soundness_valid_stepN {impl : IterImpl State Item} {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) {s₀ : State} (hs₀ : spec.Valid s₀) (n : ℕ) :
    spec.Valid (impl.stepN n s₀).1 ∧
    spec.leadsto s₀ (impl.stepN n s₀).1 ∧
    spec.produced (impl.stepN n s₀).1 = spec.produced s₀ ++ (impl.stepN n s₀).2.reduceOption ∧
    spec.produced s₀ <+: spec.produced (impl.stepN n s₀).1 := by
  have h := soundness_valid_mtr hv hs₀ (impl.stepN_mtr n s₀)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Single-step relation on valid iterator states (`spec.Valid s ∧ (impl.next s).1 = s'`). -/
public def ValidNextRel (impl : IterImpl State Item) (spec : IteratorSpec State Item)
    (s s' : State) : Prop :=
  spec.Valid s ∧ (impl.next s).1 = s'

/-- Characterisation of `ValidNextRel`. -/
public theorem validNextRel_iff (impl : IterImpl State Item) (spec : IteratorSpec State Item)
    (s s' : State) :
    ValidNextRel impl spec s s' ↔ spec.Valid s ∧ (impl.next s).1 = s' :=
  Iff.rfl

/-- Reflexive-transitive closure of `ValidNextRel` implies `spec.leadsto` from any valid start
state. -/
public theorem reflTransGen_validNextRel_leadsto {impl : IterImpl State Item}
    {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) {s₀ sₙ : State} (hs₀ : spec.Valid s₀)
    (hrt : Relation.ReflTransGen (ValidNextRel impl spec) s₀ sₙ) :
    spec.Valid sₙ ∧ spec.leadsto s₀ sₙ := by
  induction hrt with
  | refl => exact ⟨hs₀, (spec.valid_iff s₀).mp hs₀⟩
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨hb, hnext⟩
    have hlead_bc : spec.leadsto b c := by
      rw [← hnext]
      exact hv.next_leadsto b hb
    exact ⟨hv.leadsto_valid_right hlead_bc, hv.leadsto_trans ih.2 hlead_bc⟩

/-- Arbitrary-pair soundness on a state chain (`Cslib.Foundations.Data.List.IsChainFromTo`,
`main.tex:272`): along any execution chain `chain` of `ValidNextRel` starting at a valid state
`s₀`, `spec.leadsto chain[k] chain[l]` holds for every `0 ≤ k ≤ l < chain.length`. -/
public theorem soundness_valid_chain {impl : IterImpl State Item} {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) {chain : List State} {s₀ sₙ : State}
    (hs₀ : spec.Valid s₀) (hc : chain.IsChainFromTo (ValidNextRel impl spec) s₀ sₙ)
    {k l : ℕ} (hkl : k ≤ l) (hl : l < chain.length) :
    spec.leadsto (chain[k]'(lt_of_le_of_lt hkl hl)) (chain[l]'hl) := by
  have hk_lt : k < chain.length := lt_of_le_of_lt hkl hl
  have hrt_0k : Relation.ReflTransGen (ValidNextRel impl spec) s₀ (chain[k]'hk_lt) :=
    hc.reflTransGen_of_mem (List.getElem_mem hk_lt)
  have hvk : spec.Valid (chain[k]'hk_lt) :=
    (reflTransGen_validNextRel_leadsto hv hs₀ hrt_0k).1
  have hdrop : (chain.drop k).IsChainFromTo (ValidNextRel impl spec) (chain[k]'hk_lt) sₙ :=
    hc.drop hk_lt
  have hmem_l : chain[l]'hl ∈ chain.drop k := by
    have hpos : l - k < (chain.drop k).length := by
      rw [List.length_drop]
      omega
    have hget : (chain.drop k)[l - k]'hpos = chain[l]'hl := by
      simp [List.getElem_drop, Nat.add_sub_of_le hkl]
    rw [← hget]
    exact List.getElem_mem hpos
  have hrt_kl : Relation.ReflTransGen (ValidNextRel impl spec) (chain[k]'hk_lt) (chain[l]'hl) :=
    hdrop.reflTransGen_of_mem hmem_l
  exact (reflTransGen_validNextRel_leadsto hv hvk hrt_kl).2

/-- `Cslib.Foundations.Relation.RelatesInSteps` corollary: `n`-step reachability under
`ValidNextRel` from a valid state `s₀` implies `spec.leadsto s₀ sₙ`. -/
public theorem soundness_valid_relatesInSteps {impl : IterImpl State Item}
    {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) {s₀ sₙ : State} {n : ℕ}
    (hs₀ : spec.Valid s₀) (hsteps : Relation.RelatesInSteps (ValidNextRel impl spec) s₀ sₙ n) :
    spec.Valid sₙ ∧ spec.leadsto s₀ sₙ :=
  reflTransGen_validNextRel_leadsto hv hs₀ hsteps.reflTransGen

end ValidSoundness

/-! ### Generalization to Extra Mutating Methods (Section 7, `main.tex:814`) -/

section ExtraMutators

variable {State : Type u} {Item : Type v} {M : Type w}

/-- The labelled transition system combining `impl.next` (labelled `Sum.inl r`) with an arbitrary
family of extra mutating methods `mutOp : M → State → State → Prop` (labelled `Sum.inr m`),
modelling Section 7, `main.tex:814`. -/
@[expose]
public def withMutatorsLTS (impl : IterImpl State Item) (mutOp : M → State → State → Prop) :
    Cslib.LTS State (Option Item ⊕ M) where
  Tr s lbl s' :=
    match lbl with
    | Sum.inl r => impl.next s = (s', r)
    | Sum.inr m => mutOp m s s'

/-- Section 7 generalization (`main.tex:814`): if every mutating method other than `next` also
maintains the two-state invariant `spec.leadsto` on valid states, then `spec.leadsto s₀ sₙ` holds
across any interleaved sequence of `next` and extra mutator calls starting from a valid state. -/
public theorem soundness_with_mutators {impl : IterImpl State Item}
    {spec : IteratorSpec State Item} {mutOp : M → State → State → Prop}
    (hv : spec.ValidIter impl)
    (hmut : ∀ m s s', spec.Valid s → mutOp m s s' → spec.leadsto s s')
    {s₀ sₙ : State} {trace : List (Option Item ⊕ M)}
    (hs₀ : spec.Valid s₀) (hmtr : (withMutatorsLTS impl mutOp).MTr s₀ trace sₙ) :
    spec.Valid sₙ ∧ spec.leadsto s₀ sₙ := by
  induction hmtr with
  | @refl s => exact ⟨hs₀, (spec.valid_iff s).mp hs₀⟩
  | @stepL s₁ lbl s₂ rest s₃ htr _ ih =>
    have hlead12 : spec.leadsto s₁ s₂ := by
      cases lbl with
      | inl r =>
        change impl.next s₁ = (s₂, r) at htr
        have h := hv.next_leadsto s₁ hs₀
        simpa [htr] using h
      | inr m =>
        change mutOp m s₁ s₂ at htr
        exact hmut m s₁ s₂ hs₀ htr
    have hs₂ : spec.Valid s₂ := hv.leadsto_valid_right hlead12
    rcases ih hs₂ with ⟨hs₃, hlead23⟩
    exact ⟨hs₃, hv.leadsto_trans hlead12 hlead23⟩

end ExtraMutators

/-! ### Compositional Hoare-Logic Rules via `Cslib.DataStructure.StateTransitionSpec.Hoare` -/

section HoareRules

variable {State : Type u} {Item : Type v}

/-- Client program making a single call to `Iterator::next`. -/
@[expose]
public def iterClientNext (impl : IterImpl State Item) (inv : State → Prop := fun _ => True) :
    (impl.toStateTransitionSpec inv).Client (Option Item) :=
  (impl.toStateTransitionSpec inv).call PUnit.unit

/-- Client program making `n` sequential calls to `Iterator::next` and returning the list of
optional results in order. -/
@[expose]
public def iterClientRepeat (impl : IterImpl State Item) (inv : State → Prop := fun _ => True) :
    ℕ → (impl.toStateTransitionSpec inv).Client (List (Option Item))
  | 0 => .pure []
  | n + 1 =>
    (iterClientNext impl inv).bind fun r =>
      (iterClientRepeat impl inv n).bind fun rs => .pure (r :: rs)

/-- Compositional Hoare triple for a single call to `next` (`main.tex:275, 295`): from a valid
state reachable from `s₀` via `leadsto`, `next` preserves validity, `leadsto s₀ ·`, and
establishes `Q₁`–`Q₅` for the step. -/
public theorem hoare_next_valid {impl : IterImpl State Item} {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) (s₀ : State) :
    (impl.toStateTransitionSpec spec.Valid).Hoare
      (fun s => spec.Valid s ∧ spec.leadsto s₀ s)
      (iterClientNext impl spec.Valid)
      (fun r s' =>
        spec.Valid s' ∧ spec.leadsto s₀ s' ∧
        ∃ s, spec.Valid s ∧ spec.leadsto s₀ s ∧ spec.SatisfiesObligations s s' r) := by
  refine Cslib.DataStructure.StateTransitionSpec.Hoare.call
    (D := impl.toStateTransitionSpec spec.Valid) _ PUnit.unit _ ?_
  intro s ⟨hs, hlead⟩
  refine ⟨hs, fun s' r hstep => ?_⟩
  change impl.next s = (s', r) at hstep
  have hlead_ss' : spec.leadsto s s' := by
    have h := hv.next_leadsto s hs
    simpa [hstep] using h
  have hob : spec.SatisfiesObligations s s' r := by
    have h := hv.next_obligations s hs
    simpa [hstep] using h
  exact ⟨hv.leadsto_valid_right hlead_ss', hv.leadsto_trans hlead hlead_ss', s, hs, hlead, hob⟩

/-- Compositional Hoare loop-invariant rule (`main.tex:275`): executing `n` calls to `next` from a
valid state `s₀` maintains the loop invariant `spec.leadsto s₀ s` and accumulates `produced`. -/
public theorem hoare_repeat_leadsto {impl : IterImpl State Item} {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl) (s₀ : State) (n : ℕ) :
    (impl.toStateTransitionSpec spec.Valid).Hoare
      (fun s => spec.Valid s ∧ spec.leadsto s₀ s ∧ spec.produced s = spec.produced s₀)
      (iterClientRepeat impl spec.Valid n)
      (fun rs s' =>
        spec.Valid s' ∧ spec.leadsto s₀ s' ∧
        spec.produced s' = spec.produced s₀ ++ rs.reduceOption ∧ rs.length = n) := by
  suffices hgen : ∀ (k : ℕ) (p₀ : List Item),
      (impl.toStateTransitionSpec spec.Valid).Hoare
        (fun s => spec.Valid s ∧ spec.leadsto s₀ s ∧ spec.produced s = p₀)
        (iterClientRepeat impl spec.Valid k)
        (fun rs s' =>
          spec.Valid s' ∧ spec.leadsto s₀ s' ∧
          spec.produced s' = p₀ ++ rs.reduceOption ∧ rs.length = k) from
    hgen n (spec.produced s₀)
  intro k
  induction k with
  | zero =>
    intro p₀
    refine Cslib.DataStructure.StateTransitionSpec.Hoare.pure _ [] _ ?_
    rintro s ⟨hs, hlead, hp⟩
    exact ⟨hs, hlead, by simp [hp, reduceOption_nil], rfl⟩
  | succ k ih =>
    intro p₀
    change (impl.toStateTransitionSpec spec.Valid).Hoare _
      ((iterClientNext impl spec.Valid).bind fun r =>
        (iterClientRepeat impl spec.Valid k).bind fun rs => .pure (r :: rs)) _
    refine Cslib.DataStructure.StateTransitionSpec.Hoare.bind
      (mid := fun r s₁ =>
        spec.Valid s₁ ∧ spec.leadsto s₀ s₁ ∧ spec.produced s₁ = p₀ ++ r.toList) ?_ ?_
    · refine Cslib.DataStructure.StateTransitionSpec.Hoare.call
        (D := impl.toStateTransitionSpec spec.Valid) _ PUnit.unit _ ?_
      intro s ⟨hs, hlead, hp⟩
      refine ⟨hs, fun s₁ r hstep => ?_⟩
      change impl.next s = (s₁, r) at hstep
      have hlead1 : spec.leadsto s s₁ := by
        have h := hv.next_leadsto s hs
        simpa [hstep] using h
      have hob : spec.SatisfiesObligations s s₁ r := by
        have h := hv.next_obligations s hs
        simpa [hstep] using h
      refine ⟨hv.leadsto_valid_right hlead1, hv.leadsto_trans hlead hlead1, ?_⟩
      rw [hob.produced_eq_append_toList, hp]
    · intro r
      refine Cslib.DataStructure.StateTransitionSpec.Hoare.bind (ih (p₀ ++ r.toList)) ?_
      intro rs
      refine Cslib.DataStructure.StateTransitionSpec.Hoare.pure _ (r :: rs) _ ?_
      rintro s' ⟨hs', hlead', hp', hlen⟩
      refine ⟨hs', hlead', ?_, by simp [hlen]⟩
      rw [hp', reduceOption_cons, List.append_assoc]

/-- Termination lemma for finite iterators equipped with `HasTerminationMeasure`: running
`hm.measure s₀` steps of `next` from a valid state `s₀` reaches a completed state `s_fin`
satisfying `spec.Valid s_fin` and `spec.leadsto s₀ s_fin`. -/
public theorem stepN_reaches_completed {impl : IterImpl State Item}
    {spec : IteratorSpec State Item}
    (hv : spec.ValidIter impl)
    (hm : impl.HasTerminationMeasure spec.completed spec.Valid)
    {s₀ : State} (hs₀ : spec.Valid s₀) :
    spec.completed (impl.stepN (hm.measure s₀) s₀).1 := by
  suffices hgen : ∀ (k : ℕ) (s : State), spec.Valid s → hm.measure s ≤ k →
      spec.completed (impl.stepN k s).1 from
    hgen (hm.measure s₀) s₀ hs₀ (le_refl _)
  intro k
  induction k with
  | zero =>
    intro s hs hle
    by_contra hnc
    have hlt := hm.decreases s hs hnc
    omega
  | succ k ih =>
    intro s hs hle
    rw [impl.stepN_succ]
    have hs1 : spec.Valid (impl.next s).1 := hv.leadsto_valid_right (hv.next_leadsto s hs)
    classical
    by_cases hc : spec.completed s
    · have hob := hv.next_obligations s hs
      have hc1 : spec.completed (impl.next s).1 :=
        (spec.obligationQ5_iff s (impl.next s).1).mp hob.q5 hc
      exact (soundness_valid_mtr hv hs1 (impl.stepN_mtr k (impl.next s).1)).2.2.2.2 hc1 |>.1
    · have hlt : hm.measure (impl.next s).1 < hm.measure s := hm.decreases s hs hc
      exact ih (impl.next s).1 hs1 (by omega)

end HoareRules

/-! ### Closure Multi-Step History-Invariant Soundness (Sections 3.4, 5.3) -/

section ClosureSoundness

variable {F : Type u} {Arg : Type v} {Res : Type w}

/-- Multi-step closure history-invariant soundness (`main.tex:322, 738`): along any
`List.IsChainFromTo` of valid closure calls from `f₀` to `fₙ`, the closure's history invariant
`cl.histInv f₀ fₙ` holds. -/
public theorem closure_chain_histInv (cl : ClosureSpec F Arg Res)
    {fs : List F} {f₀ fₙ : F}
    (hc : fs.IsChainFromTo (fun f f' => ∃ a r, cl.callRel f a f' r) f₀ fₙ) :
    cl.histInv f₀ fₙ := by
  have hrt := hc.reflTransGen
  clear hc
  induction hrt with
  | refl => exact cl.histInv_refl f₀
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨a, r, hcall⟩
    exact cl.histInv_trans ih (cl.callRel_histInv hcall)

/-- Any unary state invariant preserved by valid closure calls is preserved across any
`List.IsChainFromTo` chain of closure calls (used to derive `sum_vec`'s closure invariant from
`Map.leadsto`, `main.tex:725-738`). -/
public theorem closure_chain_stateInv (cl : ClosureSpec F Arg Res)
    {I : F → Prop} (hpres : ∀ f a f' r, I f → cl.callRel f a f' r → I f')
    {fs : List F} {f₀ fₙ : F} (hI₀ : I f₀)
    (hc : fs.IsChainFromTo (fun f f' => ∃ a r, cl.callRel f a f' r) f₀ fₙ) :
    I fₙ := by
  have hrt := hc.reflTransGen
  clear hc
  induction hrt with
  | refl => exact hI₀
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨a, r, hcall⟩
    exact hpres b a c r ih hcall

end ClosureSoundness

/-! ### Behavioural-Subtyping Soundness of Type-Dependent Contracts (Section 6.2) -/

section TypeDependentContracts

variable {S : Type u} {R : Type v}

/-- Contract refinement is reflexive. -/
public theorem MethodContract.Refines.refl (c : MethodContract S R) : c.Refines c where
  pre_weaken := fun _ h => h
  post_strengthen := fun _ _ _ _ h => h

/-- Contract refinement is transitive. -/
public theorem MethodContract.Refines.trans {c₁ c₂ c₃ : MethodContract S R}
    (h₁₂ : c₁.Refines c₂) (h₂₃ : c₂.Refines c₃) : c₁.Refines c₃ where
  pre_weaken := fun s h => h₂₃.pre_weaken s (h₁₂.pre_weaken s h)
  post_strengthen := fun s s' r hpre hpost =>
    h₁₂.post_strengthen s s' r hpre (h₂₃.post_strengthen s s' r (h₁₂.pre_weaken s hpre) hpost)

/-- Soundness of type-dependent contracts (`main.tex:805`): if a type-dependent contract `ext`
refines a base contract `base` by behavioural subtyping, then any implementation verified against
`ext` also soundly satisfies `base`. -/
public theorem MethodContract.Refines.satisfies_base {base ext : MethodContract S R}
    (href : base.Refines ext) {f : S → S × R} (hsat : ext.Satisfies f) :
    base.Satisfies f := by
  rw [base.satisfies_iff]
  intro s hpre
  have hex : ext.pre s := href.pre_weaken s hpre
  have hpost : ext.post s (f s).1 (f s).2 := (ext.satisfies_iff f).mp hsat s hex
  exact href.post_strengthen s (f s).1 (f s).2 hpre hpost

/-- The globally valid `IteratorSpec` type-dependent contract (`Q₁`–`Q₅` + `leadsto`) refines the
trivial base contract of `Iterator::next` (`main.tex:784-805`). -/
public theorem globalIteratorSpecContract_refines_trivial {Item : Type v}
    (spec : IteratorSpec S Item) :
    (MethodContract.trivial (S := S) (R := Option Item)).Refines
      (MethodContract.globalIteratorSpecContract spec) where
  pre_weaken := fun _ _ => trivial
  post_strengthen := fun _ _ _ _ _ => trivial

/-- For valid-state iterators, `iteratorSpecContract` refines the base contract with precondition
`spec.Valid` and trivial postcondition. -/
public theorem iteratorSpecContract_refines_validBase {Item : Type v}
    (spec : IteratorSpec S Item) :
    (MethodContract.mk spec.Valid (fun _ _ _ => True)).Refines
      (MethodContract.iteratorSpecContract spec) where
  pre_weaken := fun _ h => h
  post_strengthen := fun _ _ _ _ _ => trivial

/-- Every verified iterator `spec.ValidIter impl` satisfies the type-dependent contract
`MethodContract.iteratorSpecContract spec` (`main.tex:784-796`). -/
public theorem validIter_satisfies_iteratorSpecContract {Item : Type v}
    {impl : IterImpl S Item} {spec : IteratorSpec S Item} (hv : spec.ValidIter impl) :
    (MethodContract.iteratorSpecContract spec).Satisfies impl.next := by
  rw [MethodContract.satisfies_iff]
  intro s hs
  exact ⟨hv.next_obligations s hs, hv.next_leadsto s hs⟩

/-- Refutation of the intentionally erroneous out-of-band contract `#[ensures(result.is_some())]`
from `main.tex:771-777`: no verified iterator that has a valid completed state can satisfy
`MethodContract.erroneousAlwaysSome` (nor can any contract satisfied by `impl.next` refine it). -/
public theorem erroneousAlwaysSome_refuted_of_completed {Item : Type v}
    {impl : IterImpl S Item} {spec : IteratorSpec S Item}
    (hv : spec.ValidIter impl) {s : S} (hs : spec.Valid s) (hc : spec.completed s) :
    ¬ (MethodContract.erroneousAlwaysSome (S := S) (Item := Item)).Satisfies impl.next := by
  intro hsat
  have hsome : (impl.next s).2.isSome = true :=
    (MethodContract.erroneousAlwaysSome.satisfies_iff impl.next).mp hsat s trivial
  have hnone : (impl.next s).2 = none := (hv.next_obligations s hs).result_none_of_completed hc
  simp [hnone] at hsome

end TypeDependentContracts

end Papers.arxiv_2210_09857
