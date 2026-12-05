module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurel Bílý, Jonas Hansen, Peter Müller,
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
# Side-Effectful Iterator Adapters: `Map`, `Filter`, and `Zip`

This module formalizes the generic higher-order iterator adapters and their compositional
verification theorems from:

* Aurel Bílý, Jonas Hansen, Peter Müller, Alexander J. Summers,
  *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*, `arXiv:2210.09857`
  (`main.tex`, Sections 3.1, 3.4, 5.2–5.3, and Table 1).

## Main definitions

* `MapState`, `mapImpl`, `mapStepSingleAdapter`, `mapStepNested`, `mapTraceLeadsto`, `mapSpec`:
  the `Map<I, F>` adapter with ghost intermediate-state sequence `st : List (F × I)` and nested
  `Iterator::next` / `FnMut::call_mut` call descriptions (`main.tex:604-707`).
* `FilterState`, `filterImpl`, `filterSpec`, `purePredClosure`: the `Filter<I, F>` adapter over
  terminating iterators and stateful or pure predicate closures (`main.tex:261, 551`, Table 1).
* `ZipState`, `zipImpl`, `zipSpec`: the `Zip<I₁, I₂>` adapter (Table 1 `zip`).

## Main results

* `map_next_preserves_with_pre` and `map_validIter`: compositional verification of `Map<I, F>`
  satisfying `Q₁`–`Q₅`, nested call-description `step`, and `st`-trace `leadsto`, preserving
  stationarity (`map_stationary`) and termination (`mapTerminationMeasure`) so arbitrary chains
  `Map(Map(...))` compose without re-verification.
* `mapTraceLeadsto_to_chains` and `mapTraceLeadsto_implies_prev_and_histInv`: extracting
  `List.IsChainFromTo` witnesses from the ghost sequence `st` to derive both the predecessor's
  `leadsto` and the closure's `histInv` (bridging Section 5.3 `main.tex:692-707, 738` to
  Section 3.4 `main.tex:329`).
* `map_leadsto_nonstationary_counterexample`: formalization-note counterexample proving that a
  predecessor satisfying `Q₁`–`Q₅` without completion stationarity can break `mapTraceLeadsto`
  (`main.tex:692-707`) on a post-completion call.
* `filter_validIter`, `filter_pure_produced`, `zip_validIter`, `zip_produced_eq_zip`.
-/

public section

namespace Papers.arxiv_2210_09857

universe u v w z

/-! ### The Generic `Map<I, F>` Iterator Adapter (Sections 3.4, 5.2–5.3) -/

/-- Snapshot state of `Map<I, F>` (`main.tex:604-607`), including the ghost sequence `produced`
(`main.tex:300`) and the ghost intermediate-state sequence `st : GhostSeq<(F, I)>`
(`main.tex:689`). -/
@[ext]
public structure MapState (I : Type u) (F : Type v) (ItemB : Type w) where
  /-- Wrapped predecessor iterator state `prev_iter`. -/
  prevIter : I
  /-- Closure state `f` (including captured variables). -/
  closure : F
  /-- Ghost sequence of mapped elements yielded so far. -/
  produced : List ItemB
  /-- Ghost sequence `st` of intermediate `(closure, prev_iter)` snapshots. -/
  st : List (F × I)

namespace MapState

/-- Constructor `Map::new(prev_iter, f)` initializing `produced = []` and `st = [(f, prev_iter)]`
(`main.tex:640, 680, 695-696`). -/
@[expose, simps]
public def new {I : Type u} {F : Type v} {ItemB : Type w} (prevIter : I) (closure : F) :
    MapState I F ItemB where
  prevIter := prevIter
  closure := closure
  produced := []
  st := [(closure, prevIter)]

end MapState

/-- Operational `next` implementation of `Map<I, F>` (`main.tex:613-615`), maintaining the ghost
fields `produced` and `st`. -/
@[expose, simps]
public def mapImpl {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    (prev : IterImpl I ItemA) (cl : ClosureSpec F ItemA ItemB) :
    IterImpl (MapState I F ItemB) ItemB where
  next m :=
    let p := prev.next m.prevIter
    match p.2 with
    | some v =>
      let q := cl.call m.closure v
      (⟨p.1, q.1, m.produced ++ [q.2], m.st ++ [(q.1, p.1)]⟩, some q.2)
    | none =>
      (⟨p.1, m.closure, m.produced, m.st⟩, none)

/-- Section 5.2 single-adapter `step` specification (`main.tex:621-628`): when `prev_iter` has not
completed, a closure call occurs on the last element of `i_c.prev_iter.produced()`. -/
public def mapStepSingleAdapter {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    (prevSpec : IteratorSpec I ItemA) (cl : ClosureSpec F ItemA ItemB)
    (i_p i_c : MapState I F ItemB) (r : Option ItemB) : Prop :=
  ¬ prevSpec.completed i_p.prevIter →
    ∃ hne : prevSpec.produced i_c.prevIter ≠ [],
      CallDesc cl.callRel
        (fun cl_self arg =>
          i_p.closure = cl_self ∧ arg = (prevSpec.produced i_c.prevIter).getLast hne)
        (fun cl_self res => i_c.closure = cl_self ∧ r = some res)

/-- Section 5.3 nested call-description `step` specification for `Map<I, F>` (`main.tex:654-666`):
an outer `Iterator::next` call description wrapping an inner `FnMut::call_mut` call description. -/
public def mapStepNested {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    (prev : IterImpl I ItemA) (cl : ClosureSpec F ItemA ItemB)
    (i_p i_c : MapState I F ItemB) (map_res : Option ItemB) : Prop :=
  IterCallDesc (fun s s' r => prev.next s = (s', r))
    (fun it_self => i_p.prevIter = it_self)
    (fun it_self prev_res =>
      i_c.prevIter = it_self ∧
      (∀ arg, prev_res = some arg →
        CallDesc cl.callRel
          (fun cl_self a => i_p.closure = cl_self ∧ a = arg)
          (fun cl_self res => i_c.closure = cl_self ∧ map_res = some res)) ∧
      (prev_res = none → map_res = none))

/-- Section 5.3 trace-based `leadsto` predicate for `Map<I, F>` (`main.tex:692-707`), relating
consecutive entries of the ghost state sequence `st` via nested `I::next` and `FnMut::call_mut`
call descriptions. -/
public def mapTraceLeadsto {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    (prev : IterImpl I ItemA) (prevSpec : IteratorSpec I ItemA) (cl : ClosureSpec F ItemA ItemB)
    (i_p i_c : MapState I F ItemB) : Prop :=
  ∃ (hlenProd : i_c.produced.length = (prevSpec.produced i_c.prevIter).length)
    (hlenSt : i_c.st.length = i_c.produced.length + 1),
    i_p.st <+: i_c.st ∧
    i_c.st.getLast (by intro h; rw [h] at hlenSt; simp at hlenSt) =
      (i_c.closure, i_c.prevIter) ∧
    ∀ (idx : ℕ) (hidx : idx < i_c.produced.length),
      IterCallDesc (fun s s' r => prev.next s = (s', r))
        (fun it_self => (i_c.st[idx]'(by omega)).2 = it_self)
        (fun it_self res =>
          (i_c.st[idx + 1]'(by omega)).2 = it_self ∧
          res = some ((prevSpec.produced i_c.prevIter)[idx]'(hlenProd ▸ hidx)) ∧
          CallDesc cl.callRel
            (fun cl_self arg =>
              (i_c.st[idx]'(by omega)).1 = cl_self ∧
              arg = (prevSpec.produced i_c.prevIter)[idx]'(hlenProd ▸ hidx))
            (fun cl_self cl_res =>
              (i_c.st[idx + 1]'(by omega)).1 = cl_self ∧
              cl_res = i_c.produced[idx]))

/-- Characterisation of `mapTraceLeadsto`. -/
public theorem mapTraceLeadsto_iff {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    (prev : IterImpl I ItemA) (prevSpec : IteratorSpec I ItemA) (cl : ClosureSpec F ItemA ItemB)
    (i_p i_c : MapState I F ItemB) :
    mapTraceLeadsto prev prevSpec cl i_p i_c ↔
      ∃ (hlenProd : i_c.produced.length = (prevSpec.produced i_c.prevIter).length)
        (hlenSt : i_c.st.length = i_c.produced.length + 1),
        i_p.st <+: i_c.st ∧
        i_c.st.getLast (by intro h; rw [h] at hlenSt; simp at hlenSt) =
          (i_c.closure, i_c.prevIter) ∧
        ∀ (idx : ℕ) (hidx : idx < i_c.produced.length),
          IterCallDesc (fun s s' r => prev.next s = (s', r))
            (fun it_self => (i_c.st[idx]'(by omega)).2 = it_self)
            (fun it_self res =>
              (i_c.st[idx + 1]'(by omega)).2 = it_self ∧
              res = some ((prevSpec.produced i_c.prevIter)[idx]'(hlenProd ▸ hidx)) ∧
              CallDesc cl.callRel
                (fun cl_self arg =>
                  (i_c.st[idx]'(by omega)).1 = cl_self ∧
                  arg = (prevSpec.produced i_c.prevIter)[idx]'(hlenProd ▸ hidx))
                (fun cl_self cl_res =>
                  (i_c.st[idx + 1]'(by omega)).1 = cl_self ∧
                  cl_res = i_c.produced[idx])) :=
  Iff.rfl

/-- Right-reflexivity of `mapTraceLeadsto`. -/
public theorem mapTraceLeadsto_valid_right
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    {m₁ m₂ : MapState I F ItemB}
    (h : mapTraceLeadsto prev prevSpec cl m₁ m₂) :
    mapTraceLeadsto prev prevSpec cl m₂ m₂ := by
  rcases h with ⟨hlenProd, hlenSt, _, hlast, htrace⟩
  exact ⟨hlenProd, hlenSt, List.prefix_refl _, hlast, htrace⟩

/-- Compositional `IteratorSpec` for `Map<I, F>` combining `prevSpec.leadsto` with Section 5.3's
nested `mapStepNested` and `mapTraceLeadsto` (`main.tex:654-707`). -/
@[expose, simps]
public def mapSpec {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    (prev : IterImpl I ItemA) (prevSpec : IteratorSpec I ItemA) (cl : ClosureSpec F ItemA ItemB) :
    IteratorSpec (MapState I F ItemB) ItemB where
  produced m := m.produced
  completed m := prevSpec.completed m.prevIter
  step := mapStepNested prev cl
  leadsto i_p i_c :=
    prevSpec.leadsto i_p.prevIter i_c.prevIter ∧ mapTraceLeadsto prev prevSpec cl i_p i_c

/-- Section 5.3's nested `mapStepNested` implies Section 5.2's `mapStepSingleAdapter` whenever
the predecessor satisfies `Q₂` and `Q₄`. -/
public theorem mapStepNested_implies_singleAdapter
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    {i_p i_c : MapState I F ItemB} {r : Option ItemB}
    (hstep : mapStepNested prev cl i_p i_c r)
    (hob : prevSpec.SatisfiesObligations i_p.prevIter (prev.next i_p.prevIter).1
      (prev.next i_p.prevIter).2) :
    mapStepSingleAdapter prevSpec cl i_p i_c r := by
  intro hnc
  rcases (iterCallDesc_iff _ _ _).mp hstep with
    ⟨s_pre, s_post, prev_res, heq_pre, hnext_eq, heq_post, hsome, _⟩
  subst heq_pre
  subst heq_post
  have hob' : prevSpec.SatisfiesObligations i_p.prevIter i_c.prevIter prev_res := by
    simpa [hnext_eq] using hob
  obtain ⟨v, hres_eq, hprod⟩ := hob'.exists_some_of_not_completed hnc
  have hne : prevSpec.produced i_c.prevIter ≠ [] := by
    rw [hprod]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil v [])
  have hlast : (prevSpec.produced i_c.prevIter).getLast hne = v := by
    simp [hprod]
  refine ⟨hne, ?_⟩
  rcases (callDesc_iff _ _ _).mp (hsome v hres_eq) with
    ⟨f_pre, arg, f_post, cl_res, ⟨hf_pre, harg⟩, hrel, hf_post, hr_eq⟩
  rw [callDesc_iff]
  exact ⟨f_pre, arg, f_post, cl_res, ⟨hf_pre, harg.trans hlast.symm⟩, hrel, hf_post, hr_eq⟩

/-- `mapTraceLeadsto` is transitive. -/
public theorem mapTraceLeadsto_trans
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    {m₁ m₂ m₃ : MapState I F ItemB}
    (h₁₂ : mapTraceLeadsto prev prevSpec cl m₁ m₂)
    (h₂₃ : mapTraceLeadsto prev prevSpec cl m₂ m₃) :
    mapTraceLeadsto prev prevSpec cl m₁ m₃ := by
  rcases h₁₂ with ⟨_, _, hp₁₂, _, _⟩
  rcases h₂₃ with ⟨hlenProd, hlenSt, hp₂₃, hlast, hstep⟩
  exact ⟨hlenProd, hlenSt, hp₁₂.trans hp₂₃, hlast, hstep⟩

/-- `MapState.new prevIter closure` satisfies `mapSpec.Valid` when `prevIter` is valid with empty
`produced`. -/
public theorem map_new_valid
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    {s₀ : I} {f₀ : F} (hs₀ : prevSpec.Valid s₀) (hprod₀ : prevSpec.produced s₀ = []) :
    (mapSpec prev prevSpec cl).Valid (MapState.new s₀ f₀) := by
  rw [(mapSpec prev prevSpec cl).valid_iff]
  refine ⟨(prevSpec.valid_iff s₀).mp hs₀, ?_⟩
  refine ⟨by simp [hprod₀], rfl, List.prefix_refl _, rfl, fun idx hidx => ?_⟩
  simp at hidx

/-- Single-step preservation theorem for `Map<I, F>` with an explicit closure precondition
hypothesis (`cl.pre m.closure v` when `prev.next` yields `some v`), covering both total closures
and precondition-bearing closures like `sum_vec` (`main.tex:723-738`). -/
public theorem map_next_preserves_with_pre
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    (hv : prevSpec.ValidIter prev)
    (hstat : prev.IsStationaryOnCompleted prevSpec.completed prevSpec.Valid)
    {m : MapState I F ItemB}
    (hm : (mapSpec prev prevSpec cl).Valid m)
    (hpre : ∀ v, (prev.next m.prevIter).2 = some v → cl.pre m.closure v) :
    let m' := (mapImpl prev cl).next m
    (mapSpec prev prevSpec cl).SatisfiesObligations m m'.1 m'.2 ∧
    (mapSpec prev prevSpec cl).leadsto m m'.1 := by
  intro m'
  rw [(mapSpec prev prevSpec cl).valid_iff] at hm
  rcases hm with ⟨hprev_lead, hlenProd, hlenSt, _, hlast, htrace⟩
  have hprev_valid : prevSpec.Valid m.prevIter := (prevSpec.valid_iff _).mpr hprev_lead
  have hob := hv.next_obligations m.prevIter hprev_valid
  have hnext_lead := hv.next_leadsto m.prevIter hprev_valid
  cases hres : (prev.next m.prevIter).2 with
  | none =>
    have hcomp : prevSpec.completed m.prevIter := by
      have h := hob
      rw [hres] at h
      exact h.completed_of_none
    have hfst : (prev.next m.prevIter).1 = m.prevIter := hstat.next_fst hprev_valid hcomp
    have hnext_eq : prev.next m.prevIter = (m.prevIter, none) := Prod.ext hfst hres
    have hm'_eq : m' = (m, none) := by
      change (mapImpl prev cl).next m = (m, none)
      simp only [mapImpl_next, hres, hfst]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(mapSpec prev prevSpec cl).obligationQ1_iff]
        change mapStepNested prev cl m m'.1 m'.2
        rw [mapStepNested, iterCallDesc_iff]
        refine ⟨m.prevIter, m.prevIter, none, rfl, hnext_eq, ?_, ?_, ?_⟩
        · simp [hm'_eq]
        · intro arg hsome
          cases hsome
        · intro _
          simp [hm'_eq]
      · rw [(mapSpec prev prevSpec cl).obligationQ2_iff]
        simp [hm'_eq, hcomp]
      · rw [(mapSpec prev prevSpec cl).obligationQ3_iff]
        intro _
        simp [hm'_eq]
      · rw [(mapSpec prev prevSpec cl).obligationQ4_iff]
        intro hnc
        exact absurd hcomp hnc
      · rw [(mapSpec prev prevSpec cl).obligationQ5_iff]
        intro hc
        simpa [hm'_eq] using hc
    · simp only [hm'_eq, mapSpec_leadsto]
      exact ⟨hprev_lead, hlenProd, hlenSt, List.prefix_refl _, hlast, htrace⟩
  | some v =>
    have hnc : ¬ prevSpec.completed m.prevIter := by
      have h := hob
      rw [hres] at h
      exact h.not_completed_of_some
    have hcl_pre : cl.pre m.closure v := hpre v hres
    set s1 := (prev.next m.prevIter).1 with hs1_def
    set q := cl.call m.closure v with hq_def
    have hnext_eq : prev.next m.prevIter = (s1, some v) := Prod.ext rfl hres
    have hcall_rel : cl.callRel m.closure v q.1 q.2 :=
      (cl.callRel_iff m.closure v q.1 q.2).mpr ⟨hcl_pre, rfl⟩
    have hprod_prev : prevSpec.produced s1 = prevSpec.produced m.prevIter ++ [v] := by
      have h := hob.produced_eq_append_toList
      simpa [hres, ← hs1_def] using h
    have hm'1 : m'.1 = ⟨s1, q.1, m.produced ++ [q.2], m.st ++ [(q.1, s1)]⟩ := by
      change ((mapImpl prev cl).next m).1 = _
      simp only [mapImpl_next, hres, ← hs1_def, ← hq_def]
    have hm'2 : m'.2 = some q.2 := by
      change ((mapImpl prev cl).next m).2 = _
      simp only [mapImpl_next, hres, ← hq_def]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(mapSpec prev prevSpec cl).obligationQ1_iff]
        change mapStepNested prev cl m m'.1 m'.2
        rw [mapStepNested, iterCallDesc_iff]
        refine ⟨m.prevIter, s1, some v, rfl, hnext_eq, ?_, ?_, ?_⟩
        · simp [hm'1]
        · intro arg harg
          have hv_eq : v = arg := Option.some.inj harg
          subst hv_eq
          rw [callDesc_iff]
          exact ⟨m.closure, v, q.1, q.2, ⟨rfl, rfl⟩, hcall_rel, by simp [hm'1], hm'2⟩
        · intro hnone
          cases hnone
      · rw [(mapSpec prev prevSpec cl).obligationQ2_iff]
        simp [hm'2, hnc]
      · rw [(mapSpec prev prevSpec cl).obligationQ3_iff]
        intro hc
        exact absurd hc hnc
      · rw [(mapSpec prev prevSpec cl).obligationQ4_iff]
        intro _
        exact ⟨q.2, hm'2, by simp [hm'1]⟩
      · rw [(mapSpec prev prevSpec cl).obligationQ5_iff]
        intro hc
        exact absurd hc hnc
    · simp only [mapSpec_leadsto, hm'1]
      refine ⟨hnext_lead, ?_⟩
      have hlenProd' : (m.produced ++ [q.2]).length = (prevSpec.produced s1).length := by
        simp [hprod_prev, hlenProd]
      have hlenSt' : (m.st ++ [(q.1, s1)]).length = (m.produced ++ [q.2]).length + 1 := by
        simp [hlenSt]
      have hlenSt_app : (m.st ++ [(q.1, s1)]).length = m.st.length + 1 := by simp
      have hlenProd_app : (m.produced ++ [q.2]).length = m.produced.length + 1 := by simp
      refine ⟨hlenProd', hlenSt', ⟨[(q.1, s1)], rfl⟩, ?_, ?_⟩
      · simp
      · intro idx hidx
        have hidx_le : idx ≤ m.produced.length := by
          simp only [List.length_append, List.length_singleton] at hidx
          omega
        by_cases hlt : idx < m.produced.length
        · have hst_idx : (m.st ++ [(q.1, s1)])[idx]'(by omega) = m.st[idx]'(by omega) :=
            List.getElem_append_left (by omega)
          have hst_succ : (m.st ++ [(q.1, s1)])[idx + 1]'(by omega) =
              m.st[idx + 1]'(by omega) :=
            List.getElem_append_left (by omega)
          have hprev_idx : (prevSpec.produced s1)[idx]'(hlenProd' ▸ hidx) =
              (prevSpec.produced m.prevIter)[idx]'(hlenProd ▸ hlt) := by
            simp only [hprod_prev]
            exact List.getElem_append_left (by omega)
          have hm_idx : (m.produced ++ [q.2])[idx]'hidx = m.produced[idx]'hlt :=
            List.getElem_append_left hlt
          simpa only [hst_idx, hst_succ, hprev_idx, hm_idx] using htrace idx hlt
        · have hidx_eq : idx = m.produced.length := by omega
          subst hidx_eq
          have hst_last : (m.st ++ [(q.1, s1)])[m.produced.length]'(by omega) =
              (m.closure, m.prevIter) := by
            rw [List.getElem_append_left (by omega)]
            have hne : m.st ≠ [] := by intro h; rw [h] at hlenSt; simp at hlenSt
            have hget : m.st[m.produced.length]'(by omega) = m.st.getLast hne := by
              rw [← List.getElem_length_sub_one_eq_getLast
                (by omega : m.st.length - 1 < m.st.length)]
              congr 1
              omega
            exact hget.trans hlast
          have hst_new : (m.st ++ [(q.1, s1)])[m.produced.length + 1]'(by omega) = (q.1, s1) := by
            rw [List.getElem_append_right (by omega)]
            simp [hlenSt]
          have hprev_new : (prevSpec.produced s1)[m.produced.length]'(hlenProd' ▸ hidx) = v := by
            simp only [hprod_prev]
            rw [List.getElem_append_right (by omega)]
            simp [hlenProd]
          have hm_new : (m.produced ++ [q.2])[m.produced.length]'hidx = q.2 := by
            rw [List.getElem_append_right (le_refl _)]
            simp
          rw [iterCallDesc_iff]
          refine ⟨m.prevIter, s1, some v, ?_, hnext_eq, ?_, ?_, ?_⟩
          · simp [hst_last]
          · simp [hst_new]
          · simp [hprev_new]
          · rw [callDesc_iff]
            exact ⟨m.closure, v, q.1, q.2, ⟨by simp [hst_last], by simp [hprev_new]⟩, hcall_rel,
              by simp [hst_new], by simp [hm_new]⟩

/-- Compositional verification of `Map<I, F>` (`main.tex:649-708`): for ANY stationary verified
predecessor iterator `prev` and ANY total stateful closure `cl` (`∀ f a, cl.pre f a`), `Map` is
a verified iterator without inspecting or re-verifying the predecessor. -/
public theorem map_validIter
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    (hv : prevSpec.ValidIter prev)
    (hstat : prev.IsStationaryOnCompleted prevSpec.completed prevSpec.Valid)
    (htotal : ∀ f a, cl.pre f a) :
    (mapSpec prev prevSpec cl).ValidIter (mapImpl prev cl) where
  leadsto_trans := fun {m₁ m₂ m₃} h₁₂ h₂₃ =>
    ⟨hv.leadsto_trans h₁₂.1 h₂₃.1, mapTraceLeadsto_trans h₁₂.2 h₂₃.2⟩
  leadsto_valid_right := fun {m₁ m₂} h => by
    rw [(mapSpec prev prevSpec cl).valid_iff]
    rcases h.2 with ⟨hlenProd, hlenSt, _, hlast, htrace⟩
    exact ⟨(prevSpec.valid_iff _).mp (hv.leadsto_valid_right h.1),
      hlenProd, hlenSt, List.prefix_refl _, hlast, htrace⟩
  next_obligations := fun m hm =>
    (map_next_preserves_with_pre hv hstat hm (fun v _ => htotal m.closure v)).1
  next_leadsto := fun m hm =>
    (map_next_preserves_with_pre hv hstat hm (fun v _ => htotal m.closure v)).2

/-- `Map<I, F>` preserves completion stationarity, enabling arbitrary compositional chains
`Map(Map(...))`. -/
public theorem map_stationary
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    (hv : prevSpec.ValidIter prev)
    (hstat : prev.IsStationaryOnCompleted prevSpec.completed prevSpec.Valid) :
    (mapImpl prev cl).IsStationaryOnCompleted
      (mapSpec prev prevSpec cl).completed (mapSpec prev prevSpec cl).Valid := by
  rw [(mapImpl prev cl).isStationaryOnCompleted_iff]
  intro m hm hc
  rw [(mapSpec prev prevSpec cl).valid_iff] at hm
  have hprev_valid : prevSpec.Valid m.prevIter := (prevSpec.valid_iff _).mpr hm.1
  have hr : (prev.next m.prevIter).2 = none :=
    (hv.next_obligations m.prevIter hprev_valid).result_none_of_completed hc
  have hfst : (prev.next m.prevIter).1 = m.prevIter := hstat.next_fst hprev_valid hc
  simp only [mapImpl_next, hr, hfst]

/-- `Map<I, F>` inherits a termination measure from its predecessor iterator. -/
@[expose]
public def mapTerminationMeasure
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid) :
    (mapImpl prev cl).HasTerminationMeasure
      (mapSpec prev prevSpec cl).completed (mapSpec prev prevSpec cl).Valid where
  measure m := hm.measure m.prevIter
  decreases := fun m hmv hnc => by
    rw [(mapSpec prev prevSpec cl).valid_iff] at hmv
    have hprev_valid : prevSpec.Valid m.prevIter := (prevSpec.valid_iff _).mpr hmv.1
    obtain ⟨v, hres, _⟩ := (hv.next_obligations m.prevIter hprev_valid).exists_some_of_not_completed
      hnc
    have hlt := hm.decreases m.prevIter hprev_valid hnc
    simpa [mapImpl_next, hres] using hlt

/-- Formula for `mapTerminationMeasure.measure`. -/
@[simp]
public theorem mapTerminationMeasure_measure
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (m : MapState I F ItemB) :
    (mapTerminationMeasure (cl := cl) hv hm).measure m = hm.measure m.prevIter :=
  rfl

/-- Extraction of `List.IsChainFromTo` witnesses from Section 5.3's ghost state trace `st`
(`main.tex:692-707`): starting from `m₀` with `m₀.st = [(m₀.closure, m₀.prevIter)]`, any state
`m_c` satisfying `mapTraceLeadsto prev prevSpec cl m₀ m_c` yields a closure-call chain on
`m_c.st.map Prod.fst` from `m₀.closure` to `m_c.closure` and a predecessor-step chain on
`m_c.st.map Prod.snd` from `m₀.prevIter` to `m_c.prevIter`. -/
public theorem mapTraceLeadsto_to_chains
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    {m₀ m_c : MapState I F ItemB}
    (hst₀ : m₀.st = [(m₀.closure, m₀.prevIter)])
    (htrace : mapTraceLeadsto prev prevSpec cl m₀ m_c) :
    (m_c.st.map Prod.fst).IsChainFromTo (fun f f' => ∃ a r, cl.callRel f a f' r)
      m₀.closure m_c.closure ∧
    (m_c.st.map Prod.snd).IsChainFromTo (fun s s' => (prev.next s).1 = s')
      m₀.prevIter m_c.prevIter := by
  rcases htrace with ⟨hlenProd, hlenSt, hpref, hlast, hstep⟩
  have hne : m_c.st ≠ [] := by
    intro h
    rw [h] at hlenSt
    simp at hlenSt
  have hhead : m_c.st.head hne = (m₀.closure, m₀.prevIter) := by
    rcases hpref with ⟨t, ht⟩
    rw [hst₀] at ht
    simp [← ht]
  have hchain_fst : (m_c.st.map Prod.fst).IsChain (fun f f' => ∃ a r, cl.callRel f a f' r) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    have hi_prod : i < m_c.produced.length := by omega
    rcases (iterCallDesc_iff _ _ _).mp (hstep i hi_prod) with
      ⟨s_pre, s_post, prev_res, hs_pre, _, _, _, hcl⟩
    rcases (callDesc_iff _ _ _).mp hcl with
      ⟨f_pre, arg, f_post, cl_res, ⟨hf_pre, _⟩, hrel, hf_post, _⟩
    simp only [List.getElem_map]
    exact ⟨arg, cl_res, by simpa [hf_pre, hf_post] using hrel⟩
  have hchain_snd : (m_c.st.map Prod.snd).IsChain (fun s s' => (prev.next s).1 = s') := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    have hi_prod : i < m_c.produced.length := by omega
    rcases (iterCallDesc_iff _ _ _).mp (hstep i hi_prod) with
      ⟨s_pre, s_post, prev_res, hs_pre, hnext, hs_post, _, _⟩
    simp only [List.getElem_map]
    have h1 : (prev.next s_pre).1 = s_post := congrArg Prod.fst hnext
    simpa [hs_pre, hs_post] using h1
  have hne_fst : m_c.st.map Prod.fst ≠ [] := by simp [hne]
  have hne_snd : m_c.st.map Prod.snd ≠ [] := by simp [hne]
  refine ⟨⟨hchain_fst, hne_fst, ?_, ?_⟩, ⟨hchain_snd, hne_snd, ?_, ?_⟩⟩
  · rw [List.head_map, hhead]
  · rw [List.getLast_map, hlast]
  · rw [List.head_map, hhead]
  · rw [List.getLast_map, hlast]

/-- Bridge theorem from Section 5.3 (`main.tex:692-707, 738`) to Section 3.4 (`main.tex:329`):
`mapTraceLeadsto` starting from `m₀` (with `m₀.st = [(m₀.closure, m₀.prevIter)]` and
`prevSpec.Valid m₀.prevIter`) entails BOTH the predecessor's `prevSpec.leadsto` AND the closure's
history invariant `cl.histInv m₀.closure m_c.closure`. -/
public theorem mapTraceLeadsto_implies_prev_and_histInv
    {I : Type u} {F : Type v} {ItemA : Type w} {ItemB : Type z}
    {prev : IterImpl I ItemA} {prevSpec : IteratorSpec I ItemA} {cl : ClosureSpec F ItemA ItemB}
    (hv : prevSpec.ValidIter prev)
    {m₀ m_c : MapState I F ItemB}
    (hs₀ : prevSpec.Valid m₀.prevIter)
    (hst₀ : m₀.st = [(m₀.closure, m₀.prevIter)])
    (htrace : mapTraceLeadsto prev prevSpec cl m₀ m_c) :
    prevSpec.leadsto m₀.prevIter m_c.prevIter ∧ cl.histInv m₀.closure m_c.closure := by
  rcases mapTraceLeadsto_to_chains hst₀ htrace with ⟨hcf, hcs⟩
  have hhist : cl.histInv m₀.closure m_c.closure := closure_chain_histInv cl hcf
  have hrt := hcs.reflTransGen
  suffices hgen : ∀ s_end : I,
      Relation.ReflTransGen (fun s s' => (prev.next s).1 = s') m₀.prevIter s_end →
      prevSpec.Valid s_end ∧ prevSpec.leadsto m₀.prevIter s_end from
    ⟨(hgen m_c.prevIter hrt).2, hhist⟩
  intro s_end hrt'
  induction hrt' with
  | refl => exact ⟨hs₀, (prevSpec.valid_iff _).mp hs₀⟩
  | @tail b c _ hbc ih =>
    have hlead_bc : prevSpec.leadsto b c := by
      rw [← hbc]
      exact hv.next_leadsto b ih.1
    exact ⟨hv.leadsto_valid_right hlead_bc, hv.leadsto_trans ih.2 hlead_bc⟩

/-! ### Formalization-Note Counterexample: Non-Stationary Predecessor (`main.tex:692-707`) -/

/-- Counterexample iterator state that is already completed (`produced = []`), satisfies `Q₁`–`Q₅`
and global `LeadsToWellFormed`, yet mutates an internal counter `ticks` on post-completion `next`
calls. -/
@[ext]
public structure NonStatIterState where
  /-- Number of post-completion `next` calls observed. -/
  ticks : ℕ

/-- Implementation of the non-stationary completed iterator (`ticks ↦ ticks + 1`, returning
`none`). -/
@[expose, simps]
public def nonStatIterImpl : IterImpl NonStatIterState ℤ where
  next s := (⟨s.ticks + 1⟩, none)

/-- Specification of the non-stationary completed iterator satisfying global `LeadsToWellFormed`
and `Q₁`–`Q₅`. -/
@[expose, simps]
public def nonStatIterSpec : IteratorSpec NonStatIterState ℤ where
  produced _ := []
  completed _ := True
  step s s' r := s'.ticks = s.ticks + 1 ∧ r = none
  leadsto s s' := s.ticks ≤ s'.ticks

/-- `nonStatIterImpl` is a globally well-formed verified iterator satisfying `Q₁`–`Q₅`. -/
public theorem nonStatIter_validIter : nonStatIterSpec.ValidIter nonStatIterImpl := by
  refine nonStatIterSpec.validIter_of_global nonStatIterImpl ?_ (fun {_ _ _} => le_trans) ?_
  · refine nonStatIterSpec.leadsToWellFormed_of_refl_trans_step (fun _ => le_refl _)
      (fun _ _ _ => le_trans) ?_
    intro s s' r hstep
    simp only [nonStatIterSpec_step] at hstep
    simp only [nonStatIterSpec_leadsto]
    omega
  · intro s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [nonStatIterSpec.obligationQ1_iff]
      exact ⟨rfl, rfl⟩
    · rw [nonStatIterSpec.obligationQ2_iff]
      simp
    · rw [nonStatIterSpec.obligationQ3_iff]
      intro _
      rfl
    · rw [nonStatIterSpec.obligationQ4_iff]
      intro hnc
      exact absurd trivial hnc
    · rw [nonStatIterSpec.obligationQ5_iff]
      intro _
      trivial

/-- Formalization-note counterexample (`main.tex:692-707`): without requiring completion
stationarity (`IsStationaryOnCompleted`) on the predecessor iterator, a valid predecessor
satisfying `Q₁`–`Q₅` and global `LeadsToWellFormed` breaks Section 5.3's `mapTraceLeadsto`
(`i_p.st.is_prefix_of(i_c.st) ∧ i_c.st.len() == i_c.produced().len() + 1 ∧ i_c.st.last() ===
(i_c.f, i_c.prev_iter)`) after a single post-completion call to `Map.next`. -/
public theorem map_leadsto_nonstationary_counterexample :
    let idCl : ClosureSpec PUnit ℤ ℤ :=
      ClosureSpec.ofTotal (fun _ x => (PUnit.unit, x)) (fun _ x _ r => r = x) (fun _ _ => True)
        (fun _ _ => rfl) (fun _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
    let m₀ : MapState NonStatIterState PUnit ℤ := MapState.new ⟨0⟩ PUnit.unit
    nonStatIterSpec.ValidIter nonStatIterImpl ∧
    (mapSpec nonStatIterImpl nonStatIterSpec idCl).Valid m₀ ∧
    ∀ st' : List (PUnit × NonStatIterState),
      let m' : MapState NonStatIterState PUnit ℤ :=
        ⟨(nonStatIterImpl.next m₀.prevIter).1, m₀.closure, m₀.produced, st'⟩
      ¬ mapTraceLeadsto nonStatIterImpl nonStatIterSpec idCl m₀ m' := by
  intro idCl m₀
  refine ⟨nonStatIter_validIter, map_new_valid (by rw [nonStatIterSpec.valid_iff]; exact le_refl 0)
    rfl, ?_⟩
  intro st' m' htrace
  rcases htrace with ⟨_, hlenSt, hpref, hlast, _⟩
  have hlen1 : st'.length = 1 := by simpa [m', m₀] using hlenSt
  rcases hpref with ⟨t, ht⟩
  have ht_nil : t = [] := by
    have hlen_sum : 1 + t.length = 1 := by
      have h := congrArg List.length ht
      simpa [m', m₀, hlen1] using h
    exact List.length_eq_zero_iff.mp (by omega)
  have hst'_eq : st' = [(PUnit.unit, ⟨0⟩)] := by
    simpa [m', m₀, ht_nil] using ht.symm
  simp [m', m₀, hst'_eq] at hlast

/-! ### The Generic `Filter<I, F>` Iterator Adapter (Sections 1, 3.1, 5.1, Table 1) -/

/-- Pure predicate lifted to a stateless `ClosureSpec PUnit Item Bool`. -/
@[expose]
public def purePredClosure {Item : Type w} (p : Item → Bool) :
    ClosureSpec PUnit Item Bool :=
  ClosureSpec.ofTotal
    (fun _ x => (PUnit.unit, p x))
    (fun _ x _ b => b = p x)
    (fun _ _ => True)
    (fun _ _ => rfl)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ => trivial)

/-- Snapshot state of the `Filter<I, F>` adapter (`main.tex:261, 551`, Table 1 `filter.vpr`). -/
@[ext]
public structure FilterState (I : Type u) (F : Type v) (Item : Type w) where
  /-- Wrapped predecessor iterator state. -/
  prevIter : I
  /-- Predicate closure state. -/
  closure : F
  /-- Ghost sequence of accepted elements yielded so far. -/
  produced : List Item

namespace FilterState

/-- Constructor `Filter::new(prev_iter, f)`. -/
@[expose, simps]
public def new {I : Type u} {F : Type v} {Item : Type w} (prevIter : I) (closure : F) :
    FilterState I F Item where
  prevIter := prevIter
  closure := closure
  produced := []

end FilterState

/-- Bounded loop implementing `Filter::next` (`main.tex:261`): repeatedly invokes `prev.next` and
the predicate closure `cl` until either an accepted element is found, `prev` completes, or `fuel`
is exhausted. -/
@[expose]
public def filterStepAux {I : Type u} {F : Type v} {Item : Type w}
    (prev : IterImpl I Item) (cl : ClosureSpec F Item Bool) :
    ℕ → I → F → I × F × Option Item
  | 0, s, f => (s, f, none)
  | fuel + 1, s, f =>
    let p := prev.next s
    match p.2 with
    | none => (p.1, f, none)
    | some v =>
      let q := cl.call f v
      if q.2 then
        (p.1, q.1, some v)
      else
        filterStepAux prev cl fuel p.1 q.1

/-- Operational `next` implementation for `Filter<I, F>` over a terminating iterator using fuel
`hm.measure m.prevIter + 1`. -/
@[expose, simps]
public def filterImpl {I : Type u} {F : Type v} {Item : Type w}
    (prev : IterImpl I Item) (prevSpec : IteratorSpec I Item)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (cl : ClosureSpec F Item Bool) :
    IterImpl (FilterState I F Item) Item where
  next m :=
    let res := filterStepAux prev cl (hm.measure m.prevIter + 1) m.prevIter m.closure
    match res.2.2 with
    | some v => (⟨res.1, res.2.1, m.produced ++ [v]⟩, some v)
    | none => (⟨res.1, res.2.1, m.produced⟩, none)

/-- Specification of `Filter<I, F>`: `completed` holds iff the bounded search returns `none`
(equivalently, no remaining elements satisfy the closure before `prev` completes), and `leadsto`
combines `prevSpec.leadsto`, `cl.histInv`, and prefix monotonicity of `produced`. -/
@[expose, simps]
public def filterSpec {I : Type u} {F : Type v} {Item : Type w}
    (prev : IterImpl I Item) (prevSpec : IteratorSpec I Item)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (cl : ClosureSpec F Item Bool) :
    IteratorSpec (FilterState I F Item) Item where
  produced m := m.produced
  completed m := (filterStepAux prev cl (hm.measure m.prevIter + 1) m.prevIter m.closure).2.2 = none
  step m_p m_c r :=
    prevSpec.leadsto m_p.prevIter m_c.prevIter ∧
    cl.histInv m_p.closure m_c.closure ∧
    (r = none → prevSpec.completed m_c.prevIter)
  leadsto m_p m_c :=
    prevSpec.leadsto m_p.prevIter m_c.prevIter ∧
    cl.histInv m_p.closure m_c.closure ∧
    m_p.produced <+: m_c.produced

private theorem filterStepAux_props {I : Type u} {F : Type v} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (cl : ClosureSpec F Item Bool)
    (htotal : ∀ f a, cl.pre f a) :
    ∀ (fuel : ℕ) (s : I) (f : F),
      prevSpec.Valid s → hm.measure s < fuel →
      let res := filterStepAux prev cl fuel s f
      prevSpec.Valid res.1 ∧
      prevSpec.leadsto s res.1 ∧
      cl.histInv f res.2.1 ∧
      (res.2.2 = none → prevSpec.completed res.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s f _ hlt
    omega
  | succ fuel ih =>
    intro s f hs hlt
    simp only [filterStepAux]
    have hob := hv.next_obligations s hs
    have hlead1 := hv.next_leadsto s hs
    have hs1 := hv.leadsto_valid_right hlead1
    cases hres : (prev.next s).2 with
    | none =>
      have hcomp : prevSpec.completed s := by
        have h := hob
        rw [hres] at h
        exact h.completed_of_none
      have hcomp1 : prevSpec.completed (prev.next s).1 :=
        (prevSpec.obligationQ5_iff _ _).mp hob.q5 hcomp
      exact ⟨hs1, hlead1, cl.histInv_refl f, fun _ => hcomp1⟩
    | some v =>
      have hnc : ¬ prevSpec.completed s := by
        have h := hob
        rw [hres] at h
        exact h.not_completed_of_some
      have hcl_hist : cl.histInv f (cl.call f v).1 :=
        cl.histInv_of_post (htotal f v) (cl.call_sound f v (htotal f v))
      by_cases hkeep : (cl.call f v).2 = true
      · simp only [hkeep, ↓reduceIte]
        exact ⟨hs1, hlead1, hcl_hist, fun h => by cases h⟩
      · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
        have hdec : hm.measure (prev.next s).1 < hm.measure s := hm.decreases s hs hnc
        rcases ih (prev.next s).1 (cl.call f v).1 hs1 (by omega) with
          ⟨hs2, hlead2, hcl2, hnone2⟩
        exact ⟨hs2, hv.leadsto_trans hlead1 hlead2, cl.histInv_trans hcl_hist hcl2, hnone2⟩

private theorem filterStepAux_completed {I : Type u} {F : Type v} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (cl : ClosureSpec F Item Bool)
    {fuel : ℕ} (hfuel : 0 < fuel) {s : I} (hs : prevSpec.Valid s)
    (hcomp : prevSpec.completed s) (f : F) :
    filterStepAux prev cl fuel s f = ((prev.next s).1, f, none) := by
  cases fuel with
  | zero => omega
  | succ k =>
    have hnone : (prev.next s).2 = none :=
      (hv.next_obligations s hs).result_none_of_completed hcomp
    simp [filterStepAux, hnone]

/-- `FilterState.new s₀ f₀` is valid whenever `prevSpec.Valid s₀`. -/
public theorem filter_new_valid {I : Type u} {F : Type v} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    {hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid}
    {cl : ClosureSpec F Item Bool}
    {s₀ : I} {f₀ : F} (hs₀ : prevSpec.Valid s₀) :
    (filterSpec prev prevSpec hm cl).Valid (FilterState.new s₀ f₀) := by
  rw [(filterSpec prev prevSpec hm cl).valid_iff]
  exact ⟨(prevSpec.valid_iff s₀).mp hs₀, cl.histInv_refl f₀, List.prefix_refl _⟩

/-- Compositional verification of `Filter<I, F>` (`main.tex:261, 551`, Table 1): for any
terminating verified predecessor iterator and total stateful predicate closure, `Filter` satisfies
`Q₁`–`Q₅` and preserves `leadsto`. -/
public theorem filter_validIter {I : Type u} {F : Type v} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (cl : ClosureSpec F Item Bool)
    (htotal : ∀ f a, cl.pre f a) :
    (filterSpec prev prevSpec hm cl).ValidIter (filterImpl prev prevSpec hm cl) where
  leadsto_trans := fun {m₁ m₂ m₃} h₁₂ h₂₃ =>
    ⟨hv.leadsto_trans h₁₂.1 h₂₃.1, cl.histInv_trans h₁₂.2.1 h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩
  leadsto_valid_right := fun {m₁ m₂} h => by
    rw [(filterSpec prev prevSpec hm cl).valid_iff]
    exact ⟨(prevSpec.valid_iff _).mp (hv.leadsto_valid_right h.1),
      cl.histInv_refl _, List.prefix_refl _⟩
  next_obligations := fun m hm_valid => by
    rw [(filterSpec prev prevSpec hm cl).valid_iff] at hm_valid
    have hs : prevSpec.Valid m.prevIter := (prevSpec.valid_iff _).mpr hm_valid.1
    have haux := filterStepAux_props hv hm cl htotal (hm.measure m.prevIter + 1)
      m.prevIter m.closure hs (Nat.lt_succ_self _)
    set res := filterStepAux prev cl (hm.measure m.prevIter + 1) m.prevIter m.closure with hres_def
    cases hr : res.2.2 with
    | none =>
      have hcomp_post : prevSpec.completed res.1 := haux.2.2.2 hr
      have haux_post := filterStepAux_completed hv cl
        (fuel := hm.measure res.1 + 1) (Nat.succ_pos _) haux.1 hcomp_post res.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(filterSpec prev prevSpec hm cl).obligationQ1_iff]
        simp only [filterImpl_next, ← hres_def, hr, filterSpec_step]
        exact ⟨haux.2.1, haux.2.2.1, fun _ => hcomp_post⟩
      · rw [(filterSpec prev prevSpec hm cl).obligationQ2_iff]
        simp [filterImpl_next, ← hres_def, hr]
      · rw [(filterSpec prev prevSpec hm cl).obligationQ3_iff]
        intro _
        simp [filterImpl_next, ← hres_def, hr]
      · rw [(filterSpec prev prevSpec hm cl).obligationQ4_iff]
        intro hnc
        exact absurd hr hnc
      · rw [(filterSpec prev prevSpec hm cl).obligationQ5_iff]
        intro _
        simp [filterImpl_next, ← hres_def, hr, haux_post]
    | some v =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(filterSpec prev prevSpec hm cl).obligationQ1_iff]
        simp only [filterImpl_next, ← hres_def, hr, filterSpec_step]
        exact ⟨haux.2.1, haux.2.2.1, fun h => by cases h⟩
      · rw [(filterSpec prev prevSpec hm cl).obligationQ2_iff]
        simp [filterImpl_next, ← hres_def, hr]
      · rw [(filterSpec prev prevSpec hm cl).obligationQ3_iff]
        intro hc
        change res.2.2 = none at hc
        rw [hr] at hc
        cases hc
      · rw [(filterSpec prev prevSpec hm cl).obligationQ4_iff]
        intro _
        exact ⟨v, by simp [filterImpl_next, ← hres_def, hr],
          by simp [filterImpl_next, ← hres_def, hr]⟩
      · rw [(filterSpec prev prevSpec hm cl).obligationQ5_iff]
        intro hc
        change res.2.2 = none at hc
        rw [hr] at hc
        cases hc
  next_leadsto := fun m hm_valid => by
    rw [(filterSpec prev prevSpec hm cl).valid_iff] at hm_valid
    have hs : prevSpec.Valid m.prevIter := (prevSpec.valid_iff _).mpr hm_valid.1
    have haux := filterStepAux_props hv hm cl htotal (hm.measure m.prevIter + 1)
      m.prevIter m.closure hs (Nat.lt_succ_self _)
    set res := filterStepAux prev cl (hm.measure m.prevIter + 1) m.prevIter m.closure with hres_def
    cases hr : res.2.2 with
    | none =>
      simp only [filterImpl_next, ← hres_def, hr, filterSpec_leadsto]
      exact ⟨haux.2.1, haux.2.2.1, List.prefix_refl _⟩
    | some v =>
      simp only [filterImpl_next, ← hres_def, hr, filterSpec_leadsto]
      exact ⟨haux.2.1, haux.2.2.1, ⟨[v], rfl⟩⟩

/-- For a pure predicate `p : Item → Bool`, each step of `filterStepAux` preserves the invariant
`produced = (prevSpec.produced prevIter).filter p`. -/
private theorem filterStepAux_pure_produced {I : Type u} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (p : Item → Bool) :
    ∀ (fuel : ℕ) (s : I) (acc : List Item),
      prevSpec.Valid s → hm.measure s < fuel → acc = (prevSpec.produced s).filter p →
      let res := filterStepAux prev (purePredClosure p) fuel s PUnit.unit
      (acc ++ res.2.2.toList) = (prevSpec.produced res.1).filter p := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ _ hlt _
    omega
  | succ fuel ih =>
    intro s acc hs hlt hacc
    simp only [filterStepAux]
    have hob := hv.next_obligations s hs
    have hlead1 := hv.next_leadsto s hs
    have hs1 := hv.leadsto_valid_right hlead1
    have hprod1 := hob.produced_eq_append_toList
    cases hres : (prev.next s).2 with
    | none =>
      simp [hprod1, hres, hacc]
    | some v =>
      have hnc : ¬ prevSpec.completed s := by
        have h := hob
        rw [hres] at h
        exact h.not_completed_of_some
      have hfilt : (prevSpec.produced (prev.next s).1).filter p =
          acc ++ ([v].filter p) := by
        rw [hprod1, hres, Option.toList_some, List.filter_append, ← hacc]
      by_cases hp : p v = true
      · simp [purePredClosure, hp, hfilt]
      · have hp' : p v = false := Bool.eq_false_iff.mpr hp
        have hdec : hm.measure (prev.next s).1 < hm.measure s := hm.decreases s hs hnc
        have hacc1 : acc = (prevSpec.produced (prev.next s).1).filter p := by
          simp [hfilt, hp']
        simpa [purePredClosure, hp'] using
          ih (prev.next s).1 acc hs1 (by omega) hacc1

/-- Exact produced-sequence theorem for pure-predicate `Filter` (`main.tex:130, 261`): after any
`n` calls to `next`, `produced = (prevSpec.produced prevIter).filter p`, and once `Filter` reaches
completion, `prevSpec.completed prevIter` holds. -/
public theorem filter_pure_stepN_produced {I : Type u} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (p : Item → Bool) {s₀ : I} (hs₀ : prevSpec.Valid s₀) (hprod₀ : prevSpec.produced s₀ = [])
    (n : ℕ) :
    let mₙ := ((filterImpl prev prevSpec hm (purePredClosure p)).stepN n
      (FilterState.new s₀ PUnit.unit)).1
    mₙ.produced = (prevSpec.produced mₙ.prevIter).filter p := by
  suffices hgen : ∀ (k : ℕ) (m : FilterState I PUnit Item),
      (filterSpec prev prevSpec hm (purePredClosure p)).Valid m →
      m.produced = (prevSpec.produced m.prevIter).filter p →
      let mₖ := ((filterImpl prev prevSpec hm (purePredClosure p)).stepN k m).1
      mₖ.produced = (prevSpec.produced mₖ.prevIter).filter p by
    exact hgen n (FilterState.new s₀ PUnit.unit) (filter_new_valid hs₀) (by simp [hprod₀])
  intro k
  induction k with
  | zero =>
    intro m _ hprod
    exact hprod
  | succ k ih =>
    intro m hm_valid hprod
    rw [IterImpl.stepN_succ]
    have hf := filter_validIter hv hm (purePredClosure p) (fun _ _ => trivial)
    have hvalid1 : (filterSpec prev prevSpec hm (purePredClosure p)).Valid
        ((filterImpl prev prevSpec hm (purePredClosure p)).next m).1 :=
      hf.leadsto_valid_right (hf.next_leadsto m hm_valid)
    have hs : prevSpec.Valid m.prevIter := by
      rw [(filterSpec prev prevSpec hm (purePredClosure p)).valid_iff] at hm_valid
      exact (prevSpec.valid_iff _).mpr hm_valid.1
    have hstep := filterStepAux_pure_produced hv hm p (hm.measure m.prevIter + 1)
      m.prevIter m.produced hs (Nat.lt_succ_self _) hprod
    have hprod1 :
        ((filterImpl prev prevSpec hm (purePredClosure p)).next m).1.produced =
        (prevSpec.produced
          ((filterImpl prev prevSpec hm (purePredClosure p)).next m).1.prevIter).filter p := by
      have hcl_eq : m.closure = PUnit.unit := rfl
      simp only [filterImpl_next, hcl_eq]
      cases hres : (filterStepAux prev (purePredClosure p) (hm.measure m.prevIter + 1)
        m.prevIter PUnit.unit).2.2 with
      | none =>
        dsimp only at hstep
        rw [hres] at hstep
        simpa using hstep
      | some v =>
        dsimp only at hstep
        rw [hres] at hstep
        simpa using hstep
    exact ih _ hvalid1 hprod1

/-- `Filter` inherits a termination measure from its predecessor: every non-completed call to
`filterImpl.next` strictly decreases `hm.measure m.prevIter`. -/
@[expose]
public def filterTerminationMeasure {I : Type u} {F : Type v} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (cl : ClosureSpec F Item Bool) :
    (filterImpl prev prevSpec hm cl).HasTerminationMeasure
      (filterSpec prev prevSpec hm cl).completed (filterSpec prev prevSpec hm cl).Valid where
  measure m := hm.measure m.prevIter
  decreases := fun m hmv hnc => by
    rw [(filterSpec prev prevSpec hm cl).valid_iff] at hmv
    have hs : prevSpec.Valid m.prevIter := (prevSpec.valid_iff _).mpr hmv.1
    suffices haux : ∀ (fuel : ℕ) (s : I) (f : F),
        prevSpec.Valid s → hm.measure s < fuel →
        (filterStepAux prev cl fuel s f).2.2 ≠ none →
        hm.measure (filterStepAux prev cl fuel s f).1 < hm.measure s by
      have hlt := haux (hm.measure m.prevIter + 1) m.prevIter m.closure hs (Nat.lt_succ_self _) hnc
      cases hr : (filterStepAux prev cl (hm.measure m.prevIter + 1) m.prevIter m.closure).2.2 with
      | none => exact absurd hr hnc
      | some v => simpa [filterImpl_next, hr] using hlt
    intro fuel
    induction fuel with
    | zero =>
      intro s f _ hlt _
      omega
    | succ fuel ih =>
      intro s f hs' hlt hne
      simp only [filterStepAux] at hne ⊢
      have hob := hv.next_obligations s hs'
      have hs1 := hv.leadsto_valid_right (hv.next_leadsto s hs')
      cases hres : (prev.next s).2 with
      | none =>
        simp [hres] at hne
      | some v =>
        have hnc_s : ¬ prevSpec.completed s := by
          have h := hob
          rw [hres] at h
          exact h.not_completed_of_some
        have hdec : hm.measure (prev.next s).1 < hm.measure s := hm.decreases s hs' hnc_s
        by_cases hkeep : (cl.call f v).2 = true
        · simpa [hres, hkeep] using hdec
        · simp only [hres, hkeep, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          exact lt_trans (ih (prev.next s).1 (cl.call f v).1 hs1 (by omega) hne) hdec

/-- Formula for `filterTerminationMeasure.measure`. -/
@[simp]
public theorem filterTerminationMeasure_measure {I : Type u} {F : Type v} {Item : Type w}
    {prev : IterImpl I Item} {prevSpec : IteratorSpec I Item}
    (hv : prevSpec.ValidIter prev)
    (hm : prev.HasTerminationMeasure prevSpec.completed prevSpec.Valid)
    (cl : ClosureSpec F Item Bool) (m : FilterState I F Item) :
    (filterTerminationMeasure hv hm cl).measure m = hm.measure m.prevIter :=
  rfl

/-! ### The Generic `Zip<I₁, I₂>` Iterator Adapter (Table 1 `zip`) -/

/-- Snapshot state of `Zip<I₁, I₂>` pairing elements from two iterators (Table 1 `zip`). -/
@[ext]
public structure ZipState (I₁ : Type u) (I₂ : Type v) (Item₁ : Type w) (Item₂ : Type z) where
  /-- First wrapped iterator state. -/
  left : I₁
  /-- Second wrapped iterator state. -/
  right : I₂
  /-- Ghost sequence of paired elements yielded so far. -/
  produced : List (Item₁ × Item₂)

namespace ZipState

/-- Constructor `Zip::new(left, right)`. -/
@[expose, simps]
public def new {I₁ : Type u} {I₂ : Type v} {Item₁ : Type w} {Item₂ : Type z}
    (left : I₁) (right : I₂) : ZipState I₁ I₂ Item₁ Item₂ where
  left := left
  right := right
  produced := []

end ZipState

/-- Operational `next` implementation for `Zip<I₁, I₂>`: advances `left`; if `left` yields
`some a`, advances `right`; if `right` yields `some b`, yields `some (a, b)`, else `none`. -/
@[expose, simps]
public def zipImpl {I₁ : Type u} {I₂ : Type v} {Item₁ : Type w} {Item₂ : Type z}
    (impl₁ : IterImpl I₁ Item₁) (impl₂ : IterImpl I₂ Item₂) :
    IterImpl (ZipState I₁ I₂ Item₁ Item₂) (Item₁ × Item₂) where
  next z :=
    let p₁ := impl₁.next z.left
    match p₁.2 with
    | none => (⟨p₁.1, z.right, z.produced⟩, none)
    | some a =>
      let p₂ := impl₂.next z.right
      match p₂.2 with
      | none => (⟨p₁.1, p₂.1, z.produced⟩, none)
      | some b => (⟨p₁.1, p₂.1, z.produced ++ [(a, b)]⟩, some (a, b))

/-- Specification of `Zip<I₁, I₂>` (Table 1 `zip`). -/
@[expose, simps]
public def zipSpec {I₁ : Type u} {I₂ : Type v} {Item₁ : Type w} {Item₂ : Type z}
    (spec₁ : IteratorSpec I₁ Item₁) (spec₂ : IteratorSpec I₂ Item₂) :
    IteratorSpec (ZipState I₁ I₂ Item₁ Item₂) (Item₁ × Item₂) where
  produced z := z.produced
  completed z := spec₁.completed z.left ∨ spec₂.completed z.right
  step z_p z_c r :=
    spec₁.leadsto z_p.left z_c.left ∧
    spec₂.leadsto z_p.right z_c.right ∧
    ((∃ a b, r = some (a, b) ∧ spec₁.step z_p.left z_c.left (some a) ∧
      spec₂.step z_p.right z_c.right (some b)) ∨
     (r = none ∧ (spec₁.completed z_p.left ∨ spec₂.completed z_p.right)))
  leadsto z_p z_c :=
    spec₁.leadsto z_p.left z_c.left ∧
    spec₂.leadsto z_p.right z_c.right ∧
    z_c.produced = (spec₁.produced z_c.left).zip (spec₂.produced z_c.right) ∧
    (¬ spec₂.completed z_c.right →
      (spec₁.produced z_c.left).length = (spec₂.produced z_c.right).length) ∧
    (spec₂.completed z_c.right →
      (spec₂.produced z_c.right).length ≤ (spec₁.produced z_c.left).length)

/-- `ZipState.new s₁ s₂` is valid when both predecessors are valid with empty `produced`. -/
public theorem zip_new_valid {I₁ : Type u} {I₂ : Type v} {Item₁ : Type w} {Item₂ : Type z}
    {spec₁ : IteratorSpec I₁ Item₁} {spec₂ : IteratorSpec I₂ Item₂}
    {s₁ : I₁} {s₂ : I₂} (h₁ : spec₁.Valid s₁) (h₂ : spec₂.Valid s₂)
    (hp₁ : spec₁.produced s₁ = []) (hp₂ : spec₂.produced s₂ = []) :
    (zipSpec spec₁ spec₂).Valid (ZipState.new s₁ s₂) := by
  rw [(zipSpec spec₁ spec₂).valid_iff]
  refine ⟨(spec₁.valid_iff s₁).mp h₁, (spec₂.valid_iff s₂).mp h₂, ?_, ?_, ?_⟩
  · simp [hp₁, hp₂]
  · intro _
    simp [hp₁, hp₂]
  · intro _
    simp [hp₁, hp₂]

private theorem zip_append_left_of_length_le {α : Type w} {β : Type z}
    (xs : List α) (ys : List β) (a : α) (hle : ys.length ≤ xs.length) :
    (xs ++ [a]).zip ys = xs.zip ys := by
  induction xs generalizing ys with
  | nil =>
    have hys : ys = [] := List.length_eq_zero_iff.mp (by simpa using hle)
    simp [hys]
  | cons x xs' ih =>
    cases ys with
    | nil => simp
    | cons y ys' =>
      simp only [List.cons_append, List.zip_cons_cons]
      congr 1
      exact ih ys' (by simpa using hle)

private theorem zip_append_singleton_of_length_eq {α : Type w} {β : Type z}
    (xs : List α) (ys : List β) (a : α) (b : β) (heq : xs.length = ys.length) :
    (xs ++ [a]).zip (ys ++ [b]) = xs.zip ys ++ [(a, b)] := by
  induction xs generalizing ys with
  | nil =>
    have hys : ys = [] := List.length_eq_zero_iff.mp (by simpa using heq.symm)
    simp [hys]
  | cons x xs' ih =>
    cases ys with
    | nil => simp at heq
    | cons y ys' =>
      simp only [List.cons_append, List.zip_cons_cons]
      congr 1
      exact ih ys' (by simpa using heq)

/-- Compositional verification of `Zip<I₁, I₂>` (Table 1 `zip`): for any two verified
predecessor iterators, `Zip` satisfies `Q₁`–`Q₅` and preserves `leadsto`, keeping
`produced = prev₁.produced.zip prev₂.produced`. -/
public theorem zip_validIter {I₁ : Type u} {I₂ : Type v} {Item₁ : Type w} {Item₂ : Type z}
    {impl₁ : IterImpl I₁ Item₁} {impl₂ : IterImpl I₂ Item₂}
    {spec₁ : IteratorSpec I₁ Item₁} {spec₂ : IteratorSpec I₂ Item₂}
    (hv₁ : spec₁.ValidIter impl₁) (hv₂ : spec₂.ValidIter impl₂) :
    (zipSpec spec₁ spec₂).ValidIter (zipImpl impl₁ impl₂) where
  leadsto_trans := fun {z₁ z₂ z₃} h₁₂ h₂₃ =>
    ⟨hv₁.leadsto_trans h₁₂.1 h₂₃.1, hv₂.leadsto_trans h₁₂.2.1 h₂₃.2.1, h₂₃.2.2⟩
  leadsto_valid_right := fun {z₁ z₂} h => by
    rw [(zipSpec spec₁ spec₂).valid_iff]
    exact ⟨(spec₁.valid_iff _).mp (hv₁.leadsto_valid_right h.1),
      (spec₂.valid_iff _).mp (hv₂.leadsto_valid_right h.2.1), h.2.2⟩
  next_obligations := fun z hz => by
    rw [(zipSpec spec₁ spec₂).valid_iff] at hz
    have hvL : spec₁.Valid z.left := (spec₁.valid_iff _).mpr hz.1
    have hvR : spec₂.Valid z.right := (spec₂.valid_iff _).mpr hz.2.1
    have hob₁ := hv₁.next_obligations z.left hvL
    have hob₂ := hv₂.next_obligations z.right hvR
    have hlead₁ := hv₁.next_leadsto z.left hvL
    have hlead₂ := hv₂.next_leadsto z.right hvR
    cases hr₁ : (impl₁.next z.left).2 with
    | none =>
      have hc₁ : spec₁.completed z.left := by
        have h := hob₁
        rw [hr₁] at h
        exact h.completed_of_none
      have hc₁' : spec₁.completed (impl₁.next z.left).1 :=
        (spec₁.obligationQ5_iff _ _).mp hob₁.q5 hc₁
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [(zipSpec spec₁ spec₂).obligationQ1_iff]
        simp only [zipImpl_next, hr₁, zipSpec_step]
        exact ⟨hlead₁, hz.2.1, Or.inr ⟨trivial, Or.inl hc₁⟩⟩
      · rw [(zipSpec spec₁ spec₂).obligationQ2_iff]
        simp [zipImpl_next, hr₁, hc₁]
      · rw [(zipSpec spec₁ spec₂).obligationQ3_iff]
        intro _
        simp [zipImpl_next, hr₁]
      · rw [(zipSpec spec₁ spec₂).obligationQ4_iff]
        intro hnc
        exact absurd (Or.inl hc₁) hnc
      · rw [(zipSpec spec₁ spec₂).obligationQ5_iff]
        intro _
        simp [zipImpl_next, hr₁, hc₁']
    | some a =>
      have hnc₁ : ¬ spec₁.completed z.left := by
        have h := hob₁
        rw [hr₁] at h
        exact h.not_completed_of_some
      cases hr₂ : (impl₂.next z.right).2 with
      | none =>
        have hc₂ : spec₂.completed z.right := by
          have h := hob₂
          rw [hr₂] at h
          exact h.completed_of_none
        have hc₂' : spec₂.completed (impl₂.next z.right).1 :=
          (spec₂.obligationQ5_iff _ _).mp hob₂.q5 hc₂
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [(zipSpec spec₁ spec₂).obligationQ1_iff]
          simp only [zipImpl_next, hr₁, hr₂, zipSpec_step]
          exact ⟨hlead₁, hlead₂, Or.inr ⟨trivial, Or.inr hc₂⟩⟩
        · rw [(zipSpec spec₁ spec₂).obligationQ2_iff]
          simp [zipImpl_next, hr₁, hr₂, hc₂]
        · rw [(zipSpec spec₁ spec₂).obligationQ3_iff]
          intro _
          simp [zipImpl_next, hr₁, hr₂]
        · rw [(zipSpec spec₁ spec₂).obligationQ4_iff]
          intro hnc
          exact absurd (Or.inr hc₂) hnc
        · rw [(zipSpec spec₁ spec₂).obligationQ5_iff]
          intro _
          simp [zipImpl_next, hr₁, hr₂, hc₂']
      | some b =>
        have hnc₂ : ¬ spec₂.completed z.right := by
          have h := hob₂
          rw [hr₂] at h
          exact h.not_completed_of_some
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [(zipSpec spec₁ spec₂).obligationQ1_iff]
          simp only [zipImpl_next, hr₁, hr₂, zipSpec_step]
          refine ⟨hlead₁, hlead₂, Or.inl ⟨a, b, rfl, ?_, ?_⟩⟩
          · have h1 := (spec₁.obligationQ1_iff _ _ _).mp hob₁.q1
            simpa [hr₁] using h1
          · have h2 := (spec₂.obligationQ1_iff _ _ _).mp hob₂.q1
            simpa [hr₂] using h2
        · rw [(zipSpec spec₁ spec₂).obligationQ2_iff]
          simp [zipImpl_next, hr₁, hr₂, hnc₁, hnc₂]
        · rw [(zipSpec spec₁ spec₂).obligationQ3_iff]
          rintro (hc₁ | hc₂)
          · exact absurd hc₁ hnc₁
          · exact absurd hc₂ hnc₂
        · rw [(zipSpec spec₁ spec₂).obligationQ4_iff]
          intro _
          exact ⟨(a, b), by simp [zipImpl_next, hr₁, hr₂], by simp [zipImpl_next, hr₁, hr₂]⟩
        · rw [(zipSpec spec₁ spec₂).obligationQ5_iff]
          rintro (hc₁ | hc₂)
          · exact absurd hc₁ hnc₁
          · exact absurd hc₂ hnc₂
  next_leadsto := fun z hz => by
    rw [(zipSpec spec₁ spec₂).valid_iff] at hz
    rcases hz with ⟨hL, hR, hprod_zip, hlen_eq, hlen_le⟩
    have hvL : spec₁.Valid z.left := (spec₁.valid_iff _).mpr hL
    have hvR : spec₂.Valid z.right := (spec₂.valid_iff _).mpr hR
    have hob₁ := hv₁.next_obligations z.left hvL
    have hob₂ := hv₂.next_obligations z.right hvR
    have hlead₁ := hv₁.next_leadsto z.left hvL
    have hlead₂ := hv₂.next_leadsto z.right hvR
    have hp₁ := hob₁.produced_eq_append_toList
    have hp₂ := hob₂.produced_eq_append_toList
    cases hr₁ : (impl₁.next z.left).2 with
    | none =>
      simp only [zipImpl_next, hr₁, zipSpec_leadsto]
      have hp₁' : spec₁.produced (impl₁.next z.left).1 = spec₁.produced z.left := by
        simpa [hr₁] using hp₁
      exact ⟨hlead₁, hR, by rw [hp₁', hprod_zip], fun h => by rw [hp₁']; exact hlen_eq h,
        fun h => by rw [hp₁']; exact hlen_le h⟩
    | some a =>
      have hp₁' : spec₁.produced (impl₁.next z.left).1 = spec₁.produced z.left ++ [a] := by
        simpa [hr₁] using hp₁
      cases hr₂ : (impl₂.next z.right).2 with
      | none =>
        have hc₂ : spec₂.completed z.right := by
          have h := hob₂
          rw [hr₂] at h
          exact h.completed_of_none
        have hc₂' : spec₂.completed (impl₂.next z.right).1 :=
          (spec₂.obligationQ5_iff _ _).mp hob₂.q5 hc₂
        have hp₂' : spec₂.produced (impl₂.next z.right).1 = spec₂.produced z.right := by
          simpa [hr₂] using hp₂
        simp only [zipImpl_next, hr₁, hr₂, zipSpec_leadsto]
        refine ⟨hlead₁, hlead₂, ?_, fun hnc => absurd hc₂' hnc, fun _ => ?_⟩
        · rw [hp₁', hp₂', zip_append_left_of_length_le _ _ a (hlen_le hc₂), hprod_zip]
        · rw [hp₁', hp₂']
          have h := hlen_le hc₂
          simp only [List.length_append, List.length_singleton]
          omega
      | some b =>
        have hnc₂ : ¬ spec₂.completed z.right := by
          have h := hob₂
          rw [hr₂] at h
          exact h.not_completed_of_some
        have hp₂' : spec₂.produced (impl₂.next z.right).1 = spec₂.produced z.right ++ [b] := by
          simpa [hr₂] using hp₂
        have hlen := hlen_eq hnc₂
        simp only [zipImpl_next, hr₁, hr₂, zipSpec_leadsto]
        refine ⟨hlead₁, hlead₂, ?_, fun _ => ?_, fun _ => ?_⟩
        · rw [hp₁', hp₂', zip_append_singleton_of_length_eq _ _ a b hlen, hprod_zip]
        · simp [hp₁', hp₂', hlen]
        · simp [hp₁', hp₂', hlen]

/-- After any `n` calls to `zipImpl.next`, `produced` equals
`(spec₁.produced left).zip (spec₂.produced right)`. -/
public theorem zip_stepN_produced_eq_zip {I₁ : Type u} {I₂ : Type v}
    {Item₁ : Type w} {Item₂ : Type z}
    {impl₁ : IterImpl I₁ Item₁} {impl₂ : IterImpl I₂ Item₂}
    {spec₁ : IteratorSpec I₁ Item₁} {spec₂ : IteratorSpec I₂ Item₂}
    (hv₁ : spec₁.ValidIter impl₁) (hv₂ : spec₂.ValidIter impl₂)
    {s₁ : I₁} {s₂ : I₂} (h₁ : spec₁.Valid s₁) (h₂ : spec₂.Valid s₂)
    (hp₁ : spec₁.produced s₁ = []) (hp₂ : spec₂.produced s₂ = []) (n : ℕ) :
    let zₙ := ((zipImpl impl₁ impl₂).stepN n (ZipState.new s₁ s₂)).1
    zₙ.produced = (spec₁.produced zₙ.left).zip (spec₂.produced zₙ.right) := by
  intro zₙ
  have hlead := (soundness_valid_stepN (zip_validIter hv₁ hv₂)
    (zip_new_valid h₁ h₂ hp₁ hp₂) n).2.1
  exact hlead.2.2.1

end Papers.arxiv_2210_09857
