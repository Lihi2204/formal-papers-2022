module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Atif Mashkoor, Michael
   Leuschel, Alexander Egyed, "Trace Refinement in B and Event-B", arXiv:2207.14043,
   https://arxiv.org/abs/2207.14043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14043.Machine

import Mathlib.Data.List.Dedup

/-!
# BERT Algorithm 1: Trace Refinement for Classical B

This module formalizes Algorithm 1 (`alg:algB`, Section 4.1, `main.tex:205–239`) of *Trace
Refinement in B and Event-B* (`arXiv:2207.14043`), together with its exact soundness and
completeness characterization, its duplicate-trace pruning optimization (Section 4.3,
`main.tex:303`), and its specialization to interleaved B machines `M_A ∥ M_C`.

## Main definitions

- `Papers.arxiv_2207_14043.bertBStep`: one outer-loop iteration of `FindPath` (`alg:algB`,
  lines 224–233).
- `Papers.arxiv_2207_14043.findPathB`: `FindPath(currentTraces, T, M_C)` (`alg:algB`,
  lines 220–237).
- `Papers.arxiv_2207_14043.bertB`: top-level BERT for B starting from `⟨⟨(_, root)⟩⟩`
  (`alg:algB`, line 213).
- `Papers.arxiv_2207_14043.bertBDedup`: variant applying candidate sub-trace deduplication at
  each iteration (Section 4.3, `main.tex:303`).

## Main results

- `mem_bertB_iff`: exact soundness and completeness of Algorithm 1 (`main.tex:205`) — a concrete
  trace `T'` is returned by `bertB` iff `IsBTraceRefinement ltsC sub root T T'`.
- `bertB_eq_nil_iff`: `bertB` returns `[]` (reporting "Trace could not be translated", line 215)
  iff no valid B trace refinement exists.
- `bertB_validTrace`, `bertB_length_eq`, `bertB_preserves_ops_and_sub`: Section 3.1 properties
  (1)–(3) for every trace returned by `bertB`.
- `mem_bertBDedup_iff`, `bertBDedup_nodup`: candidate sub-trace deduplication preserves the exact
  set of refined traces while eliminating duplicates (`main.tex:303`).
- `bertB_interleave_projects_to_abstract`: running `bertB` on `M_A ∥ M_C` with `valLe` produces
  only invariant-preserving interleaved traces whose `M_A.vars`-projection equals `T`.
-/

public section

namespace Papers.arxiv_2207_14043

open Cslib

universe u v w z

/-- One outer-loop iteration of Algorithm 1 (`alg:algB`, lines 224–233): given candidate concrete
traces `currentTraces` and the next abstract transition `t = (op, s)`, extend each candidate trace
by all concrete transitions `(op, s')` enabled from `lastState root trace` satisfying `sub s s'`.
-/
@[expose]
def bertBStep {StateA : Type u} {StateC : Type v} {Op : Type w}
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC)
    (currentTraces : List (Trace Op StateC)) (t : Transition Op StateA) :
    List (Trace Op StateC) :=
  currentTraces.flatMap fun trace ↦
    let currentState := lastState root trace
    let nextStates := (succ currentState t.op).filter (fun s' ↦ decide (sub t.state s'))
    nextStates.map fun s' ↦ trace ++ [⟨t.op, s'⟩]

/-- `FindPath(currentTraces, T, M_C)` of Algorithm 1 (`alg:algB`, lines 220–237). -/
@[expose]
def findPathB {StateA : Type u} {StateC : Type v} {Op : Type w}
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC)
    (currentTraces : List (Trace Op StateC)) (T : Trace Op StateA) :
    List (Trace Op StateC) :=
  T.foldl (bertBStep succ sub root) currentTraces

/-- Top-level BERT algorithm for classical B (`alg:algB`, line 213), initialized with the singleton
root trace `[[]]` representing `⟨⟨(_, root)⟩⟩`. -/
@[expose]
def bertB {StateA : Type u} {StateC : Type v} {Op : Type w}
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC) (T : Trace Op StateA) :
    List (Trace Op StateC) :=
  findPathB succ sub root [[]] T

@[simp]
theorem bertB_nil {StateA : Type u} {StateC : Type v} {Op : Type w}
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC) :
    bertB succ sub root ([] : Trace Op StateA) = [[]] := rfl

theorem bertB_append_singleton {StateA : Type u} {StateC : Type v} {Op : Type w}
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC)
    (T : Trace Op StateA) (t : Transition Op StateA) :
    bertB succ sub root (T ++ [t]) = bertBStep succ sub root (bertB succ sub root T) t := by
  simp [bertB, findPathB, List.foldl_append]

/-- Membership characterization for a single step of Algorithm 1. -/
theorem mem_bertBStep_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {root : StateC} {currentTraces : List (Trace Op StateC)}
    {t : Transition Op StateA} {T' : Trace Op StateC} :
    T' ∈ bertBStep succ sub root currentTraces t ↔
      ∃ trace ∈ currentTraces, ∃ s' : StateC,
        ltsC.Tr (lastState root trace) t.op s' ∧
        sub t.state s' ∧
        T' = trace ++ [⟨t.op, s'⟩] := by
  simp only [bertBStep, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    hsucc]
  constructor
  · rintro ⟨trace, hmem, s', ⟨htr, hsub⟩, rfl⟩
    exact ⟨trace, hmem, s', htr, hsub, rfl⟩
  · rintro ⟨trace, hmem, s', htr, hsub, rfl⟩
    exact ⟨trace, hmem, s', ⟨htr, hsub⟩, rfl⟩

/-- Exact soundness and completeness of BERT Algorithm 1 (`alg:algB`, `main.tex:205–239`):
assuming `succ` enumerates precisely the outgoing transitions of `ltsC`, a concrete trace `T'` is
returned by `bertB succ sub root T` iff `T'` is a valid classical B trace refinement of `T` from
`root` under `sub`. -/
theorem mem_bertB_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    (root : StateC) (T : Trace Op StateA) (T' : Trace Op StateC) :
    T' ∈ bertB succ sub root T ↔ IsBTraceRefinement ltsC sub root T T' := by
  induction T using List.reverseRecOn generalizing T' with
  | nil =>
    simp [bertB_nil]
  | append_singleton T a ih =>
    rw [bertB_append_singleton, mem_bertBStep_iff hsucc]
    constructor
    · rintro ⟨trace, hmem, s', htr, hsub, rfl⟩
      exact isBTraceRefinement_append_single_iff.mpr ⟨(ih trace).mp hmem, htr, rfl, hsub⟩
    · intro href
      have hlen := href.length_eq
      have hne : T' ≠ [] := by
        intro hnil
        simp [hnil] at hlen
      rw [← List.dropLast_append_getLast hne] at href ⊢
      rcases isBTraceRefinement_append_single_iff.mp href with ⟨hpref, htr, hop, hsub⟩
      refine ⟨T'.dropLast, (ih T'.dropLast).mpr hpref, (T'.getLast hne).state, ?_, hsub, ?_⟩
      · simpa [hop] using htr
      · congr 2
        exact Transition.ext hop.symm rfl

/-- Algorithm 1 (`alg:algB`, lines 214–218) returns the empty list iff no classical B trace
refinement of `T` exists in `ltsC` from `root`. -/
theorem bertB_eq_nil_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    (root : StateC) (T : Trace Op StateA) :
    bertB succ sub root T = [] ↔ ¬ ∃ T', IsBTraceRefinement ltsC sub root T T' := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨T', href⟩
    exact h T' ((mem_bertB_iff hsucc root T T').mpr href)
  · intro h T' hmem
    exact h ⟨T', (mem_bertB_iff hsucc root T T').mp hmem⟩

/-- Every trace returned by Algorithm 1 is a valid concrete execution in `ltsC`. -/
theorem bertB_validTrace {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {root : StateC} {T : Trace Op StateA} {T' : Trace Op StateC}
    (hmem : T' ∈ bertB succ sub root T) :
    ValidTrace ltsC root T' :=
  ((mem_bertB_iff hsucc root T T').mp hmem).validTrace

/-- Every trace returned by Algorithm 1 has exact length `T.length` (Section 3.1 property 3,
`main.tex:165`). -/
theorem bertB_length_eq {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {root : StateC} {T : Trace Op StateA} {T' : Trace Op StateC}
    (hmem : T' ∈ bertB succ sub root T) :
    T'.length = T.length :=
  ((mem_bertB_iff hsucc root T T').mp hmem).length_eq

/-- Every trace returned by Algorithm 1 preserves operations and `sub` at every step index
(Section 3.1 properties 1 and 2, `main.tex:165`). -/
theorem bertB_preserves_ops_and_sub {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {root : StateC} {T : Trace Op StateA} {T' : Trace Op StateC}
    (hmem : T' ∈ bertB succ sub root T) (i : ℕ) (hi : i < T.length) :
    (T[i]'hi).op = (T'[i]'(bertB_length_eq hsucc hmem ▸ hi)).op ∧
      sub (T[i]'hi).state (T'[i]'(bertB_length_eq hsucc hmem ▸ hi)).state := by
  have href := (mem_bertB_iff hsucc root T T').mp hmem
  exact (isBTraceRefinement_iff_index.mp href).2.2 i hi

/-! ### Candidate Sub-Trace Deduplication (`subsec:limits`, `main.tex:303`) -/

/-- One step of Algorithm 1 followed by duplicate candidate sub-trace pruning (`subsec:limits`,
`main.tex:303`). -/
@[expose]
def bertBDedupStep {StateA : Type u} {StateC : Type v} {Op : Type w}
    [DecidableEq Op] [DecidableEq StateC]
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC)
    (currentTraces : List (Trace Op StateC)) (t : Transition Op StateA) :
    List (Trace Op StateC) :=
  (bertBStep succ sub root currentTraces t).dedup

/-- Algorithm 1 with per-step candidate sub-trace deduplication (`subsec:limits`, `main.tex:303`).
-/
@[expose]
def bertBDedup {StateA : Type u} {StateC : Type v} {Op : Type w}
    [DecidableEq Op] [DecidableEq StateC]
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC) (T : Trace Op StateA) :
    List (Trace Op StateC) :=
  T.foldl (bertBDedupStep succ sub root) [[]]

/-- Deduplicating candidate sub-traces at every iteration preserves the exact set of returned
concrete traces (`subsec:limits`, `main.tex:303`). -/
theorem mem_bertBDedup_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    [DecidableEq Op] [DecidableEq StateC]
    {ltsC : LTS StateC Op} {succ : StateC → Op → List StateC}
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ ltsC.Tr cS op s')
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    (root : StateC) (T : Trace Op StateA) (T' : Trace Op StateC) :
    T' ∈ bertBDedup succ sub root T ↔ T' ∈ bertB succ sub root T := by
  induction T using List.reverseRecOn generalizing T' with
  | nil => simp [bertBDedup, bertB_nil]
  | append_singleton T a ih =>
    simp only [bertBDedup, List.foldl_append, List.foldl_cons, List.foldl_nil,
      bertBDedupStep, List.mem_dedup, bertB_append_singleton, mem_bertBStep_iff hsucc]
    constructor
    · rintro ⟨trace, hmem, s', htr, hsub, rfl⟩
      exact ⟨trace, (ih trace).mp hmem, s', htr, hsub, rfl⟩
    · rintro ⟨trace, hmem, s', htr, hsub, rfl⟩
      exact ⟨trace, (ih trace).mpr hmem, s', htr, hsub, rfl⟩

/-- Every output list of `bertBDedup` is duplicate-free. -/
theorem bertBDedup_nodup {StateA : Type u} {StateC : Type v} {Op : Type w}
    [DecidableEq Op] [DecidableEq StateC]
    (succ : StateC → Op → List StateC) (sub : StateA → StateC → Prop)
    [∀ a c, Decidable (sub a c)] (root : StateC) (T : Trace Op StateA) :
    (bertBDedup succ sub root T).Nodup := by
  induction T using List.reverseRecOn with
  | nil => simp [bertBDedup]
  | append_singleton T a _ =>
    simp only [bertBDedup, List.foldl_append, List.foldl_cons, List.foldl_nil, bertBDedupStep]
    exact List.nodup_dedup _

/-! ### Specialization to Interleaved B Machines `M_A ∥ M_C` (`main.tex:201–239`) -/

/-- When `bertB` runs on an interleaved B machine `M_I = M_A ∥ M_C` with valuation subsumption
`valLe` and every abstract state in `T` has domain `M_A.vars`, every concrete trace `T'` returned
by `bertB` satisfies `M_A.inv ∧ M_C.inv` at its final state (assuming `root` satisfies it) and
projects via `restrict M_A.vars` back to the exact input abstract trace `T`. -/
theorem bertB_interleave_projects_to_abstract {RefId : Type z} {OpName : Type u} {Id : Type v}
    {Val : Type w} [DecidableEq RefId] [DecidableEq Id]
    {M_A M_C : Machine RefId OpName Id Val}
    {succ : Valuation Id Val → OpCall OpName Id Val → List (Valuation Id Val)}
    [∀ a c : Valuation Id Val, Decidable (valLe a c)]
    (hsucc : ∀ cS op s', s' ∈ succ cS op ↔ (M_A.interleave M_C).toLTS.Tr cS op s')
    {root : Valuation Id Val} (hroot_inv : root ∈ M_A.inv ∧ root ∈ M_C.inv)
    {T : Trace (OpCall OpName Id Val) (Valuation Id Val)}
    (hdom : ∀ t ∈ T, HasDomain M_A.vars t.state)
    {T' : Trace (OpCall OpName Id Val) (Valuation Id Val)}
    (hmem : T' ∈ bertB succ valLe root T) :
    (lastState root T' ∈ M_A.inv ∧ lastState root T' ∈ M_C.inv) ∧
      T'.map (fun t ↦ ⟨t.op, restrict M_A.vars t.state⟩) = T := by
  have href := (mem_bertB_iff hsucc root T T').mp hmem
  refine ⟨Machine.interleave_preserves_invariants M_A M_C root _ _ href.validTrace.to_mTr hroot_inv,
    ?_⟩
  have hidx := isBTraceRefinement_iff_index.mp href
  rcases hidx with ⟨_, hlen, hget⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    have hiT : i < T.length := hi₂
    have hstep := hget i hiT
    have hdom_i : HasDomain M_A.vars (T[i]'hiT).state :=
      hdom (T[i]'hiT) (List.getElem_mem hiT)
    have hres : (T[i]'hiT).state = restrict M_A.vars (T'[i]'(hlen ▸ hiT)).state :=
      (valLe_iff_eq_restrict hdom_i).mp hstep.2
    simp only [List.getElem_map]
    exact Transition.ext hstep.1.symm hres.symm

end Papers.arxiv_2207_14043
