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

public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2207_14043.Defs

/-!
# Simplified B Machines, Interleaved Composition, and Simulation Asymmetry

This module formalizes:
1. The simplified B machine representation `M(R, V, I, Op)` with operations `op(N, In, Ou, B)` and
   the interleaved machine `M_I = M_A ∥ M_C` coupling abstract and concrete state spaces
   (Section 4.1, `subsec:classicalB`, `main.tex:188–203`).
2. Valuation subsumption `s ⊑ s'` (`valLe`) and variable-set restriction `restrict V s`,
   connecting the syntactic machine tuple to its operational semantics as a `Cslib.LTS`.
3. The asymmetry between classical simulation-based refinement (Back and Wright 1994) and trace
   refinement (Section 3, `sec:soundness`, `main.tex:160–161`).

## Main definitions

- `Papers.arxiv_2207_14043.Valuation`: partial variable valuation `Id → Option Val`.
- `Papers.arxiv_2207_14043.valLe`: state subsumption `s ⊑ s'` (agreement on all variables
  assigned in `s`).
- `Papers.arxiv_2207_14043.restrict`: restriction of a valuation to a finite variable set `V`.
- `Papers.arxiv_2207_14043.Operation`, `Papers.arxiv_2207_14043.OpCall`,
  `Papers.arxiv_2207_14043.Machine`: simplified B machine `M(R, V, I, Op)` and its operational
  semantics `Machine.toLTS`.
- `Papers.arxiv_2207_14043.parBody`, `Papers.arxiv_2207_14043.Machine.interleave`: parallel
  substitution `B₁ ∥ B₂` and interleaved machine `M_I = M_A ∥ M_C` (`main.tex:201`).

## Main results

- `valLe_antisymm_of_same_domain`: two valuations sharing the same domain satisfy `valLe s' cS`
  only if `s' = cS` (explaining why stuttering in Event-B compares abstract projections rather than
  full concrete valuations).
- `Machine.interleave_tr_proj_left`, `Machine.interleave_isSimulationMap_left`,
  `Machine.interleave_preserves_invariants`, `Machine.interleave_trace_refines_projection`:
  semantic soundness of `M_A ∥ M_C` with respect to `M_A`, `M_C`, and `Cslib.LTS.IsSimulationMap`.
- `concreteTrace_to_abstractTrace_of_simulation`: Back and Wright concrete-to-abstract simulation
  transforms every concrete trace back to a matching abstract trace (`main.tex:161`).
- `simulation_not_implies_abstractTrace_refinable`: simulation does not imply every abstract trace
  has a concrete counterpart (`main.tex:161`).
- `traceRefinable_not_implies_simulation`: refinability of abstract traces does not imply that
  the concrete machine simulates the abstract machine (`main.tex:161`).
-/

public section

namespace Papers.arxiv_2207_14043

open Cslib

universe u v w z

/-! ### Variable Valuations and Subsumption (`s ⊑ s'`) -/

/-- A variable valuation maps variable identifiers to optional values, allowing abstract states
(defined on `V_A`) and interleaved states (defined on `V_A ∪ V_C`) to live in a common space. -/
abbrev Valuation (Id : Type u) (Val : Type v) := Id → Option Val

/-- State subsumption `s ⊑ s'` (`alg:algB`, `main.tex:228`; `alg:algEB`, `main.tex:271`): every
variable assigned in `s` has the same value in `s'`. -/
def valLe {Id : Type u} {Val : Type v} (s s' : Valuation Id Val) : Prop :=
  ∀ x v, s x = some v → s' x = some v

/-- Characterization of valuation subsumption `valLe`. -/
theorem valLe_iff {Id : Type u} {Val : Type v} {s s' : Valuation Id Val} :
    valLe s s' ↔ ∀ x v, s x = some v → s' x = some v :=
  Iff.rfl

theorem valLe_refl {Id : Type u} {Val : Type v} (s : Valuation Id Val) : valLe s s :=
  fun _ _ h ↦ h

theorem valLe_trans {Id : Type u} {Val : Type v} {s₁ s₂ s₃ : Valuation Id Val}
    (h₁ : valLe s₁ s₂) (h₂ : valLe s₂ s₃) : valLe s₁ s₃ :=
  fun x v hx ↦ h₂ x v (h₁ x v hx)

theorem valLe_antisymm {Id : Type u} {Val : Type v} {s₁ s₂ : Valuation Id Val}
    (h₁ : valLe s₁ s₂) (h₂ : valLe s₂ s₁) : s₁ = s₂ := by
  funext x
  cases hx₁ : s₁ x with
  | none =>
    cases hx₂ : s₂ x with
    | none => rfl
    | some v =>
      have := h₂ x v hx₂
      rw [hx₁] at this
      cases this
  | some v => exact (h₁ x v hx₁).symm

/-- Predicate asserting that a valuation assigns a value to `x` iff `x ∈ V`. -/
def HasDomain {Id : Type u} {Val : Type v} (V : Finset Id) (s : Valuation Id Val) : Prop :=
  ∀ x, (s x).isSome ↔ x ∈ V

/-- Characterization of `HasDomain`. -/
theorem hasDomain_iff {Id : Type u} {Val : Type v} {V : Finset Id} {s : Valuation Id Val} :
    HasDomain V s ↔ ∀ x, (s x).isSome ↔ x ∈ V :=
  Iff.rfl

/-- Restriction of a valuation `s` to the variable set `V`. -/
@[expose]
def restrict {Id : Type u} {Val : Type v} [DecidableEq Id] (V : Finset Id)
    (s : Valuation Id Val) : Valuation Id Val :=
  fun x ↦ if x ∈ V then s x else none

@[simp]
theorem restrict_apply_mem {Id : Type u} {Val : Type v} [DecidableEq Id] {V : Finset Id}
    {s : Valuation Id Val} {x : Id} (hx : x ∈ V) :
    restrict V s x = s x := by
  simp [restrict, hx]

@[simp]
theorem restrict_apply_not_mem {Id : Type u} {Val : Type v} [DecidableEq Id] {V : Finset Id}
    {s : Valuation Id Val} {x : Id} (hx : x ∉ V) :
    restrict V s x = none := by
  simp [restrict, hx]

/-- Restricting a valuation to `V` always yields a sub-valuation `restrict V s ⊑ s`. -/
theorem restrict_valLe {Id : Type u} {Val : Type v} [DecidableEq Id] (V : Finset Id)
    (s : Valuation Id Val) : valLe (restrict V s) s := by
  intro x v hx
  by_cases hmem : x ∈ V
  · simpa [restrict, hmem] using hx
  · simp [restrict, hmem] at hx

/-- If `s` has domain `V` and `s'` has domain `V ∪ W` (or any superset of `V`), then `s ⊑ s'`
holds iff `s = restrict V s'`. -/
theorem valLe_iff_eq_restrict {Id : Type u} {Val : Type v} [DecidableEq Id] {V : Finset Id}
    {s s' : Valuation Id Val} (hdom : HasDomain V s) :
    valLe s s' ↔ s = restrict V s' := by
  constructor
  · intro hle
    funext x
    by_cases hx : x ∈ V
    · have hsome : (s x).isSome := (hdom x).mpr hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      rw [hv, restrict_apply_mem hx, hle x v hv]
    · have hnone : s x = none := by
        cases h : s x with
        | none => rfl
        | some v =>
          have : (s x).isSome := by simp [h]
          exact absurd ((hdom x).mp this) hx
      rw [hnone, restrict_apply_not_mem hx]
  · intro heq
    rw [heq]
    exact restrict_valLe V s'

/-- If `s` has domain `V₁ ∪ V₂`, then `restrict V₁ s` has domain `V₁`. -/
theorem hasDomain_restrict_of_subset {Id : Type u} {Val : Type v} [DecidableEq Id]
    {V W : Finset Id} {s : Valuation Id Val} (hsub : V ⊆ W) (hdom : HasDomain W s) :
    HasDomain V (restrict V s) := by
  intro x
  by_cases hx : x ∈ V
  · simp [restrict, hx, (hdom x).mpr (hsub hx)]
  · simp [restrict, hx]

/-- Two valuations with the exact same finite domain satisfy `valLe s' cS` only if `s' = cS`.
This shows why interpreting `s' ⊑ cS` in Algorithm 2 (`alg:algEB`, `main.tex:279`) as full-state
valuation inclusion would prohibit concrete variables from changing during `skip` or stuttering
steps; abstract-state preservation must instead compare `restrict V_A s' = restrict V_A cS`. -/
theorem valLe_antisymm_of_same_domain {Id : Type u} {Val : Type v} {V : Finset Id}
    {cS s' : Valuation Id Val} (hc : HasDomain V cS) (hs : HasDomain V s')
    (hle : valLe s' cS) : s' = cS := by
  funext x
  cases hx : s' x with
  | some v => exact (hle x v hx).symm
  | none =>
    cases hcx : cS x with
    | none => rfl
    | some v =>
      have hmem : x ∈ V := (hc x).mp (by simp [hcx])
      have hsome : (s' x).isSome := (hs x).mpr hmem
      simp [hx] at hsome

/-- A state set/predicate depends only on variables in `V` if membership is preserved by
`restrict V`. -/
def DependsOnlyOn {Id : Type u} {Val : Type v} [DecidableEq Id] (V : Finset Id)
    (P : Set (Valuation Id Val)) : Prop :=
  ∀ s, s ∈ P ↔ restrict V s ∈ P

/-- Characterization of `DependsOnlyOn`. -/
theorem dependsOnlyOn_iff {Id : Type u} {Val : Type v} [DecidableEq Id] {V : Finset Id}
    {P : Set (Valuation Id Val)} :
    DependsOnlyOn V P ↔ ∀ s, s ∈ P ↔ restrict V s ∈ P :=
  Iff.rfl

/-- Abstract-state equivalence of two concrete valuations relative to abstract variables `V_A`:
both valuations agree on every abstract variable. -/
def SameAbstract {Id : Type u} {Val : Type v} [DecidableEq Id] (V_A : Finset Id)
    (c₁ c₂ : Valuation Id Val) : Prop :=
  restrict V_A c₁ = restrict V_A c₂

/-- Characterization of `SameAbstract`. -/
theorem sameAbstract_iff {Id : Type u} {Val : Type v} [DecidableEq Id] {V_A : Finset Id}
    {c₁ c₂ : Valuation Id Val} :
    SameAbstract V_A c₁ c₂ ↔ restrict V_A c₁ = restrict V_A c₂ :=
  Iff.rfl

/-! ### Simplified B Machines and Interleaved Composition (`main.tex:188–203`) -/

/-- An operation call `(name, inputs, outputs)` serving as the label of a B machine transition
(`subsec:descriptionB`, `main.tex:165`; `subsec:classicalB`, `main.tex:193–203`). -/
@[ext]
structure OpCall (OpName : Type u) (Id : Type v) (Val : Type w) where
  /-- Operation name `N`. -/
  name : OpName
  /-- Valuation of input parameters `In`. -/
  inputs : Valuation Id Val
  /-- Valuation of output parameters `Ou`. -/
  outputs : Valuation Id Val

/-- A B machine operation `op(N, In, Ou, B)` (`subsec:classicalB`, `main.tex:193–199`), where the
body `body` is given directly by its before-after relation `(inV, pre, outV, post)` on valuations
and parameter values. -/
@[ext]
structure Operation (OpName : Type u) (Id : Type v) (Val : Type w) where
  /-- Name `N` of the operation. -/
  name : OpName
  /-- Input parameter identifiers `In`. -/
  inputs : Finset Id
  /-- Output parameter identifiers `Ou`. -/
  outputs : Finset Id
  /-- Before-after relational semantics `(inV, pre, outV, post)` of the substitution body `B`. -/
  body : Set (Valuation Id Val × Valuation Id Val × Valuation Id Val × Valuation Id Val)

/-- Parallel substitution `B₁ ∥ B₂` (`subsec:classicalB`, `main.tex:201`) over abstract variable
set `V_A` and concrete variable set `V_C`: a combined pre/post-state transition satisfies
`parBody V_A V_C B₁ B₂` iff its `V_A`-restriction satisfies `B₁` and its `V_C`-restriction
satisfies `B₂`. -/
def parBody {Id : Type u} {Val : Type v} [DecidableEq Id]
    (V_A V_C : Finset Id)
    (B₁ B₂ : Set (Valuation Id Val × Valuation Id Val × Valuation Id Val × Valuation Id Val)) :
    Set (Valuation Id Val × Valuation Id Val × Valuation Id Val × Valuation Id Val) :=
  { t | (t.1, restrict V_A t.2.1, t.2.2.1, restrict V_A t.2.2.2) ∈ B₁ ∧
        (t.1, restrict V_C t.2.1, t.2.2.1, restrict V_C t.2.2.2) ∈ B₂ }

/-- Characterization of parallel substitution `parBody`. -/
theorem parBody_iff {Id : Type u} {Val : Type v} [DecidableEq Id] {V_A V_C : Finset Id}
    {B₁ B₂ : Set (Valuation Id Val × Valuation Id Val × Valuation Id Val × Valuation Id Val)}
    {inV pre outV post : Valuation Id Val} :
    (inV, pre, outV, post) ∈ parBody V_A V_C B₁ B₂ ↔
      (inV, restrict V_A pre, outV, restrict V_A post) ∈ B₁ ∧
        (inV, restrict V_C pre, outV, restrict V_C post) ∈ B₂ :=
  Iff.rfl

/-- A simplified B machine `M(R, V, I, Op)` (`subsec:classicalB`, `main.tex:188–200`). -/
@[ext]
structure Machine (RefId : Type z) (OpName : Type u) (Id : Type v) (Val : Type w) where
  /-- References `R` to other machines. -/
  refs : Finset RefId
  /-- Declared state variables `V`. -/
  vars : Finset Id
  /-- Set of states satisfying machine invariant `I`. -/
  inv : Set (Valuation Id Val)
  /-- Set of operations `Op`. -/
  ops : Set (Operation OpName Id Val)

/-- Operational semantics of a B machine `M(R, V, I, Op)` as a labelled transition system
`Cslib.LTS`: `s --call/M--> s'` holds when `s` and `s'` are well-scoped states of `M` satisfying
`M.inv` and some `op ∈ M.ops` matches `call`'s name and parameter domains and relates `s` to `s'`.
-/
def Machine.toLTS {RefId : Type z} {OpName : Type u} {Id : Type v} {Val : Type w}
    (M : Machine RefId OpName Id Val) : LTS (Valuation Id Val) (OpCall OpName Id Val) where
  Tr s call s' :=
    HasDomain M.vars s ∧ HasDomain M.vars s' ∧ s ∈ M.inv ∧ s' ∈ M.inv ∧
      ∃ op ∈ M.ops,
        op.name = call.name ∧
        HasDomain op.inputs call.inputs ∧
        HasDomain op.outputs call.outputs ∧
        (call.inputs, s, call.outputs, s') ∈ op.body

/-- Characterization of transitions in `M.toLTS`. -/
theorem Machine.toLTS_tr_iff {RefId : Type z} {OpName : Type u} {Id : Type v} {Val : Type w}
    {M : Machine RefId OpName Id Val} {s s' : Valuation Id Val} {call : OpCall OpName Id Val} :
    M.toLTS.Tr s call s' ↔
      HasDomain M.vars s ∧ HasDomain M.vars s' ∧ s ∈ M.inv ∧ s' ∈ M.inv ∧
        ∃ op ∈ M.ops,
          op.name = call.name ∧
          HasDomain op.inputs call.inputs ∧
          HasDomain op.outputs call.outputs ∧
          (call.inputs, s, call.outputs, s') ∈ op.body :=
  Iff.rfl

/-- The interleaved machine `M_I = M_A ∥ M_C` (`subsec:classicalB`, `main.tex:201`), coupling
abstract machine `M_A(R_A, V_A, I_A, Op_A)` and concrete machine `M_C(R_C, V_C, I_C, Op_C)` via
`(R_A ∪ R_C, V_A ∪ V_C, I_A ∧ I_C, Op_A ∥ Op_C)`. -/
def Machine.interleave {RefId : Type z} {OpName : Type u} {Id : Type v} {Val : Type w}
    [DecidableEq RefId] [DecidableEq Id]
    (M_A M_C : Machine RefId OpName Id Val) : Machine RefId OpName Id Val where
  refs := M_A.refs ∪ M_C.refs
  vars := M_A.vars ∪ M_C.vars
  inv := M_A.inv ∩ M_C.inv
  ops := { op |
    ∃ opA ∈ M_A.ops, ∃ opC ∈ M_C.ops,
      opA.name = opC.name ∧
      opA.inputs = opC.inputs ∧
      opA.outputs = opC.outputs ∧
      op = ⟨opA.name, opA.inputs, opA.outputs, parBody M_A.vars M_C.vars opA.body opC.body⟩ }

@[simp]
theorem Machine.interleave_vars {RefId : Type z} {OpName : Type u} {Id : Type v} {Val : Type w}
    [DecidableEq RefId] [DecidableEq Id] (M_A M_C : Machine RefId OpName Id Val) :
    (M_A.interleave M_C).vars = M_A.vars ∪ M_C.vars := by rfl

/-- Characterization of the invariant of `M_A ∥ M_C`. -/
theorem Machine.interleave_inv_iff {RefId : Type z} {OpName : Type u} {Id : Type v} {Val : Type w}
    [DecidableEq RefId] [DecidableEq Id] {M_A M_C : Machine RefId OpName Id Val}
    {s : Valuation Id Val} :
    s ∈ (M_A.interleave M_C).inv ↔ s ∈ M_A.inv ∧ s ∈ M_C.inv := by exact Iff.rfl

/-- Characterization of membership in `(M_A ∥ M_C).ops`. -/
theorem Machine.mem_interleave_ops_iff {RefId : Type z} {OpName : Type u} {Id : Type v}
    {Val : Type w} [DecidableEq RefId] [DecidableEq Id] {M_A M_C : Machine RefId OpName Id Val}
    {op : Operation OpName Id Val} :
    op ∈ (M_A.interleave M_C).ops ↔
      ∃ opA ∈ M_A.ops, ∃ opC ∈ M_C.ops,
        opA.name = opC.name ∧
        opA.inputs = opC.inputs ∧
        opA.outputs = opC.outputs ∧
        op = ⟨opA.name, opA.inputs, opA.outputs, parBody M_A.vars M_C.vars opA.body opC.body⟩ := by
  exact Iff.rfl

/-- Every transition of the interleaved machine `M_A ∥ M_C` projects onto a valid transition of
the abstract machine `M_A` whenever `M_A.inv` depends only on `M_A.vars`. -/
theorem Machine.interleave_tr_proj_left {RefId : Type z} {OpName : Type u} {Id : Type v}
    {Val : Type w} [DecidableEq RefId] [DecidableEq Id]
    {M_A M_C : Machine RefId OpName Id Val}
    (hdep : DependsOnlyOn M_A.vars M_A.inv)
    {s s' : Valuation Id Val} {call : OpCall OpName Id Val}
    (htr : (M_A.interleave M_C).toLTS.Tr s call s') :
    M_A.toLTS.Tr (restrict M_A.vars s) call (restrict M_A.vars s') := by
  rcases htr with ⟨hdom, hdom', hinv, hinv', op, hop, hname, hin, hout, hbody⟩
  rcases hop with ⟨opA, hopA, opC, _, _, _, _, rfl⟩
  refine ⟨hasDomain_restrict_of_subset Finset.subset_union_left hdom,
    hasDomain_restrict_of_subset Finset.subset_union_left hdom',
    (hdep s).mp hinv.1, (hdep s').mp hinv'.1,
    opA, hopA, hname, hin, hout, hbody.1⟩

/-- Every transition of the interleaved machine `M_A ∥ M_C` also projects onto a valid transition of
the concrete machine `M_C` whenever `M_C.inv` depends only on `M_C.vars`. -/
theorem Machine.interleave_tr_proj_right {RefId : Type z} {OpName : Type u} {Id : Type v}
    {Val : Type w} [DecidableEq RefId] [DecidableEq Id]
    {M_A M_C : Machine RefId OpName Id Val}
    (hdep : DependsOnlyOn M_C.vars M_C.inv)
    {s s' : Valuation Id Val} {call : OpCall OpName Id Val}
    (htr : (M_A.interleave M_C).toLTS.Tr s call s') :
    M_C.toLTS.Tr (restrict M_C.vars s) call (restrict M_C.vars s') := by
  rcases htr with ⟨hdom, hdom', hinv, hinv', op, hop, hname, hin, hout, hbody⟩
  rcases hop with ⟨opA, _, opC, hopC, hnameEq, hinEq, houtEq, rfl⟩
  refine ⟨hasDomain_restrict_of_subset Finset.subset_union_right hdom,
    hasDomain_restrict_of_subset Finset.subset_union_right hdom',
    (hdep s).mp hinv.2, (hdep s').mp hinv'.2,
    opC, hopC, hnameEq.symm.trans hname, hinEq ▸ hin, houtEq ▸ hout, hbody.2⟩

/-- Projection onto `M_A.vars` is a `Cslib.LTS.IsSimulationMap` from `(M_A ∥ M_C).toLTS` to
`M_A.toLTS`. -/
theorem Machine.interleave_isSimulationMap_left {RefId : Type z} {OpName : Type u} {Id : Type v}
    {Val : Type w} [DecidableEq RefId] [DecidableEq Id]
    {M_A M_C : Machine RefId OpName Id Val}
    (hdep : DependsOnlyOn M_A.vars M_A.inv) :
    LTS.IsSimulationMap (M_A.interleave M_C).toLTS M_A.toLTS (restrict M_A.vars) :=
  fun _ _ _ htr ↦ Machine.interleave_tr_proj_left hdep htr

/-- Every transition of `M_A ∥ M_C` preserves the coupled invariant `I_A ∧ I_C` across multistep
executions (`Cslib.LTS.MTrInv`). -/
theorem Machine.interleave_preserves_invariants {RefId : Type z} {OpName : Type u} {Id : Type v}
    {Val : Type w} [DecidableEq RefId] [DecidableEq Id]
    (M_A M_C : Machine RefId OpName Id Val) :
    (M_A.interleave M_C).toLTS.MTrInv (fun s ↦ s ∈ M_A.inv ∧ s ∈ M_C.inv) := by
  apply LTS.mtrInv_of_trInv
  intro _ _ _ htr _
  exact htr.2.2.2.1

/-- Projecting a trace of `M_A ∥ M_C` onto the abstract variables `M_A.vars` yields a valid trace
of `M_A` of which the interleaved trace is a B trace refinement under `valLe`. -/
theorem Machine.interleave_trace_refines_projection {RefId : Type z} {OpName : Type u}
    {Id : Type v} {Val : Type w} [DecidableEq RefId] [DecidableEq Id]
    {M_A M_C : Machine RefId OpName Id Val}
    (hdep : DependsOnlyOn M_A.vars M_A.inv)
    {root : Valuation Id Val} {T' : Trace (OpCall OpName Id Val) (Valuation Id Val)}
    (hval : ValidTrace (M_A.interleave M_C).toLTS root T') :
    let T_A : Trace (OpCall OpName Id Val) (Valuation Id Val) :=
      T'.map (fun t ↦ ⟨t.op, restrict M_A.vars t.state⟩)
    ValidTrace M_A.toLTS (restrict M_A.vars root) T_A ∧
      IsBTraceRefinement (M_A.interleave M_C).toLTS valLe root T_A T' := by
  refine ⟨?_, IsBTraceRefinement.mk hval ?_⟩
  · induction T' generalizing root with
    | nil => exact validTrace_nil M_A.toLTS _
    | cons t rest ih =>
      rw [validTrace_cons_iff] at hval
      rw [List.map_cons, validTrace_cons_iff]
      exact ⟨Machine.interleave_tr_proj_left hdep hval.1, ih hval.2⟩
  · clear hval
    induction T' with
    | nil => exact List.Forall₂.nil
    | cons t rest ih =>
      exact List.Forall₂.cons ⟨rfl, restrict_valLe M_A.vars t.state⟩ ih

/-! ### Asymmetry Between Simulation and Trace Refinement (`sec:soundness`, `main.tex:160–161`) -/

/-- Concrete-to-abstract simulation (Back and Wright 1994, `sec:soundness`, `main.tex:160–161`):
if `ltsC` simulates `ltsA` via `flip sub` and `sub rootA rootC`, then every valid concrete trace
`T'` from `rootC` transforms back into a valid abstract trace `T` from `rootA` such that `T'` is a
B trace refinement of `T`. -/
theorem concreteTrace_to_abstractTrace_of_simulation {StateA : Type u} {StateC : Type v}
    {Op : Type w} {ltsA : LTS StateA Op} {ltsC : LTS StateC Op}
    {sub : StateA → StateC → Prop}
    (hsim : LTS.IsSimulation ltsC ltsA (flip sub))
    {rootA : StateA} {rootC : StateC} (hroot : sub rootA rootC)
    {T' : Trace Op StateC} (hval : ValidTrace ltsC rootC T') :
    ∃ T : Trace Op StateA, ValidTrace ltsA rootA T ∧ IsBTraceRefinement ltsC sub rootC T T' := by
  induction T' generalizing rootA rootC with
  | nil =>
    exact ⟨[], validTrace_nil ltsA rootA, isBTraceRefinement_nil_iff.mpr rfl⟩
  | cons t rest ih =>
    rw [validTrace_cons_iff] at hval
    obtain ⟨sA', htrA, hsub'⟩ := hsim hroot t.op t.state hval.1
    obtain ⟨Trest, hvalA, hrefRest⟩ := ih hsub' hval.2
    refine ⟨⟨t.op, sA'⟩ :: Trest, validTrace_cons_iff.mpr ⟨htrA, hvalA⟩,
      isBTraceRefinement_cons_iff.mpr ⟨hval.1, rfl, hsub', hrefRest⟩⟩

/-- Non-implication 1 (`sec:soundness`, `main.tex:161`): even when `ltsC` correctly simulates
`ltsA` (Back and Wright refinement), not every valid abstract trace of `ltsA` has a concrete
counterpart in `ltsC` (neither B nor Event-B with `alt op = {op}` and `skip = ∅`). -/
theorem simulation_not_implies_abstractTrace_refinable :
    ∃ (ltsA ltsC : LTS Bool Bool) (sub : Bool → Bool → Prop)
      (rootA rootC : Bool) (T : Trace Bool Bool),
      LTS.IsSimulation ltsC ltsA (flip sub) ∧
      sub rootA rootC ∧
      ValidTrace ltsA rootA T ∧
      (∀ T', ¬ IsBTraceRefinement ltsC sub rootC T T') ∧
      (∀ T', ¬ EventBRefinesFrom ltsC sub Eq (fun op ↦ {op}) ∅ rootC T T') := by
  let ltsA : LTS Bool Bool := ⟨fun s op s' ↦ s = false ∧ s' = op⟩
  let ltsC : LTS Bool Bool := ⟨fun s op s' ↦ s = false ∧ op = false ∧ s' = false⟩
  refine ⟨ltsA, ltsC, Eq, false, false, [⟨true, true⟩], ?_, rfl, ?_, ?_, ?_⟩
  · rintro sC sA rfl op sC' ⟨h1, h2, h3⟩
    exact ⟨sC', ⟨h1, h3.trans h2.symm⟩, rfl⟩
  · exact validTrace_cons_iff.mpr ⟨⟨rfl, rfl⟩, validTrace_nil ltsA true⟩
  · intro T' href
    have hlen := href.length_eq
    cases T' with
    | nil => simp at hlen
    | cons t rest =>
      rcases isBTraceRefinement_cons_iff.mp href with ⟨htr, hop, _, _⟩
      have hfalse : t.op = false := htr.2.1
      rw [← hop] at hfalse
      exact Bool.noConfusion hfalse
  · intro T' heb
    cases heb with
    | direct halt htr _ _ =>
      have hop : _ = true := halt
      have hfalse : _ = false := htr.2.1
      rw [hop] at hfalse
      exact Bool.noConfusion hfalse
    | hidden hkind htr _ _ =>
      rcases hkind with hskip | halt
      · exact hskip
      · have hop : _ = true := halt
        have hfalse : _ = false := htr.2.1
        rw [hop] at hfalse
        exact Bool.noConfusion hfalse

/-- Non-implication 2 (`sec:soundness`, `main.tex:161`): even when every valid abstract trace of
`ltsA` can be refined into a concrete trace of `ltsC`, `ltsC` need not simulate `ltsA` (neither
under `flip sub` nor under `Cslib.LTS.Similarity`). -/
theorem traceRefinable_not_implies_simulation :
    ∃ (ltsA ltsC : LTS Bool Bool) (sub : Bool → Bool → Prop) (rootA rootC : Bool),
      sub rootA rootC ∧
      (∀ T, ValidTrace ltsA rootA T → ∃ T', IsBTraceRefinement ltsC sub rootC T T') ∧
      ¬ LTS.IsSimulation ltsC ltsA (flip sub) ∧
      ¬ LTS.Similarity ltsC ltsA rootC rootA := by
  let ltsA : LTS Bool Bool := ⟨fun s op s' ↦ s = false ∧ op = false ∧ s' = true⟩
  let ltsC : LTS Bool Bool := ⟨fun s op s' ↦ s = false ∧ s' = true⟩
  refine ⟨ltsA, ltsC, Eq, false, false, rfl, ?_, ?_, ?_⟩
  · intro T hval
    cases T with
    | nil => exact ⟨[], isBTraceRefinement_nil_iff.mpr rfl⟩
    | cons t rest =>
      rw [validTrace_cons_iff] at hval
      rcases hval with ⟨⟨h1, _, h3⟩, hrest⟩
      cases rest with
      | nil =>
        refine ⟨[t], isBTraceRefinement_cons_iff.mpr
          ⟨⟨h1, h3⟩, rfl, rfl, isBTraceRefinement_nil_iff.mpr rfl⟩⟩
      | cons t₂ _ =>
        rw [validTrace_cons_iff] at hrest
        rw [h3] at hrest
        exact Bool.noConfusion hrest.1.1
  · intro hsim
    obtain ⟨sA', htrA, _⟩ := hsim rfl true true ⟨rfl, rfl⟩
    exact Bool.noConfusion htrA.2.1
  · rintro ⟨r, hr, hsim⟩
    obtain ⟨sA', htrA, _⟩ := hsim hr true true ⟨rfl, rfl⟩
    exact Bool.noConfusion htrA.2.1

end Papers.arxiv_2207_14043
