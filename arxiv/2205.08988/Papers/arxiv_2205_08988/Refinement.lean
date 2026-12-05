module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Fabian Vu, David Geleßus,
   Atif Mashkoor, Michael Leuschel, Alexander Egyed, "Formalization of Advanced VOs semantics
   and VO Refinement", arXiv:2205.08988, https://arxiv.org/abs/2205.08988. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Cslib.Foundations.Semantics.LTS.TraceEq

/-!
# Event-B Refinement, Non-Linear Refinement, and Validation Obligations

This module formalizes the refinement, alternate view abstraction, instantiation refinement, and
validation obligation (VO) semantics of Sections 2–4 of Stock, Vu, Geleßus, Mashkoor, Leuschel,
and Egyed, *"Formalization of Advanced VOs semantics and VO Refinement"* (`arXiv:2205.08988`,
`main.tex`, §§2–4) on top of `Cslib.LTS`.

## Main definitions

- `EventLabel`: event labels extended with a stuttering `skip` event (`Cslib.HasTau`), modeling
  newly introduced concrete events (`main.tex:502-505`).
- `EventBMachine`: Event-B machine backed by a `Cslib.LTS` with initialization predicate and
  preserved state invariant.
- `EventBRefines`: classical Event-B refinement with event refinement map and gluing invariant
  (`main.tex:113-119, 170-177, 240`).
- `AlternateViewAbstraction`: non-linear alternate view abstraction defined by inverting classical
  refinement (`main.tex:327-333, 378`).
- `ConservativeGluingMachine`: flattening / gluing annotation without guard strengthening
  (`main.tex:335-349, 878`).
- `ValidationObligation`, `TraceRefinement`, `StateProjectionVO`: validation obligation semantics,
  inclusion (`⊆`, `⊂`), transformation (`=`), trace refinement, and projected state-space checks
  (`main.tex:166-225, 376-412`).

## Main results

- `eventBRefines_iff_weak_simulation`: exact correspondence between Event-B refinement and weak
  simulation in `Cslib.LTS`.
- `EventBRefines.refl`, `EventBRefines.trans`: reflexivity and transitivity of refinement chains.
- `EventBRefines.project_mTr`, `EventBRefines.project_trace`: stuttering trace projection.
- `alternateViewAbstraction_of_flattened_refinement`, `conservative_gluing_bisimilar`,
  `conservative_gluing_traceEq`: soundness of alternate view abstraction via flattening and
  conservative gluing (`main.tex:335-349, 378, 878`).
- `decomposition_shared_invariant_conflict`, `independent_decomposition_recomposes`: shared-variable
  decomposition conflict vs. independent-variable recomposition (`main.tex:242-254`).
- `instantiation_refinement_chain`, `instantiation_preserves_abstraction`: instantiation refinement
  chains and commutation with abstraction (`main.tex:382-412`).
- `vo_subset_imp_satisfies`, `vo_projection_transfer_of_abstraction`, `vo_trace_refinement_sound`:
  VO inclusion/transformation soundness and VO transfer under refinement and abstraction.
-/

public section

namespace Papers.arxiv_2205_08988

open Cslib

universe u v w u₁ u₂ u₃ v₁ v₂ v₃

/-! ### Event Labels with Stuttering (`skip`) -/

/-- Transition label for Event-B refinement: either a visible abstract event `event e` or a
stuttering (`skip`) transition corresponding to newly introduced concrete events
(`main.tex:502-505`). -/
inductive EventLabel (E : Type u) : Type u where
  /-- Silent stuttering step (`skip`). -/
  | skip : EventLabel E
  /-- Visible event label `e`. -/
  | event (e : E) : EventLabel E
  deriving DecidableEq, Repr

instance instHasTauEventLabel {E : Type u} : HasTau (EventLabel E) where
  τ := EventLabel.skip

instance instDecidableEqTauEventLabel {E : Type u} : DecidableEqTau (EventLabel E) := fun a ↦
  match a with
  | .skip => isTrue rfl
  | .event _ => isFalse (by intro h; cases h)

/-- Project a list of concrete events through an event refinement map `ρ`, dropping `skip` events
and extracting visible abstract events. -/
@[expose] def projectTrace {E₁ : Type u} {E₂ : Type v}
    (ρ : E₁ → EventLabel E₂) : List E₁ → List E₂
  | [] => []
  | e :: es =>
    match ρ e with
    | .skip => projectTrace ρ es
    | .event a => a :: projectTrace ρ es

/-- Lift an abstract trace into `EventLabel`-wrapped visible events. -/
@[expose] def liftTrace {E : Type u} (μs : List E) : List (EventLabel E) :=
  μs.map EventLabel.event

@[simp] theorem projectTrace_nil {E₁ : Type u} {E₂ : Type v} (ρ : E₁ → EventLabel E₂) :
    projectTrace ρ [] = [] := rfl

@[simp] theorem projectTrace_cons_skip {E₁ : Type u} {E₂ : Type v}
    {ρ : E₁ → EventLabel E₂} {e : E₁} {es : List E₁} (h : ρ e = .skip) :
    projectTrace ρ (e :: es) = projectTrace ρ es := by
  simp [projectTrace, h]

@[simp] theorem projectTrace_cons_event {E₁ : Type u} {E₂ : Type v}
    {ρ : E₁ → EventLabel E₂} {e : E₁} {a : E₂} {es : List E₁} (h : ρ e = .event a) :
    projectTrace ρ (e :: es) = a :: projectTrace ρ es := by
  simp [projectTrace, h]

theorem projectTrace_append {E₁ : Type u} {E₂ : Type v}
    (ρ : E₁ → EventLabel E₂) (μs νs : List E₁) :
    projectTrace ρ (μs ++ νs) = projectTrace ρ μs ++ projectTrace ρ νs := by
  induction μs with
  | nil => rfl
  | cons e es ih =>
    cases h : ρ e with
    | skip => simp [projectTrace, h, ih]
    | event a => simp [projectTrace, h, ih]

/-- Composition of two event refinement maps along a refinement chain `E₃ → E₂ → E₁`. -/
@[expose] def compEventMap {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
    (ρ₂ : E₃ → EventLabel E₂) (ρ₁ : E₂ → EventLabel E₁) : E₃ → EventLabel E₁ := fun e ↦
  match ρ₂ e with
  | .skip => .skip
  | .event e₂ => ρ₁ e₂

theorem projectTrace_compEventMap {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
    (ρ₂ : E₃ → EventLabel E₂) (ρ₁ : E₂ → EventLabel E₁) (μs : List E₃) :
    projectTrace (compEventMap ρ₂ ρ₁) μs = projectTrace ρ₁ (projectTrace ρ₂ μs) := by
  induction μs with
  | nil => rfl
  | cons e es ih =>
    cases h₂ : ρ₂ e with
    | skip =>
      have hcomp : compEventMap ρ₂ ρ₁ e = .skip := by simp [compEventMap, h₂]
      simp [projectTrace, h₂, hcomp, ih]
    | event e₂ =>
      cases h₁ : ρ₁ e₂ with
      | skip =>
        have hcomp : compEventMap ρ₂ ρ₁ e = .skip := by simp [compEventMap, h₂, h₁]
        simp [projectTrace, h₂, h₁, hcomp, ih]
      | event e₁ =>
        have hcomp : compEventMap ρ₂ ρ₁ e = .event e₁ := by simp [compEventMap, h₂, h₁]
        simp [projectTrace, h₂, h₁, hcomp, ih]

theorem liftTrace_projectTrace {E₁ : Type u} {E₂ : Type v}
    (ρ : E₁ → EventLabel E₂) (μs : List E₁) :
    liftTrace (projectTrace ρ μs) = (μs.map ρ).filter (· ≠ HasTau.τ) := by
  induction μs with
  | nil => rfl
  | cons e es ih =>
    cases h : ρ e with
    | skip =>
      have hdec : decide ((EventLabel.skip : EventLabel E₂) ≠ HasTau.τ) = false := rfl
      simp only [projectTrace, liftTrace, List.map_cons, List.filter_cons, h, hdec]
      exact ih
    | event a =>
      have hdec : decide ((EventLabel.event a : EventLabel E₂) ≠ HasTau.τ) = true := rfl
      simp only [projectTrace, liftTrace, List.map_cons, List.filter_cons, h, hdec]
      exact congrArg (List.cons (EventLabel.event a)) ih

/-! ### Event-B Machines on `Cslib.LTS` -/

/-- An Event-B machine represented on a `Cslib.LTS` with an initialization predicate and an
inductive state invariant preserved by all transitions (`main.tex:97-119`). -/
@[ext]
structure EventBMachine (S : Type u) (E : Type v) where
  /-- Underlying labeled transition system of machine events. -/
  lts : LTS S E
  /-- Initialization predicate (`event INITIALISATION`). -/
  init : Set S
  /-- Machine state invariant. -/
  inv : Set S
  /-- Every initial state establishes the invariant. -/
  init_inv : ∀ s, s ∈ init → s ∈ inv
  /-- Every transition preserves the invariant. -/
  tr_inv : lts.TrInv (· ∈ inv)

namespace EventBMachine

variable {S : Type u} {E : Type v} (M : EventBMachine S E)

/-- A state `s` is reachable in `M` if it can be reached from some initial state via a finite
sequence of transitions. -/
def Reachable (s : S) : Prop :=
  ∃ s₀ μs, s₀ ∈ M.init ∧ M.lts.MTr s₀ μs s

/-- Every reachable state satisfies the machine invariant (`Cslib.LTS.mtrInv_of_trInv`). -/
theorem Reachable.inv {s : S} (h : M.Reachable s) : s ∈ M.inv := by
  rcases h with ⟨s₀, μs, hinit, hmtr⟩
  exact LTS.mtrInv_of_trInv M.tr_inv s₀ μs s hmtr (M.init_inv s₀ hinit)

/-- Every initial state is reachable. -/
theorem reachable_of_init {s₀ : S} (h : s₀ ∈ M.init) : M.Reachable s₀ :=
  ⟨s₀, [], h, LTS.MTr.refl⟩

/-- Reachability is closed under single-step transitions. -/
theorem Reachable.step {s s' : S} {e : E} (h : M.Reachable s) (htr : M.lts.Tr s e s') :
    M.Reachable s' := by
  rcases h with ⟨s₀, μs, hinit, hmtr⟩
  exact ⟨s₀, μs ++ [e], hinit, LTS.MTr.stepR M.lts hmtr htr⟩

/-- Reachability is closed under multistep transitions. -/
theorem Reachable.mTr {s s' : S} {μs : List E} (h : M.Reachable s) (hmtr : M.lts.MTr s μs s') :
    M.Reachable s' := by
  rcases h with ⟨s₀, νs, hinit, hmtr₀⟩
  exact ⟨s₀, νs ++ μs, hinit, LTS.MTr.comp M.lts hmtr₀ hmtr⟩

/-- The set of finite traces starting from some initial state of `M`. -/
def traces : Set (List E) :=
  {μs | ∃ s₀, s₀ ∈ M.init ∧ μs ∈ M.lts.traces s₀}

/-- Invariant-restricted `Cslib.LTS` of `M`, whose transitions originate at invariant states. -/
@[expose] def invLTS : LTS S E where
  Tr s e s' := s ∈ M.inv ∧ M.lts.Tr s e s'

/-- `EventLabel`-lifted LTS of `M` (embedding every event `e` as `EventLabel.event e`, with no
`skip` transitions). -/
@[expose] def liftedLTS : LTS S (EventLabel E) where
  Tr s μ s' :=
    match μ with
    | .skip => False
    | .event e => s ∈ M.inv ∧ M.lts.Tr s e s'

/-- Relabeled LTS of `M` projecting concrete events `E` through `ρ : E → EventLabel E_A`. -/
@[expose] def projectedLTS {E_A : Type w} (ρ : E → EventLabel E_A) : LTS S (EventLabel E_A) where
  Tr s μ s' := ∃ e, ρ e = μ ∧ s ∈ M.inv ∧ M.lts.Tr s e s'

theorem liftedLTS_τSTr_iff {s₁ s₂ : S} :
    M.liftedLTS.τSTr s₁ s₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      exact False.elim hstep
  · rintro rfl
    exact LTS.τSTr.refl

theorem liftedLTS_sTr_skip_iff {s₁ s₂ : S} :
    M.liftedLTS.STr s₁ .skip s₂ ↔ s₁ = s₂ := by
  have hτ : (EventLabel.skip : EventLabel E) = HasTau.τ := rfl
  rw [hτ, LTS.sTr_τSTr_iff, M.liftedLTS_τSTr_iff]

theorem liftedLTS_sTr_event_iff {s₁ s₂ : S} {e : E} :
    M.liftedLTS.STr s₁ (.event e) s₂ ↔ s₁ ∈ M.inv ∧ M.lts.Tr s₁ e s₂ := by
  constructor
  · intro h
    cases h with
    | tr h₁ htr h₂ =>
      rw [M.liftedLTS_τSTr_iff] at h₁ h₂
      subst h₁
      subst h₂
      exact htr
  · intro h
    exact LTS.STr.single h

theorem liftedLTS_mTr_liftTrace_iff {s₁ s₂ : S} (hinv : s₁ ∈ M.inv) (μs : List E) :
    M.liftedLTS.MTr s₁ (liftTrace μs) s₂ ↔ M.lts.MTr s₁ μs s₂ := by
  induction μs generalizing s₁ with
  | nil =>
    simp [liftTrace]
  | cons e es ih =>
    simp only [liftTrace, List.map_cons, LTS.MTr.cons_iff]
    constructor
    · rintro ⟨s', ⟨_, htr⟩, hrest⟩
      exact ⟨s', htr, (ih (M.tr_inv s₁ e s' htr hinv)).mp hrest⟩
    · rintro ⟨s', htr, hrest⟩
      exact ⟨s', ⟨hinv, htr⟩, (ih (M.tr_inv s₁ e s' htr hinv)).mpr hrest⟩

theorem projectedLTS_mTr_of_mTr {E_A : Type w} (ρ : E → EventLabel E_A)
    {s₁ s₂ : S} (hinv : s₁ ∈ M.inv) {μs : List E} (hmtr : M.lts.MTr s₁ μs s₂) :
    (M.projectedLTS ρ).MTr s₁ (μs.map ρ) s₂ := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | @stepL s₁ e s₂ es s₃ htr hrest ih =>
    have hinv₂ : s₂ ∈ M.inv := M.tr_inv s₁ e s₂ htr hinv
    exact LTS.MTr.stepL ⟨e, rfl, hinv, htr⟩ (ih hinv₂)

theorem invLTS_mTr_iff {s₁ s₂ : S} (hinv : s₁ ∈ M.inv) (μs : List E) :
    M.invLTS.MTr s₁ μs s₂ ↔ M.lts.MTr s₁ μs s₂ := by
  induction μs generalizing s₁ with
  | nil => simp
  | cons e es ih =>
    simp only [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨t, ⟨_, htr⟩, hrest⟩
      exact ⟨t, htr, (ih (M.tr_inv s₁ e t htr hinv)).mp hrest⟩
    · rintro ⟨t, htr, hrest⟩
      exact ⟨t, ⟨hinv, htr⟩, (ih (M.tr_inv s₁ e t htr hinv)).mpr hrest⟩

end EventBMachine

/-! ### Classical Event-B Refinement & Equivalence with Weak Simulation -/

/-- Classical Event-B refinement (`C` refines `A` via event refinement map `ρ` and gluing
invariant `G`, `main.tex:113-119, 170-177, 240, 327-349`).

- `init_refines`: every concrete initial state is glued to some abstract initial state.
- `step_event`: every concrete event mapping to `event e_a` is simulated by an `e_a`-step of `A`
  preserving the gluing invariant.
- `step_skip`: every newly introduced concrete event mapping to `skip` preserves the gluing
  invariant while the abstract state stutters. -/
structure EventBRefines {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    (A : EventBMachine S_A E_A) (C : EventBMachine S_C E_C)
    (ρ : E_C → EventLabel E_A) (G : S_C → S_A → Prop) : Prop where
  /-- Initialization refinement: every concrete initial state has a glued abstract initial state. -/
  init_refines : ∀ c₀, c₀ ∈ C.init → ∃ a₀, a₀ ∈ A.init ∧ G c₀ a₀
  /-- Refining events (`ρ e_c = event e_a`) are simulated by `e_a` in `A`. -/
  step_event : ∀ ⦃c a c' e_c e_a⦄, c ∈ C.inv → a ∈ A.inv → G c a →
    C.lts.Tr c e_c c' → ρ e_c = .event e_a →
    ∃ a', A.lts.Tr a e_a a' ∧ G c' a'
  /-- New stuttering events (`ρ e_c = skip`) leave the glued abstract state unchanged. -/
  step_skip : ∀ ⦃c a c' e_c⦄, c ∈ C.inv → a ∈ A.inv → G c a →
    C.lts.Tr c e_c c' → ρ e_c = .skip → G c' a

/-- The invariant-enriched gluing relation between concrete and abstract states. -/
def gluedRel {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    (A : EventBMachine S_A E_A) (C : EventBMachine S_C E_C)
    (G : S_C → S_A → Prop) : S_C → S_A → Prop :=
  fun c a ↦ c ∈ C.inv ∧ a ∈ A.inv ∧ G c a

/-- Event-B refinement is equivalent to initialization refinement together with a `Cslib.LTS`
weak simulation from `C.projectedLTS ρ` to `A.liftedLTS.saturate`. -/
theorem eventBRefines_iff_weak_simulation
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    (A : EventBMachine S_A E_A) (C : EventBMachine S_C E_C)
    (ρ : E_C → EventLabel E_A) (G : S_C → S_A → Prop) :
    EventBRefines A C ρ G ↔
      (∀ c₀, c₀ ∈ C.init → ∃ a₀, a₀ ∈ A.init ∧ G c₀ a₀) ∧
      LTS.IsSimulation (C.projectedLTS ρ) A.liftedLTS.saturate (gluedRel A C G) := by
  constructor
  · intro href
    refine ⟨href.init_refines, ?_⟩
    rintro c a ⟨hc, ha, hg⟩ μ c' ⟨e_c, hρ, _, htr⟩
    have hc' : c' ∈ C.inv := C.tr_inv c e_c c' htr hc
    cases μ with
    | skip =>
      refine ⟨a, ?_, hc', ha, href.step_skip hc ha hg htr hρ⟩
      exact (A.liftedLTS_sTr_skip_iff).mpr rfl
    | event e_a =>
      obtain ⟨a', htrA, hg'⟩ := href.step_event hc ha hg htr hρ
      have ha' : a' ∈ A.inv := A.tr_inv a e_a a' htrA ha
      refine ⟨a', ?_, hc', ha', hg'⟩
      exact (A.liftedLTS_sTr_event_iff).mpr ⟨ha, htrA⟩
  · rintro ⟨hinit, hsim⟩
    refine ⟨hinit, ?_, ?_⟩
    · intro c a c' e_c e_a hc ha hg htr hρ
      obtain ⟨a', hstr, _, _, hg'⟩ :=
        hsim ⟨hc, ha, hg⟩ (.event e_a) c' ⟨e_c, hρ, hc, htr⟩
      exact ⟨a', ((A.liftedLTS_sTr_event_iff).mp hstr).2, hg'⟩
    · intro c a c' e_c hc ha hg htr hρ
      obtain ⟨a', hstr, _, _, hg'⟩ :=
        hsim ⟨hc, ha, hg⟩ .skip c' ⟨e_c, hρ, hc, htr⟩
      have haeq : a = a' := (A.liftedLTS_sTr_skip_iff).mp hstr
      simpa [haeq] using hg'

namespace EventBRefines

/-- Every Event-B machine refines itself via identity event labeling and equality. -/
theorem refl {S : Type u} {E : Type v} (M : EventBMachine S E) :
    EventBRefines M M EventLabel.event Eq where
  init_refines c₀ h := ⟨c₀, h, rfl⟩
  step_event c a c' e_c e_a _ _ hEq htr hρ := by
    subst hEq
    cases hρ
    exact ⟨c', htr, rfl⟩
  step_skip c a c' e_c _ _ _ _ hρ := by cases hρ

/-- Classical Event-B refinement chains compose transitively (`M₀ ⊑ M₁ ⊑ M₂` implies `M₀ ⊑ M₂`). -/
theorem trans
    {S₀ : Type u₁} {E₀ : Type v₁} {S₁ : Type u₂} {E₁ : Type v₂} {S₂ : Type u₃} {E₂ : Type v₃}
    {M₀ : EventBMachine S₀ E₀} {M₁ : EventBMachine S₁ E₁} {M₂ : EventBMachine S₂ E₂}
    {ρ₁ : E₁ → EventLabel E₀} {ρ₂ : E₂ → EventLabel E₁}
    {G₁ : S₁ → S₀ → Prop} {G₂ : S₂ → S₁ → Prop}
    (h₁ : EventBRefines M₀ M₁ ρ₁ G₁) (h₂ : EventBRefines M₁ M₂ ρ₂ G₂) :
    EventBRefines M₀ M₂ (compEventMap ρ₂ ρ₁)
      (fun s₂ s₀ ↦ ∃ s₁, s₁ ∈ M₁.inv ∧ G₂ s₂ s₁ ∧ G₁ s₁ s₀) where
  init_refines c₀ hc₀ := by
    obtain ⟨m₀, hm₀, hg₂⟩ := h₂.init_refines c₀ hc₀
    obtain ⟨a₀, ha₀, hg₁⟩ := h₁.init_refines m₀ hm₀
    exact ⟨a₀, ha₀, m₀, M₁.init_inv m₀ hm₀, hg₂, hg₁⟩
  step_event c a c' e₂ e₀ hc ha hcomp htr hρ := by
    rcases hcomp with ⟨m, hm, hg₂, hg₁⟩
    cases hρ₂ : ρ₂ e₂ with
    | skip =>
      simp [compEventMap, hρ₂] at hρ
    | event e₁ =>
      have hρ₁ : ρ₁ e₁ = .event e₀ := by simpa [compEventMap, hρ₂] using hρ
      obtain ⟨m', htr₁, hg₂'⟩ := h₂.step_event hc hm hg₂ htr hρ₂
      have hm' : m' ∈ M₁.inv := M₁.tr_inv m e₁ m' htr₁ hm
      obtain ⟨a', htr₀, hg₁'⟩ := h₁.step_event hm ha hg₁ htr₁ hρ₁
      exact ⟨a', htr₀, m', hm', hg₂', hg₁'⟩
  step_skip c a c' e₂ hc ha hcomp htr hρ := by
    rcases hcomp with ⟨m, hm, hg₂, hg₁⟩
    cases hρ₂ : ρ₂ e₂ with
    | skip =>
      exact ⟨m, hm, h₂.step_skip hc hm hg₂ htr hρ₂, hg₁⟩
    | event e₁ =>
      have hρ₁ : ρ₁ e₁ = .skip := by simpa [compEventMap, hρ₂] using hρ
      obtain ⟨m', htr₁, hg₂'⟩ := h₂.step_event hc hm hg₂ htr hρ₂
      have hm' : m' ∈ M₁.inv := M₁.tr_inv m e₁ m' htr₁ hm
      exact ⟨m', hm', hg₂', h₁.step_skip hm ha hg₁ htr₁ hρ₁⟩

/-- Every concrete multistep transition projects to an abstract multistep transition along
`projectTrace ρ`, preserving the gluing invariant. -/
theorem project_mTr
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    {A : EventBMachine S_A E_A} {C : EventBMachine S_C E_C}
    {ρ : E_C → EventLabel E_A} {G : S_C → S_A → Prop}
    (href : EventBRefines A C ρ G)
    {c c' : S_C} {a : S_A} {μs : List E_C}
    (hc : c ∈ C.inv) (ha : a ∈ A.inv) (hg : G c a) (hmtr : C.lts.MTr c μs c') :
    ∃ a', A.lts.MTr a (projectTrace ρ μs) a' ∧ G c' a' := by
  induction hmtr generalizing a with
  | refl => exact ⟨a, LTS.MTr.refl, hg⟩
  | @stepL c₁ e c₂ es c₃ htr hrest ih =>
    have hc₂ : c₂ ∈ C.inv := C.tr_inv c₁ e c₂ htr hc
    cases hρ : ρ e with
    | skip =>
      have hg₂ : G c₂ a := href.step_skip hc ha hg htr hρ
      obtain ⟨a', hmtrA, hg₃⟩ := ih hc₂ ha hg₂
      exact ⟨a', by simpa [projectTrace, hρ] using hmtrA, hg₃⟩
    | event e_a =>
      obtain ⟨a₂, htrA, hg₂⟩ := href.step_event hc ha hg htr hρ
      have ha₂ : a₂ ∈ A.inv := A.tr_inv a e_a a₂ htrA ha
      obtain ⟨a', hmtrA, hg₃⟩ := ih hc₂ ha₂ hg₂
      exact ⟨a', by simpa [projectTrace, hρ] using hmtrA.stepL htrA, hg₃⟩

/-- Concrete traces project into abstract traces (`projectTrace ρ '' C.traces ⊆ A.traces`),
equivalently matching `Cslib.LTS.SMTr` via `sMTr_iff_exists_mTr_filter`. -/
theorem project_trace
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    {A : EventBMachine S_A E_A} {C : EventBMachine S_C E_C}
    {ρ : E_C → EventLabel E_A} {G : S_C → S_A → Prop}
    (href : EventBRefines A C ρ G) {μs : List E_C} (hμs : μs ∈ C.traces) :
    projectTrace ρ μs ∈ A.traces := by
  rcases hμs with ⟨c₀, hc₀, c', hmtr⟩
  obtain ⟨a₀, ha₀, hg₀⟩ := href.init_refines c₀ hc₀
  obtain ⟨a', hmtrA, _⟩ :=
    href.project_mTr (C.init_inv c₀ hc₀) (A.init_inv a₀ ha₀) hg₀ hmtr
  exact ⟨a₀, ha₀, a', hmtrA⟩

/-- Every reachable concrete state is glued to some reachable abstract state. -/
theorem reachable_glued
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    {A : EventBMachine S_A E_A} {C : EventBMachine S_C E_C}
    {ρ : E_C → EventLabel E_A} {G : S_C → S_A → Prop}
    (href : EventBRefines A C ρ G) {c : S_C} (hreach : C.Reachable c) :
    ∃ a, A.Reachable a ∧ G c a := by
  rcases hreach with ⟨c₀, μs, hc₀, hmtr⟩
  obtain ⟨a₀, ha₀, hg₀⟩ := href.init_refines c₀ hc₀
  obtain ⟨a', hmtrA, hg'⟩ :=
    href.project_mTr (C.init_inv c₀ hc₀) (A.init_inv a₀ ha₀) hg₀ hmtr
  exact ⟨a', ⟨a₀, projectTrace ρ μs, ha₀, hmtrA⟩, hg'⟩

/-- Any property holding on all reachable states of `A` lifts via the gluing invariant to `C`. -/
theorem preserves_reachable_inv
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    {A : EventBMachine S_A E_A} {C : EventBMachine S_C E_C}
    {ρ : E_C → EventLabel E_A} {G : S_C → S_A → Prop}
    (href : EventBRefines A C ρ G) {P : S_A → Prop}
    (hP : ∀ a, A.Reachable a → P a) {c : S_C} (hc : C.Reachable c) :
    ∃ a, G c a ∧ P a := by
  obtain ⟨a, ha, hg⟩ := href.reachable_glued hc
  exact ⟨a, hg, hP a ha⟩

/-- Functional gluing invariants (`G c a ↔ a = f c`) transfer transition-level state-projection
properties from `A` down to `C` up to stuttering (`obs (f c') = obs (f c)`, modeling the dotted
projected transitions in `main.tex:878-905`). -/
theorem functional_preserves_state_projection
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂} {Obs : Type w}
    {A : EventBMachine S_A E_A} {C : EventBMachine S_C E_C}
    {ρ : E_C → EventLabel E_A} {f : S_C → S_A}
    (href : EventBRefines A C ρ (fun c a ↦ a = f c))
    (obs : S_A → Obs) (R : Obs → Obs → Prop)
    (hA : ∀ a e a', A.Reachable a → A.lts.Tr a e a' →
      obs a' = obs a ∨ R (obs a) (obs a'))
    {c c' : S_C} {e_c : E_C}
    (hc : C.Reachable c) (htr : C.lts.Tr c e_c c') :
    obs (f c') = obs (f c) ∨ R (obs (f c)) (obs (f c')) := by
  obtain ⟨a, haReach, rfl⟩ := href.reachable_glued hc
  cases hρ : ρ e_c with
  | skip =>
    have heq : f c = f c' := href.step_skip hc.inv haReach.inv rfl htr hρ
    exact Or.inl (congrArg obs heq.symm)
  | event e_a =>
    obtain ⟨a', htrA, ha'⟩ := href.step_event hc.inv haReach.inv rfl htr hρ
    subst ha'
    exact hA (f c) e_a (f c') haReach htrA

end EventBRefines

/-! ### Non-Linear Refinement: Alternate View Abstraction (§4.1, `main.tex:261-380`) -/

/-- Alternate view abstraction (`main.tex:327-333`): `AM` is an alternate view abstraction of `M`
if and only if `M` is a valid refinement of `AM`. -/
def AlternateViewAbstraction
    {S_M : Type u₁} {E_M : Type v₁} {S_A : Type u₂} {E_A : Type v₂}
    (M : EventBMachine S_M E_M) (AM : EventBMachine S_A E_A)
    (ρ : E_M → EventLabel E_A) (G : S_M → S_A → Prop) : Prop :=
  EventBRefines AM M ρ G

/-- Equivalence characterizing alternate view abstraction by inverting classical refinement
(`main.tex:328-329, 378`). -/
theorem alternateViewAbstraction_iff_refines
    {S_M : Type u₁} {E_M : Type v₁} {S_A : Type u₂} {E_A : Type v₂}
    (M : EventBMachine S_M E_M) (AM : EventBMachine S_A E_A)
    (ρ : E_M → EventLabel E_A) (G : S_M → S_A → Prop) :
    AlternateViewAbstraction M AM ρ G ↔ EventBRefines AM M ρ G :=
  Iff.rfl

/-- Behavioral equivalence between two Event-B machines over the same event alphabet: a strong
`Cslib.LTS.IsBisimulation` on their invariant-restricted LTSs matching initial states
(`main.tex:344-348, 762`). -/
structure BehaviorEquiv {S₁ : Type u₁} {S₂ : Type u₂} {E : Type v}
    (M₁ : EventBMachine S₁ E) (M₂ : EventBMachine S₂ E)
    (B : S₁ → S₂ → Prop) : Prop where
  /-- Every initial state of `M₁` is matched by a bisimilar initial state of `M₂`. -/
  init_left : ∀ s₁, s₁ ∈ M₁.init → ∃ s₂, s₂ ∈ M₂.init ∧ B s₁ s₂
  /-- Every initial state of `M₂` is matched by a bisimilar initial state of `M₁`. -/
  init_right : ∀ s₂, s₂ ∈ M₂.init → ∃ s₁, s₁ ∈ M₁.init ∧ B s₁ s₂
  /-- `B` relates only invariant states. -/
  inv_left : ∀ ⦃s₁ s₂⦄, B s₁ s₂ → s₁ ∈ M₁.inv
  /-- `B` relates only invariant states on the right. -/
  inv_right : ∀ ⦃s₁ s₂⦄, B s₁ s₂ → s₂ ∈ M₂.inv
  /-- `B` is a strong `Cslib.LTS` bisimulation on the invariant-restricted LTSs. -/
  bisim : LTS.IsBisimulation M₁.invLTS M₂.invLTS B

/-- Any behavioral equivalence induces exact trace equality between the two machines. -/
theorem BehaviorEquiv.traces_eq {S₁ : Type u₁} {S₂ : Type u₂} {E : Type v}
    {M₁ : EventBMachine S₁ E} {M₂ : EventBMachine S₂ E} {B : S₁ → S₂ → Prop}
    (heq : BehaviorEquiv M₁ M₂ B) :
    M₁.traces = M₂.traces := by
  ext μs
  constructor
  · rintro ⟨s₁, hs₁, t₁, hmtr₁⟩
    obtain ⟨s₂, hs₂, hB⟩ := heq.init_left s₁ hs₁
    have hinv₁ : s₁ ∈ M₁.inv := M₁.init_inv s₁ hs₁
    have hinv₂ : s₂ ∈ M₂.inv := M₂.init_inv s₂ hs₂
    have htrEq : LTS.TraceEq M₁.invLTS M₂.invLTS s₁ s₂ := heq.bisim.traceEq hB
    have hmem₁ : μs ∈ M₁.invLTS.traces s₁ := ⟨t₁, (M₁.invLTS_mTr_iff hinv₁ μs).mpr hmtr₁⟩
    have hmem₂ : μs ∈ M₂.invLTS.traces s₂ := htrEq ▸ hmem₁
    rcases hmem₂ with ⟨t₂, hmtr₂⟩
    exact ⟨s₂, hs₂, t₂, (M₂.invLTS_mTr_iff hinv₂ μs).mp hmtr₂⟩
  · rintro ⟨s₂, hs₂, t₂, hmtr₂⟩
    obtain ⟨s₁, hs₁, hB⟩ := heq.init_right s₂ hs₂
    have hinv₁ : s₁ ∈ M₁.inv := M₁.init_inv s₁ hs₁
    have hinv₂ : s₂ ∈ M₂.inv := M₂.init_inv s₂ hs₂
    have htrEq : LTS.TraceEq M₁.invLTS M₂.invLTS s₁ s₂ := heq.bisim.traceEq hB
    have hmem₂ : μs ∈ M₂.invLTS.traces s₂ := ⟨t₂, (M₂.invLTS_mTr_iff hinv₂ μs).mpr hmtr₂⟩
    have hmem₁ : μs ∈ M₁.invLTS.traces s₁ := htrEq.symm ▸ hmem₂
    rcases hmem₁ with ⟨t₁, hmtr₁⟩
    exact ⟨s₁, hs₁, t₁, (M₁.invLTS_mTr_iff hinv₁ μs).mp hmtr₁⟩

/-- **Soundness of Alternate View Abstraction via Flattening** (`main.tex:335-349, 378`):
If a flattened machine `MM_md` is behaviorally equivalent to `MM` (`BehaviorEquiv MM MM_md B`)
and `MM_md` refines `AM` via `(ρ, G)`, then `AM` is a valid alternate view abstraction of `MM`
under the composed gluing invariant `Relation.Comp B G`. -/
theorem alternateViewAbstraction_of_flattened_refinement
    {S_M : Type u₁} {S_F : Type u₂} {S_A : Type u₃} {E_M : Type v₁} {E_A : Type v₂}
    {MM : EventBMachine S_M E_M} {MM_md : EventBMachine S_F E_M} {AM : EventBMachine S_A E_A}
    {B : S_M → S_F → Prop} {ρ : E_M → EventLabel E_A} {G : S_F → S_A → Prop}
    (heq : BehaviorEquiv MM MM_md B) (href : EventBRefines AM MM_md ρ G) :
    AlternateViewAbstraction MM AM ρ (Relation.Comp B G) where
  init_refines s₀ hs₀ := by
    obtain ⟨f₀, hf₀, hB⟩ := heq.init_left s₀ hs₀
    obtain ⟨a₀, ha₀, hG⟩ := href.init_refines f₀ hf₀
    exact ⟨a₀, ha₀, f₀, hB, hG⟩
  step_event s a s' e_m e_a hs ha hcomp htr hρ := by
    rcases hcomp with ⟨f, hB, hG⟩
    obtain ⟨f', ⟨_, htrF⟩, hB'⟩ := (heq.bisim hB e_m).1 s' ⟨hs, htr⟩
    obtain ⟨a', htrA, hG'⟩ := href.step_event (heq.inv_right hB) ha hG htrF hρ
    exact ⟨a', htrA, f', hB', hG'⟩
  step_skip s a s' e_m hs ha hcomp htr hρ := by
    rcases hcomp with ⟨f, hB, hG⟩
    obtain ⟨f', ⟨_, htrF⟩, hB'⟩ := (heq.bisim hB e_m).1 s' ⟨hs, htr⟩
    exact ⟨f', hB', href.step_skip (heq.inv_right hB) ha hG htrF hρ⟩

/-- Conservative gluing extension (`main.tex:347, 878`): enriching a machine `M` with an
abstract-view component determined functionally by `f : S → S_A` (a gluing invariant derived
purely from `M`'s existing state, strengthening no guard). -/
@[expose] def conservativeGluingMachine {S : Type u} {S_A : Type w} {E : Type v}
    (M : EventBMachine S E) (f : S → S_A) : EventBMachine (S × S_A) E where
  lts := { Tr := fun p e q ↦ M.lts.Tr p.1 e q.1 ∧ q.2 = f q.1 }
  init := {p | p.1 ∈ M.init ∧ p.2 = f p.1}
  inv := {p | p.1 ∈ M.inv ∧ p.2 = f p.1}
  init_inv p hp := ⟨M.init_inv p.1 hp.1, hp.2⟩
  tr_inv p e q htr hp := ⟨M.tr_inv p.1 e q.1 htr.1 hp.1, htr.2⟩

/-- Conservative functional gluing produces a strongly bisimilar machine (`main.tex:347, 878`). -/
theorem conservative_gluing_bisimilar {S : Type u} {S_A : Type w} {E : Type v}
    (M : EventBMachine S E) (f : S → S_A) :
    BehaviorEquiv M (conservativeGluingMachine M f)
      (fun s p ↦ s ∈ M.inv ∧ p = (s, f s)) where
  init_left s hs := ⟨(s, f s), ⟨hs, rfl⟩, M.init_inv s hs, rfl⟩
  init_right p hp := ⟨p.1, hp.1, M.init_inv p.1 hp.1, Prod.ext rfl hp.2⟩
  inv_left _ _ h := h.1
  inv_right _ _ h := by
    rcases h with ⟨hinv, rfl⟩
    exact ⟨hinv, rfl⟩
  bisim := by
    rintro s p ⟨hinv, rfl⟩ e
    constructor
    · rintro s' ⟨_, htr⟩
      exact ⟨(s', f s'), ⟨⟨hinv, rfl⟩, htr, rfl⟩, M.tr_inv s e s' htr hinv, rfl⟩
    · rintro ⟨s', a'⟩ ⟨_, htr, ha'⟩
      dsimp only at htr ha'
      subst ha'
      exact ⟨s', ⟨hinv, htr⟩, M.tr_inv s e s' htr hinv, rfl⟩

/-- Conservative functional gluing preserves the exact set of machine traces. -/
theorem conservative_gluing_traceEq {S : Type u} {S_A : Type w} {E : Type v}
    (M : EventBMachine S E) (f : S → S_A) :
    M.traces = (conservativeGluingMachine M f).traces :=
  (conservative_gluing_bisimilar M f).traces_eq

/-! ### Shared-Variable Decomposition Conflict vs. Independence (§4, `main.tex:242-254`) -/

/-- The shared-variable decomposition conflict from `main.tex:248-253`: if an original machine with
invariant `a ∈ [1, 5]` is decomposed into sub-component `A` (refining to `a ∈ [3, 5]`) and
sub-component `B` (refining to `a ∈ [1, 3]`), then there exist invariant-preserving transitions in
`A` and `B` that violate the other sub-component's invariant, preventing conflict-free
recomposition. -/
theorem decomposition_shared_invariant_conflict :
    let origInv : ℕ → Prop := fun a ↦ 1 ≤ a ∧ a ≤ 5
    let invA : ℕ → Prop := fun a ↦ 3 ≤ a ∧ a ≤ 5
    let invB : ℕ → Prop := fun a ↦ 1 ≤ a ∧ a ≤ 3
    (∀ a, invA a → origInv a) ∧ (∀ a, invB a → origInv a) ∧
      (∃ a a', (invA a ∧ invB a) ∧ invA a' ∧ ¬invB a') ∧
      (∃ a a', (invA a ∧ invB a) ∧ invB a' ∧ ¬invA a') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ⟨h1, h2⟩; omega
  · intro a ⟨h1, h2⟩; omega
  · exact ⟨3, 4, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩, by omega⟩
  · exact ⟨3, 2, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩, by omega⟩

/-- Independent sub-components with disjoint state spaces (`S₁` and `S₂`) recompose without
conflict into a product Event-B machine refined by independent refinements of each component
(`main.tex:252`). -/
@[expose] def independentProductMachine {S₁ : Type u₁} {E₁ : Type v₁}
    {S₂ : Type u₂} {E₂ : Type v₂}
    (M₁ : EventBMachine S₁ E₁) (M₂ : EventBMachine S₂ E₂) :
    EventBMachine (S₁ × S₂) (E₁ ⊕ E₂) where
  lts := {
    Tr := fun p e q ↦
      match e with
      | .inl e₁ => M₁.lts.Tr p.1 e₁ q.1 ∧ q.2 = p.2
      | .inr e₂ => q.1 = p.1 ∧ M₂.lts.Tr p.2 e₂ q.2
  }
  init := {p | p.1 ∈ M₁.init ∧ p.2 ∈ M₂.init}
  inv := {p | p.1 ∈ M₁.inv ∧ p.2 ∈ M₂.inv}
  init_inv p hp := ⟨M₁.init_inv p.1 hp.1, M₂.init_inv p.2 hp.2⟩
  tr_inv p e q htr hp := by
    cases e with
    | inl e₁ => exact ⟨M₁.tr_inv p.1 e₁ q.1 htr.1 hp.1, htr.2.symm ▸ hp.2⟩
    | inr e₂ => exact ⟨htr.1.symm ▸ hp.1, M₂.tr_inv p.2 e₂ q.2 htr.2 hp.2⟩

/-- Independent refinements of disjoint-variable sub-components recompose cleanly into a
refinement of their independent product (`main.tex:252`). -/
theorem independent_decomposition_recomposes
    {S_A₁ : Type u₁} {E_A₁ : Type v₁} {S_A₂ : Type u₂} {E_A₂ : Type v₂}
    {S_C₁ : Type u₁} {E_C₁ : Type v₁} {S_C₂ : Type u₂} {E_C₂ : Type v₂}
    {A₁ : EventBMachine S_A₁ E_A₁} {A₂ : EventBMachine S_A₂ E_A₂}
    {C₁ : EventBMachine S_C₁ E_C₁} {C₂ : EventBMachine S_C₂ E_C₂}
    {ρ₁ : E_C₁ → EventLabel E_A₁} {ρ₂ : E_C₂ → EventLabel E_A₂}
    {G₁ : S_C₁ → S_A₁ → Prop} {G₂ : S_C₂ → S_A₂ → Prop}
    (h₁ : EventBRefines A₁ C₁ ρ₁ G₁) (h₂ : EventBRefines A₂ C₂ ρ₂ G₂) :
    EventBRefines (independentProductMachine A₁ A₂) (independentProductMachine C₁ C₂)
      (fun e ↦ match e with
        | .inl e₁ => match ρ₁ e₁ with | .skip => .skip | .event a₁ => .event (.inl a₁)
        | .inr e₂ => match ρ₂ e₂ with | .skip => .skip | .event a₂ => .event (.inr a₂))
      (fun c a ↦ G₁ c.1 a.1 ∧ G₂ c.2 a.2) where
  init_refines c₀ hc₀ := by
    obtain ⟨a₁, ha₁, hg₁⟩ := h₁.init_refines c₀.1 hc₀.1
    obtain ⟨a₂, ha₂, hg₂⟩ := h₂.init_refines c₀.2 hc₀.2
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, hg₁, hg₂⟩
  step_event c a c' e e_a hc ha hg htr hρ := by
    cases e with
    | inl e₁ =>
      cases hρ₁ : ρ₁ e₁ with
      | skip => simp [hρ₁] at hρ
      | event a₁ =>
        have haeq : EventLabel.event (Sum.inl a₁ : E_A₁ ⊕ E_A₂) = .event e_a := by
          simpa [hρ₁] using hρ
        cases haeq
        obtain ⟨a₁', htrA₁, hg₁'⟩ := h₁.step_event hc.1 ha.1 hg.1 htr.1 hρ₁
        exact ⟨(a₁', a.2), ⟨htrA₁, rfl⟩, hg₁', htr.2.symm ▸ hg.2⟩
    | inr e₂ =>
      cases hρ₂ : ρ₂ e₂ with
      | skip => simp [hρ₂] at hρ
      | event a₂ =>
        have haeq : EventLabel.event (Sum.inr a₂ : E_A₁ ⊕ E_A₂) = .event e_a := by
          simpa [hρ₂] using hρ
        cases haeq
        obtain ⟨a₂', htrA₂, hg₂'⟩ := h₂.step_event hc.2 ha.2 hg.2 htr.2 hρ₂
        exact ⟨(a.1, a₂'), ⟨rfl, htrA₂⟩, htr.1.symm ▸ hg.1, hg₂'⟩
  step_skip c a c' e hc ha hg htr hρ := by
    cases e with
    | inl e₁ =>
      cases hρ₁ : ρ₁ e₁ with
      | skip => exact ⟨h₁.step_skip hc.1 ha.1 hg.1 htr.1 hρ₁, htr.2.symm ▸ hg.2⟩
      | event a₁ => simp [hρ₁] at hρ
    | inr e₂ =>
      cases hρ₂ : ρ₂ e₂ with
      | skip => exact ⟨htr.1.symm ▸ hg.1, h₂.step_skip hc.2 ha.2 hg.2 htr.2 hρ₂⟩
      | event a₂ => simp [hρ₂] at hρ

/-! ### Instantiation Refinement & Connection with Abstractions (§4.2, `main.tex:382-419`) -/

/-- Instantiating a context-parameterized refinement chain `M₁ ctx ⊑ M₂ ctx ⊑ M₃ ctx` at a
concrete context `ctx₀` produces a proper refinement chain between the instantiated machines
(`I_M1 ⊑ I_M2 ⊑ I_M3`, `main.tex:408-411`). -/
theorem instantiation_refinement_chain
    {Ctx : Type w}
    {S₁ : Ctx → Type u₁} {E₁ : Ctx → Type v₁}
    {S₂ : Ctx → Type u₂} {E₂ : Ctx → Type v₂}
    {S₃ : Ctx → Type u₃} {E₃ : Ctx → Type v₃}
    (M₁ : ∀ ctx, EventBMachine (S₁ ctx) (E₁ ctx))
    (M₂ : ∀ ctx, EventBMachine (S₂ ctx) (E₂ ctx))
    (M₃ : ∀ ctx, EventBMachine (S₃ ctx) (E₃ ctx))
    (ρ₁₂ : ∀ ctx, E₂ ctx → EventLabel (E₁ ctx))
    (ρ₂₃ : ∀ ctx, E₃ ctx → EventLabel (E₂ ctx))
    (G₁₂ : ∀ ctx, S₂ ctx → S₁ ctx → Prop)
    (G₂₃ : ∀ ctx, S₃ ctx → S₂ ctx → Prop)
    (h₁₂ : ∀ ctx, EventBRefines (M₁ ctx) (M₂ ctx) (ρ₁₂ ctx) (G₁₂ ctx))
    (h₂₃ : ∀ ctx, EventBRefines (M₂ ctx) (M₃ ctx) (ρ₂₃ ctx) (G₂₃ ctx))
    (ctx₀ : Ctx) :
    EventBRefines (M₁ ctx₀) (M₂ ctx₀) (ρ₁₂ ctx₀) (G₁₂ ctx₀) ∧
      EventBRefines (M₂ ctx₀) (M₃ ctx₀) (ρ₂₃ ctx₀) (G₂₃ ctx₀) ∧
      EventBRefines (M₁ ctx₀) (M₃ ctx₀) (compEventMap (ρ₂₃ ctx₀) (ρ₁₂ ctx₀))
        (fun s₃ s₁ ↦ ∃ s₂, s₂ ∈ (M₂ ctx₀).inv ∧ G₂₃ ctx₀ s₃ s₂ ∧ G₁₂ ctx₀ s₂ s₁) :=
  ⟨h₁₂ ctx₀, h₂₃ ctx₀, (h₁₂ ctx₀).trans (h₂₃ ctx₀)⟩

/-- **Connection between Instantiation and Abstraction** (§4.2.1, `main.tex:389-393`):
If `A ctx` is an alternate view abstraction of `M ctx` via `(ρ ctx, G ctx)`, then for any
concrete instantiation `ctx₀`, `A ctx₀` (`A2_b`) is a valid alternate view abstraction of
`M ctx₀` (`M2_b`) using the exact same gluing invariant `G ctx₀`. -/
theorem instantiation_preserves_abstraction
    {Ctx : Type w}
    {S_M : Ctx → Type u₁} {E_M : Ctx → Type v₁}
    {S_A : Ctx → Type u₂} {E_A : Ctx → Type v₂}
    (M : ∀ ctx, EventBMachine (S_M ctx) (E_M ctx))
    (A : ∀ ctx, EventBMachine (S_A ctx) (E_A ctx))
    (ρ : ∀ ctx, E_M ctx → EventLabel (E_A ctx))
    (G : ∀ ctx, S_M ctx → S_A ctx → Prop)
    (habs : ∀ ctx, AlternateViewAbstraction (M ctx) (A ctx) (ρ ctx) (G ctx))
    (ctx₀ : Ctx) :
    AlternateViewAbstraction (M ctx₀) (A ctx₀) (ρ ctx₀) (G ctx₀) :=
  habs ctx₀

/-! ### Validation Obligations (VOs), VO Inclusion, VO Transformation, and Transfer (§3, §4.1.3) -/

/-- A validation task on Event-B machines of type `(S, E)` is a predicate validated against a
machine (`main.tex:130-157`). -/
abbrev ValidationTask (S : Type u) (E : Type v) := EventBMachine S E → Prop

/-- A Validation Obligation (VO) is a collection (set) of validation tasks validating a
requirement (`main.tex:130-224`, e.g. `VO2 = TR2.1 & TR2.2 & ...`, `VO3 = MC; (SPRJ1 & ...)`). -/
abbrev ValidationObligation (S : Type u) (E : Type v) := Set (ValidationTask S E)

/-- A machine `M` satisfies a validation obligation `VO` if it satisfies every validation task
in `VO`. -/
def SatisfiesVO {S : Type u} {E : Type v}
    (M : EventBMachine S E) (VO : ValidationObligation S E) : Prop :=
  ∀ vt ∈ VO, vt M

/-- Characterization of `SatisfiesVO`. -/
theorem satisfiesVO_iff {S : Type u} {E : Type v}
    (M : EventBMachine S E) (VO : ValidationObligation S E) :
    SatisfiesVO M VO ↔ ∀ vt ∈ VO, vt M :=
  Iff.rfl

/-- Semantic equivalence of two validation obligations (VO transformation `VO1.1 = VO2`,
`main.tex:219-224`): both VOs are satisfied by the exact same Event-B machines. -/
def VOEquiv {S : Type u} {E : Type v}
    (VO₁ VO₂ : ValidationObligation S E) : Prop :=
  ∀ M : EventBMachine S E, SatisfiesVO M VO₁ ↔ SatisfiesVO M VO₂

/-- Inclusion `VO₁ ⊆ VO₂` ensures that validating `VO₂` automatically validates `VO₁`
(`main.tex:213-221`). -/
theorem vo_subset_imp_satisfies {S : Type u} {E : Type v}
    {M : EventBMachine S E} {VO₁ VO₂ : ValidationObligation S E}
    (hsub : VO₁ ⊆ VO₂) (h₂ : SatisfiesVO M VO₂) :
    SatisfiesVO M VO₁ :=
  fun vt hvt ↦ h₂ vt (hsub hvt)

/-- Strict enhancement `VO₁ ⊂ VO₂` allows abandoning `VO₁` while continuing refinement with `VO₂`
(`main.tex:213-215`). -/
theorem vo_ssubset_imp_satisfies {S : Type u} {E : Type v}
    {M : EventBMachine S E} {VO₁ VO₂ : ValidationObligation S E}
    (hssub : VO₁ ⊂ VO₂) (h₂ : SatisfiesVO M VO₂) :
    SatisfiesVO M VO₁ :=
  vo_subset_imp_satisfies hssub.subset h₂

/-- Equality of VOs implies semantic equivalence (`VO transformation`, `main.tex:221-223`). -/
theorem vo_equiv_of_eq {S : Type u} {E : Type v}
    {VO₁ VO₂ : ValidationObligation S E} (h : VO₁ = VO₂) :
    VOEquiv VO₁ VO₂ := fun _ ↦ h ▸ Iff.rfl

/-- Semantic VO equivalence is an equivalence relation. -/
theorem voEquiv_equivalence (S : Type u) (E : Type v) :
    Equivalence (@VOEquiv S E) where
  refl _ _ := Iff.rfl
  symm h M := (h M).symm
  trans h₁ h₂ M := (h₁ M).trans (h₂ M)

/-- Trace replay validation task `TR(trace)` with postcondition `post`
(`main.tex:489-509, 665-680`): checks that `trace` is executable from an initial state and ends in
a state satisfying `post`. -/
def traceReplayTask {S : Type u} {E : Type v}
    (trace : List E) (post : S → Prop) : ValidationTask S E :=
  fun M ↦ ∃ s₀ s, s₀ ∈ M.init ∧ M.lts.MTr s₀ trace s ∧ post s

/-- Characterization of `traceReplayTask`. -/
theorem traceReplayTask_iff {S : Type u} {E : Type v}
    (trace : List E) (post : S → Prop) (M : EventBMachine S E) :
    traceReplayTask trace post M ↔ ∃ s₀ s, s₀ ∈ M.init ∧ M.lts.MTr s₀ trace s ∧ post s :=
  Iff.rfl

/-- State-space projection validation task `MC; SPRJ(obs)` (`main.tex:860-905`): checks that
every reachable transition of `M` either stutters under `obs` or obeys the allowed transition
relation `R` on projected observations. -/
def stateProjectionTask {S : Type u} {E : Type v} {Obs : Type w}
    (obs : S → Obs) (R : Obs → Obs → Prop) : ValidationTask S E :=
  fun M ↦ ∀ s e s', M.Reachable s → M.lts.Tr s e s' →
    obs s' = obs s ∨ R (obs s) (obs s')

/-- Characterization of `stateProjectionTask`. -/
theorem stateProjectionTask_iff {S : Type u} {E : Type v} {Obs : Type w}
    (obs : S → Obs) (R : Obs → Obs → Prop) (M : EventBMachine S E) :
    stateProjectionTask obs R M ↔
      ∀ s e s', M.Reachable s → M.lts.Tr s e s' → obs s' = obs s ∨ R (obs s) (obs s') :=
  Iff.rfl

/-- A concrete trace `τ_C` is a trace refinement of an abstract trace `τ_A` under event refinement
map `ρ` if projecting `τ_C` (dropping `skip` transitions and mapping split events) recovers `τ_A`
(`main.tex:498-509`). -/
def TraceRefinement {E_A : Type u} {E_C : Type v}
    (ρ : E_C → EventLabel E_A) (τ_A : List E_A) (τ_C : List E_C) : Prop :=
  projectTrace ρ τ_C = τ_A

/-- Characterization of `TraceRefinement`. -/
theorem traceRefinement_iff {E_A : Type u} {E_C : Type v}
    (ρ : E_C → EventLabel E_A) (τ_A : List E_A) (τ_C : List E_C) :
    TraceRefinement ρ τ_A τ_C ↔ projectTrace ρ τ_C = τ_A :=
  Iff.rfl

/-- **Soundness of VO Trace Refinement** (`main.tex:498-509`):
If `C` refines `A` via `(ρ, G)` and a concrete trace `τ_C` refines `τ_A` and satisfies a concrete
trace-replay task whose postcondition implies `∃ a, G c a ∧ postA a`, then `τ_A` satisfies the
abstract trace-replay task on `A`. -/
theorem vo_trace_refinement_sound
    {S_A : Type u₁} {E_A : Type v₁} {S_C : Type u₂} {E_C : Type v₂}
    {A : EventBMachine S_A E_A} {C : EventBMachine S_C E_C}
    {ρ : E_C → EventLabel E_A} {G : S_C → S_A → Prop}
    (href : EventBRefines A C ρ G)
    {τ_A : List E_A} {τ_C : List E_C} (htrRef : TraceRefinement ρ τ_A τ_C)
    {postA : S_A → Prop} {postC : S_C → Prop}
    (hpost : ∀ c a, G c a → postC c → postA a)
    (hC : traceReplayTask τ_C postC C) :
    traceReplayTask τ_A postA A := by
  rcases hC with ⟨c₀, c, hc₀, hmtrC, hpostC⟩
  obtain ⟨a₀, ha₀, hg₀⟩ := href.init_refines c₀ hc₀
  obtain ⟨a, hmtrA, hg⟩ :=
    href.project_mTr (C.init_inv c₀ hc₀) (A.init_inv a₀ ha₀) hg₀ hmtrC
  rw [htrRef] at hmtrA
  exact ⟨a₀, a, ha₀, hmtrA, hpost c a hg hpostC⟩

/-- **VO Projection Transfer from an Alternate View Abstraction** (`main.tex:378-380, 878-905`):
If `AM` is an alternate view abstraction of `M` via a functional gluing invariant `f : S_M → S_A`,
and `AM` satisfies a state-space projection VO `SPRJ(obs)` for transition relation `R`, then `M`
automatically satisfies the translated state-space projection VO `SPRJ(obs ∘ f)` for `R`. -/
theorem vo_projection_transfer_of_abstraction
    {S_M : Type u₁} {E_M : Type v₁} {S_A : Type u₂} {E_A : Type v₂} {Obs : Type w}
    {M : EventBMachine S_M E_M} {AM : EventBMachine S_A E_A}
    {ρ : E_M → EventLabel E_A} {f : S_M → S_A}
    (habs : AlternateViewAbstraction M AM ρ (fun c a ↦ a = f c))
    (obs : S_A → Obs) (R : Obs → Obs → Prop)
    (hVO : SatisfiesVO AM {stateProjectionTask obs R}) :
    SatisfiesVO M {stateProjectionTask (obs ∘ f) R} := by
  intro vt hvt
  have hEq : vt = stateProjectionTask (obs ∘ f) R := Set.mem_singleton_iff.mp hvt
  subst hEq
  intro c e c' hc htr
  exact habs.functional_preserves_state_projection obs R
    (hVO (stateProjectionTask obs R) (Set.mem_singleton _)) hc htr

end Papers.arxiv_2205_08988
