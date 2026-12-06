module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Attie, William Cocke, "Model Repair
   via Symmetry", arXiv:2204.11376, https://arxiv.org/abs/2204.11376. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2204_11376.Bisimulation

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Repair and Extraction of Concurrent Programs

Formalization of Section 6 of Paul Attie and William Cocke, *Model Repair via Symmetry*
(`arXiv:2204.11376`): concurrent programs `P = P₁ ∥ … ∥ Pₙ`, global states, syntactic guards and
shared-variable assignments, process-permutation symmetry groups, program extraction from a
repaired symmetry-reduced Kripke structure (Section `sec:prog-extraction`), Theorem
`thm:correctRepair`, and Lemma `lem:correctRepair`.

## Main definitions

- `Papers.arxiv_2204_11376.GlobalState`, `Papers.arxiv_2204_11376.Guard`,
  `Papers.arxiv_2204_11376.Assignment`, `Papers.arxiv_2204_11376.ProcessAction`, and
  `Papers.arxiv_2204_11376.ConcurrentProgram`: Syntax and execution semantics of symmetric
  finite-state concurrent programs with local states, local atomic propositions, and shared
  variables.
- `Papers.arxiv_2204_11376.IsPermSymmetry` and `Papers.arxiv_2204_11376.permSubgroup`:
  Embedding of a process-permutation symmetry group `H ≤ Equiv.Perm ι` into `StateMapping M`.
- `Papers.arxiv_2204_11376.extractedGuard`, `Papers.arxiv_2204_11376.extractedAssign`,
  `Papers.arxiv_2204_11376.extractedAction`, and `Papers.arxiv_2204_11376.extractProgram`:
  Extraction of `G`-closed concurrent program actions from lifted single-process transitions of a
  repaired quotient structure `N'`.
- `Papers.arxiv_2204_11376.extractedKripke`: The global state transition diagram `M'` generated
  by the extracted concurrent program `P'`.

## Main results

- `Papers.arxiv_2204_11376.extractedGuard_unique_state`: Given injective local labeling,
  `s ↾ i` together with the extracted guard `B` uniquely identifies the global state `s` (L1214).
- `Papers.arxiv_2204_11376.correctRepair_bisimulation`: Theorem `thm:correctRepair` — the
  orbit relation between `N'` and `M'` is a `G`-bisimulation relating every initial state of `M'`
  to an initial state of `N'` and vice versa.
- `Papers.arxiv_2204_11376.correctRepair_models`: Lemma `lem:correctRepair` — `M' ⊨ f` for any
  `G`-invariant CTL formula `f` satisfied by `N'`.
- `Papers.arxiv_2204_11376.extractedKripke_allReachable`: Reachability of all states in `M'`
  whenever all states in `N'` are reachable.
-/

public section

namespace Papers.arxiv_2204_11376

universe u₁ u₂ u₃ u₄ u₅

/-! ### Concurrent Program Syntax and Semantics (Section 6, L1149–1160) -/

/-- A global state `s = (s₁, …, sₙ, v₁, …, vₘ)` of a concurrent program `P = P₁ ∥ … ∥ Pₙ`,
recording each process's local state `s ↾ i` and each shared variable's value `s(x)`
(Section 6, L1154–1158). -/
@[ext]
structure GlobalState (ι : Type u₁) (Loc : Type u₂) (ShVar : Type u₃) (ShVal : Type u₄) where
  /-- Local state `s ↾ i` of each process `i`. -/
  localState : ι → Loc
  /-- Value `s(x)` of each shared variable `x ∈ SH`. -/
  sharedVal : ShVar → ShVal

namespace GlobalState

variable {ι : Type u₁} {Loc : Type u₂} {LocAP : Type u₅} {ShVar : Type u₃} {ShVal : Type u₄}

/-- Global atomic-proposition labeling induced by a per-process local labeling
`locLabel : Loc → Set LocAP`: `(i, q) ∈ L(s) ↔ q ∈ locLabel (s ↾ i)` (Section 6, L1153, L1159). -/
def globalLabel (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal) :
    Set (ι × LocAP) :=
  { p | p.2 ∈ locLabel (s.localState p.1) }

@[simp] theorem mem_globalLabel_iff (locLabel : Loc → Set LocAP)
    (s : GlobalState ι Loc ShVar ShVal) (p : ι × LocAP) :
    p ∈ s.globalLabel locLabel ↔ p.2 ∈ locLabel (s.localState p.1) := by rfl

/-- Left action of process-index permutations `Equiv.Perm ι` on global states:
`(π • s) ↾ j = s ↾ (π⁻¹ j)`, leaving shared variables fixed. -/
instance instMulActionPerm :
    MulAction (Equiv.Perm ι) (GlobalState ι Loc ShVar ShVal) where
  smul π s := ⟨fun j ↦ s.localState (π⁻¹ j), s.sharedVal⟩
  one_smul s := by ext j <;> rfl
  mul_smul π₁ π₂ s := by
    ext j
    · change s.localState ((π₁ * π₂)⁻¹ j) = s.localState (π₂⁻¹ (π₁⁻¹ j))
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
    · rfl

@[simp] theorem perm_smul_localState (π : Equiv.Perm ι) (s : GlobalState ι Loc ShVar ShVal)
    (j : ι) : (π • s).localState j = s.localState (π⁻¹ j) := by rfl

@[simp] theorem perm_smul_sharedVal (π : Equiv.Perm ι) (s : GlobalState ι Loc ShVar ShVal) :
    (π • s).sharedVal = s.sharedVal := by rfl

theorem mem_globalLabel_smul_iff (locLabel : Loc → Set LocAP) (π : Equiv.Perm ι)
    (s : GlobalState ι Loc ShVar ShVal) (j : ι) (q : LocAP) :
    (π j, q) ∈ (π • s).globalLabel locLabel ↔ (j, q) ∈ s.globalLabel locLabel := by
  cases s
  simp

end GlobalState

/-- Syntactic guards `B` appearing in concurrent-program actions `B → A` (Section 6.2,
L1206–1211), built from atomic propositions `ι × LocAP`, shared-variable equalities `x = v`,
and Boolean connectives. -/
inductive Guard (ι : Type u₁) (LocAP : Type u₅) (ShVar : Type u₃) (ShVal : Type u₄) :
    Type (max u₁ u₅ u₃ u₄)
  /-- Constant true guard. -/
  | tt : Guard ι LocAP ShVar ShVal
  /-- Constant false guard. -/
  | ff : Guard ι LocAP ShVar ShVal
  /-- Atomic proposition literal `Q ∈ AP`. -/
  | prop : ι × LocAP → Guard ι LocAP ShVar ShVal
  /-- Shared variable equality test `x = v`. -/
  | eqVar : ShVar → ShVal → Guard ι LocAP ShVar ShVal
  /-- Boolean negation. -/
  | not : Guard ι LocAP ShVar ShVal → Guard ι LocAP ShVar ShVal
  /-- Boolean conjunction. -/
  | and : Guard ι LocAP ShVar ShVal → Guard ι LocAP ShVar ShVal → Guard ι LocAP ShVar ShVal
  /-- Boolean disjunction. -/
  | or : Guard ι LocAP ShVar ShVal → Guard ι LocAP ShVar ShVal → Guard ι LocAP ShVar ShVal

namespace Guard

variable {ι : Type u₁} {Loc : Type u₂} {LocAP : Type u₅} {ShVar : Type u₃} {ShVal : Type u₄}

/-- Evaluation of a syntactic guard `B` at a global state `s`. -/
def eval (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal) :
    Guard ι LocAP ShVar ShVal → Prop
  | .tt => True
  | .ff => False
  | .prop p => p ∈ s.globalLabel locLabel
  | .eqVar x v => s.sharedVal x = v
  | .not g => ¬ eval locLabel s g
  | .and g₁ g₂ => eval locLabel s g₁ ∧ eval locLabel s g₂
  | .or g₁ g₂ => eval locLabel s g₁ ∨ eval locLabel s g₂

@[simp] theorem eval_tt (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal) :
    (Guard.tt : Guard ι LocAP ShVar ShVal).eval locLabel s := by cases s; trivial
@[simp] theorem not_eval_ff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal) :
    ¬ (Guard.ff : Guard ι LocAP ShVar ShVal).eval locLabel s := by cases s; exact id
@[simp] theorem eval_prop_iff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal)
    (p : ι × LocAP) :
    (Guard.prop p : Guard ι LocAP ShVar ShVal).eval locLabel s ↔
      p ∈ s.globalLabel locLabel := by rfl
@[simp] theorem eval_eqVar_iff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal)
    (x : ShVar) (v : ShVal) :
    (Guard.eqVar x v : Guard ι LocAP ShVar ShVal).eval locLabel s ↔ s.sharedVal x = v := by rfl
@[simp] theorem eval_not_iff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal)
    (g : Guard ι LocAP ShVar ShVal) :
    (Guard.not g).eval locLabel s ↔ ¬ g.eval locLabel s := by rfl
theorem eval_and_iff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal)
    (g₁ g₂ : Guard ι LocAP ShVar ShVal) :
    (Guard.and g₁ g₂).eval locLabel s ↔ g₁.eval locLabel s ∧ g₂.eval locLabel s := by rfl
theorem eval_or_iff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal)
    (g₁ g₂ : Guard ι LocAP ShVar ShVal) :
    (Guard.or g₁ g₂).eval locLabel s ↔ g₁.eval locLabel s ∨ g₂.eval locLabel s := by rfl

/-- Finite conjunction `⋀ g ∈ gs` of a list of guards. -/
def conjList : List (Guard ι LocAP ShVar ShVal) → Guard ι LocAP ShVar ShVal
  | [] => .tt
  | g :: gs => .and g (conjList gs)

theorem eval_conjList_iff (locLabel : Loc → Set LocAP) (s : GlobalState ι Loc ShVar ShVal)
    (gs : List (Guard ι LocAP ShVar ShVal)) :
    (conjList gs).eval locLabel s ↔ ∀ g ∈ gs, g.eval locLabel s := by
  cases s
  induction gs with
  | nil => simp [conjList]
  | cons g gs ih =>
      simp only [conjList, eval_and_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Rename process indices inside a guard by a permutation `π : Equiv.Perm ι`. -/
def mapPerm (π : Equiv.Perm ι) : Guard ι LocAP ShVar ShVal → Guard ι LocAP ShVar ShVal
  | .tt => .tt
  | .ff => .ff
  | .prop p => .prop (π p.1, p.2)
  | .eqVar x v => .eqVar x v
  | .not g => .not (mapPerm π g)
  | .and g₁ g₂ => .and (mapPerm π g₁) (mapPerm π g₂)
  | .or g₁ g₂ => .or (mapPerm π g₁) (mapPerm π g₂)

/-- Equivariance of guard evaluation under process permutations. -/
theorem eval_mapPerm (locLabel : Loc → Set LocAP) (π : Equiv.Perm ι)
    (s : GlobalState ι Loc ShVar ShVal) (g : Guard ι LocAP ShVar ShVal) :
    (g.mapPerm π).eval locLabel (π • s) ↔ g.eval locLabel s := by
  induction g with
  | tt => simp [mapPerm]
  | ff => simp [mapPerm]
  | prop p =>
      rcases p with ⟨j, q⟩
      simp [mapPerm]
  | eqVar x v => simp [mapPerm]
  | not g ih => simpa [mapPerm] using not_congr ih
  | and g₁ g₂ ih₁ ih₂ =>
      simp only [mapPerm, eval_and_iff]
      exact and_congr ih₁ ih₂
  | or g₁ g₂ ih₁ ih₂ =>
      simp only [mapPerm, eval_or_iff]
      exact or_congr ih₁ ih₂

@[simp] theorem mapPerm_one (g : Guard ι LocAP ShVar ShVal) : g.mapPerm 1 = g := by
  induction g with
  | tt => rfl
  | ff => rfl
  | prop p => rfl
  | eqVar x v => rfl
  | not g ih => simp [mapPerm, ih]
  | and g₁ g₂ ih₁ ih₂ => simp [mapPerm, ih₁, ih₂]
  | or g₁ g₂ ih₁ ih₂ => simp [mapPerm, ih₁, ih₂]

end Guard

/-- A parallel assignment `A` to shared variables, mapping each modified variable `x ∈ SH` to
its new value `some v` and unmodified variables to `none` (Section 6.2, L1217–1219). -/
@[ext]
structure Assignment (ShVar : Type u₃) (ShVal : Type u₄) where
  /-- Partial update map on shared variables. -/
  update : ShVar → Option ShVal

namespace Assignment

variable {ShVar : Type u₃} {ShVal : Type u₄}

/-- Apply an assignment `A` to a shared-variable valuation. -/
def apply (A : Assignment ShVar ShVal) (vals : ShVar → ShVal) : ShVar → ShVal :=
  fun x ↦ (A.update x).getD (vals x)

/-- Empty (no-op) shared-variable assignment. -/
def id : Assignment ShVar ShVal where
  update _ := none

@[simp] theorem apply_id (vals : ShVar → ShVal) : (Assignment.id).apply vals = vals := by
  funext x
  rfl

end Assignment

/-- An `i`-action `(sᵢ, B → A, tᵢ)` of a sequential process `Pᵢ` (Section 6, L1150–1151). -/
@[ext]
structure ProcessAction (ι : Type u₁) (Loc : Type u₂) (LocAP : Type u₅)
    (ShVar : Type u₃) (ShVal : Type u₄) where
  /-- Source local state `sᵢ`. -/
  src : Loc
  /-- Enabling guard `B`. -/
  guard : Guard ι LocAP ShVar ShVal
  /-- Shared-variable assignment `A`. -/
  assign : Assignment ShVar ShVal
  /-- Target local state `tᵢ`. -/
  dst : Loc

namespace ProcessAction

variable {ι : Type u₁} {Loc : Type u₂} {LocAP : Type u₅} {ShVar : Type u₃} {ShVal : Type u₄}

/-- Action execution semantics: process `i` executing `act` moves global state `u` to `v`. -/
def Fires (locLabel : Loc → Set LocAP) [DecidableEq ι] (i : ι)
    (act : ProcessAction ι Loc LocAP ShVar ShVal)
    (u v : GlobalState ι Loc ShVar ShVal) : Prop :=
  u.localState i = act.src ∧
    act.guard.eval locLabel u ∧
    v.localState = Function.update u.localState i act.dst ∧
    v.sharedVal = act.assign.apply u.sharedVal

theorem fires_iff (locLabel : Loc → Set LocAP) [DecidableEq ι] (i : ι)
    (act : ProcessAction ι Loc LocAP ShVar ShVal) (u v : GlobalState ι Loc ShVar ShVal) :
    act.Fires locLabel i u v ↔
      u.localState i = act.src ∧
      act.guard.eval locLabel u ∧
      v.localState = Function.update u.localState i act.dst ∧
      v.sharedVal = act.assign.apply u.sharedVal := by rfl

/-- Rename process indices in an action's guard by a permutation `π : Equiv.Perm ι`. -/
def mapPerm (π : Equiv.Perm ι) (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    ProcessAction ι Loc LocAP ShVar ShVal where
  src := act.src
  guard := act.guard.mapPerm π
  assign := act.assign
  dst := act.dst

/-- Equivariance of action firing under process permutations. -/
theorem fires_mapPerm_iff (locLabel : Loc → Set LocAP) [DecidableEq ι] (π : Equiv.Perm ι)
    (i : ι) (act : ProcessAction ι Loc LocAP ShVar ShVal)
    (u v : GlobalState ι Loc ShVar ShVal) :
    (act.mapPerm π).Fires locLabel (π i) (π • u) (π • v) ↔ act.Fires locLabel i u v := by
  rw [(act.mapPerm π).fires_iff, act.fires_iff]
  simp only [mapPerm, GlobalState.perm_smul_localState,
    Guard.eval_mapPerm, GlobalState.perm_smul_sharedVal]
  have hinv : π⁻¹ (π i) = i := Equiv.symm_apply_apply π i
  rw [hinv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    funext j
    have hj := congrFun h (π j)
    simp only [GlobalState.perm_smul_localState] at hj
    have hinvj : π⁻¹ (π j) = j := Equiv.symm_apply_apply π j
    rw [hinvj] at hj
    by_cases hji : j = i
    · subst hji
      simpa using hj
    · have hne : π j ≠ π i := fun heq ↦ hji (π.injective heq)
      simpa [Function.update_of_ne hne, Function.update_of_ne hji] using hj
  · intro h
    funext k
    by_cases hki : k = π i
    · subst hki
      simp [h]
    · have hne : π.symm k ≠ i := fun heq ↦ hki (by rw [← heq]; exact (π.apply_symm_apply k).symm)
      simp [Function.update_of_ne hki, h, Function.update_of_ne hne]

@[simp] theorem mapPerm_src (π : Equiv.Perm ι) (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    (act.mapPerm π).src = act.src := by rfl

@[simp] theorem mapPerm_guard (π : Equiv.Perm ι) (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    (act.mapPerm π).guard = act.guard.mapPerm π := by rfl

@[simp] theorem mapPerm_assign (π : Equiv.Perm ι) (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    (act.mapPerm π).assign = act.assign := by rfl

@[simp] theorem mapPerm_dst (π : Equiv.Perm ι) (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    (act.mapPerm π).dst = act.dst := by rfl

@[simp] theorem mapPerm_one (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    act.mapPerm 1 = act := by
  ext
  · rfl
  · exact Guard.mapPerm_one act.guard
  · rfl
  · rfl

end ProcessAction

/-- A concurrent program `P = P₁ ∥ … ∥ Pₙ`, specifying the set of `i`-actions for each process
`i : ι` (Section 6, L1149–1151). -/
@[ext]
structure ConcurrentProgram (ι : Type u₁) (Loc : Type u₂) (LocAP : Type u₅)
    (ShVar : Type u₃) (ShVal : Type u₄) where
  /-- Set of `i`-actions belonging to process `Pᵢ`. -/
  actions : ι → Set (ProcessAction ι Loc LocAP ShVar ShVal)

namespace ConcurrentProgram

variable {ι : Type u₁} {Loc : Type u₂} {LocAP : Type u₅} {ShVar : Type u₃} {ShVal : Type u₄}

/-- Interleaving execution step `u → v` of a concurrent program `P`: some process `i` fires
one of its actions `act ∈ P.actions i`. -/
def Step (P : ConcurrentProgram ι Loc LocAP ShVar ShVal) (locLabel : Loc → Set LocAP)
    [DecidableEq ι] (u v : GlobalState ι Loc ShVar ShVal) : Prop :=
  ∃ i : ι, ∃ act ∈ P.actions i, act.Fires locLabel i u v

theorem step_iff (P : ConcurrentProgram ι Loc LocAP ShVar ShVal) (locLabel : Loc → Set LocAP)
    [DecidableEq ι] (u v : GlobalState ι Loc ShVar ShVal) :
    P.Step locLabel u v ↔ ∃ i : ι, ∃ act ∈ P.actions i, act.Fires locLabel i u v :=
  Iff.rfl

end ConcurrentProgram

/-- Predicate stating that transition `(s, t)` changes at most process `i`'s local state
(along with shared variables), as holds for any interleaving transition `s →ᵢ t`. -/
def IsSingleProcessStep {ι : Type u₁} {Loc : Type u₂} {ShVar : Type u₃} {ShVal : Type u₄}
    (i : ι) (s t : GlobalState ι Loc ShVar ShVal) : Prop :=
  ∀ j : ι, j ≠ i → t.localState j = s.localState j

theorem isSingleProcessStep_iff {ι : Type u₁} {Loc : Type u₂} {ShVar : Type u₃} {ShVal : Type u₄}
    {i : ι} {s t : GlobalState ι Loc ShVar ShVal} :
    IsSingleProcessStep i s t ↔ ∀ j : ι, j ≠ i → t.localState j = s.localState j :=
  Iff.rfl

theorem IsSingleProcessStep.mapPerm {ι : Type u₁} {Loc : Type u₂} {ShVar : Type u₃}
    {ShVal : Type u₄} {i : ι} {s t : GlobalState ι Loc ShVar ShVal}
    (h : IsSingleProcessStep i s t) (π : Equiv.Perm ι) :
    IsSingleProcessStep (π i) (π • s) (π • t) := by
  intro j hji
  have hne : π⁻¹ j ≠ i := fun heq ↦ hji (by rw [← heq]; exact (π.apply_symm_apply j).symm)
  exact h (π⁻¹ j) hne

/-! ### Process-Permutation Symmetry Groups -/

section PermSymmetry

variable {ι : Type u₁} {Loc : Type u₂} {LocAP : Type u₅} {ShVar : Type u₃} {ShVal : Type u₄}

/-- A subgroup `H ≤ Equiv.Perm ι` of process permutations acts as state-mappings on a Kripke
structure `M` over `GlobalState ι Loc ShVar ShVal`. -/
structure IsPermSymmetry
    (M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP))
    (H : Subgroup (Equiv.Perm ι)) : Prop where
  /-- Every `π ∈ H` preserves `M.states`. -/
  states_iff : ∀ π ∈ H, ∀ s, π • s ∈ M.states ↔ s ∈ M.states
  /-- Every `π ∈ H` preserves `M.init`. -/
  init_iff : ∀ π ∈ H, ∀ s, π • s ∈ M.init ↔ s ∈ M.init
  /-- Every `π ∈ H` preserves `M.rel`. -/
  rel_iff : ∀ π ∈ H, ∀ s t, M.rel (π • s) (π • t) ↔ M.rel s t

variable {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
variable {H : Subgroup (Equiv.Perm ι)}

/-- State-mapping of `M` induced by a process permutation `π ∈ H`. -/
noncomputable def permStateMapping (hH : IsPermSymmetry M H) (π : H) : StateMapping M :=
  StateMapping.ofPermStates
    { toFun := fun s ↦ ⟨π.1 • s.1, (hH.states_iff π.1 π.2 s.1).2 s.2⟩
      invFun := fun s ↦ ⟨π.1⁻¹ • s.1, (hH.states_iff π.1⁻¹ (H.inv_mem π.2) s.1).2 s.2⟩
      left_inv := fun s ↦ Subtype.ext (inv_smul_smul π.1 s.1)
      right_inv := fun s ↦ Subtype.ext (smul_inv_smul π.1 s.1) }
    (fun s ↦ hH.init_iff π.1 π.2 s.1)
    (fun s t ↦ hH.rel_iff π.1 π.2 s.1 t.1)

theorem permStateMapping_apply_of_mem (hH : IsPermSymmetry M H) (π : H)
    {s : GlobalState ι Loc ShVar ShVal} (hs : s ∈ M.states) :
    permStateMapping hH π s = π.1 • s := by
  cases hH
  exact StateMapping.ofPermStates_apply_of_mem _ _ _ hs

/-- Group homomorphism embedding `H ≤ Equiv.Perm ι` into `StateMapping M`. -/
noncomputable def permToStateMappingHom (hH : IsPermSymmetry M H) : H →* StateMapping M where
  toFun := permStateMapping hH
  map_one' := by
    apply StateMapping.ext
    apply Equiv.ext
    intro s
    by_cases hs : s ∈ M.states
    · rw [StateMapping.coe_toEquiv, StateMapping.coe_toEquiv,
        permStateMapping_apply_of_mem hH 1 hs, StateMapping.one_apply]
      exact one_smul (Equiv.Perm ι) s
    · rw [(permStateMapping hH 1).fix_outside s hs, (1 : StateMapping M).fix_outside s hs]
  map_mul' π₁ π₂ := by
    apply StateMapping.ext
    apply Equiv.ext
    intro s
    by_cases hs : s ∈ M.states
    · have hs₂ : π₂.1 • s ∈ M.states := (hH.states_iff π₂.1 π₂.2 s).2 hs
      rw [StateMapping.coe_toEquiv, StateMapping.coe_toEquiv, StateMapping.mul_apply,
        permStateMapping_apply_of_mem hH (π₁ * π₂) hs,
        permStateMapping_apply_of_mem hH π₂ hs,
        permStateMapping_apply_of_mem hH π₁ hs₂]
      exact mul_smul π₁.1 π₂.1 s
    · rw [(permStateMapping hH (π₁ * π₂)).fix_outside s hs,
        (permStateMapping hH π₁ * permStateMapping hH π₂).fix_outside s hs]

/-- The subgroup `G ≤ StateMapping M` generated by process permutations `H ≤ Equiv.Perm ι`. -/
noncomputable def permSubgroup (hH : IsPermSymmetry M H) : Subgroup (StateMapping M) where
  carrier := { g | ∃ π : H, permStateMapping hH π = g }
  one_mem' := ⟨1, (permToStateMappingHom hH).map_one⟩
  mul_mem' := by
    rintro _ _ ⟨π₁, rfl⟩ ⟨π₂, rfl⟩
    exact ⟨π₁ * π₂, (permToStateMappingHom hH).map_mul π₁ π₂⟩
  inv_mem' := by
    rintro _ ⟨π, rfl⟩
    exact ⟨π⁻¹, (permToStateMappingHom hH).map_inv π⟩

theorem mem_permSubgroup_iff (hH : IsPermSymmetry M H) (g : StateMapping M) :
    g ∈ permSubgroup hH ↔ ∃ π : H, permStateMapping hH π = g := by rfl

theorem permStateMapping_mem_permSubgroup (hH : IsPermSymmetry M H) (π : H) :
    permStateMapping hH π ∈ permSubgroup hH :=
  (mem_permSubgroup_iff hH _).2 ⟨π, rfl⟩

end PermSymmetry

/-! ### Extraction of Guards, Assignments, Actions, and Programs (Section 6.2) -/

section Extraction

variable {ι : Type u₁} {Loc : Type u₂} {LocAP : Type u₅} {ShVar : Type u₃} {ShVal : Type u₄}

/-- The guard `B` extracted from global state `s` for process `i` (Section 6.2, L1206–1211):
the conjunction of all positive/negative atomic-proposition literals over `AP \ APᵢ` matching
`L(s)` and all shared-variable equalities `x = s(x)` for `x ∈ SH`. -/
noncomputable def extractedGuard [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s : GlobalState ι Loc ShVar ShVal) :
    Guard ι LocAP ShVar ShVal := by
  classical
  let propGuards : List (Guard ι LocAP ShVar ShVal) :=
    (Finset.univ : Finset (ι × LocAP)).toList.filterMap fun p ↦
      if p.1 = i then none
      else if p.2 ∈ locLabel (s.localState p.1) then some (.prop p)
      else some (.not (.prop p))
  let varGuards : List (Guard ι LocAP ShVar ShVal) :=
    (Finset.univ : Finset ShVar).toList.map fun x ↦ .eqVar x (s.sharedVal x)
  exact Guard.conjList (propGuards ++ varGuards)

theorem extractedGuard_eval_iff [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s u : GlobalState ι Loc ShVar ShVal) :
    (extractedGuard locLabel i s).eval locLabel u ↔
      (∀ j : ι, j ≠ i → locLabel (u.localState j) = locLabel (s.localState j)) ∧
      u.sharedVal = s.sharedVal := by
  classical
  simp only [extractedGuard, Guard.eval_conjList_iff, List.mem_append, List.mem_filterMap,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j hji ↦ ?_, ?_⟩
    · ext q
      by_cases hq : q ∈ locLabel (s.localState j)
      · have hev : (Guard.prop (j, q) : Guard ι LocAP ShVar ShVal).eval locLabel u :=
          h (.prop (j, q)) (Or.inl ⟨(j, q), by simp [hji, hq]⟩)
        exact ⟨fun _ ↦ hq, fun _ ↦ hev⟩
      · have hev : (Guard.not (Guard.prop (j, q)) : Guard ι LocAP ShVar ShVal).eval locLabel u :=
          h (.not (.prop (j, q))) (Or.inl ⟨(j, q), by simp [hji, hq]⟩)
        exact ⟨fun hu ↦ False.elim (hev hu), fun hs ↦ False.elim (hq hs)⟩
    · funext x
      have hev : (Guard.eqVar x (s.sharedVal x) : Guard ι LocAP ShVar ShVal).eval locLabel u :=
        h _ (Or.inr ⟨x, rfl⟩)
      exact hev
  · rintro ⟨hloc, hsh⟩ g hg
    rcases hg with ⟨⟨j, q⟩, hg⟩ | ⟨x, rfl⟩
    · by_cases hji : j = i
      · simp [hji] at hg
      · by_cases hq : q ∈ locLabel (s.localState j)
        · simp only [hji, ↓reduceIte, hq, Option.some.injEq] at hg
          subst hg
          change q ∈ locLabel (u.localState j)
          rwa [hloc j hji]
        · simp only [hji, ↓reduceIte, hq, Option.some.injEq] at hg
          subst hg
          change q ∉ locLabel (u.localState j)
          rwa [hloc j hji]
    · exact congrFun hsh x

/-- Characterization from Section 6.2 (L1214): when local atomic-proposition labels distinguish
local states (`Function.Injective locLabel`), process `i` being in local state `s ↾ i` and the
extracted guard `B` holding at `u` holds iff `u = s`. -/
theorem extractedGuard_unique_state [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    (i : ι) (s u : GlobalState ι Loc ShVar ShVal) :
    u.localState i = s.localState i ∧ (extractedGuard locLabel i s).eval locLabel u ↔ u = s := by
  rw [extractedGuard_eval_iff]
  constructor
  · rintro ⟨hi, hother, hsh⟩
    apply GlobalState.ext
    · funext j
      by_cases hji : j = i
      · exact hji ▸ hi
      · exact hInj (hother j hji)
    · exact hsh
  · rintro rfl
    exact ⟨rfl, fun _ _ ↦ rfl, rfl⟩

/-- The shared-variable assignment `A = ∥_{x : t(x) ≠ s(x)} x := t(x)` extracted from a
transition `(s, t)` (Section 6.2, L1217–1219). -/
noncomputable def extractedAssign (s t : GlobalState ι Loc ShVar ShVal) :
    Assignment ShVar ShVal where
  update x := by
    classical
    exact if t.sharedVal x = s.sharedVal x then none else some (t.sharedVal x)

theorem extractedAssign_apply_self (s t : GlobalState ι Loc ShVar ShVal) :
    (extractedAssign s t).apply s.sharedVal = t.sharedVal := by
  classical
  funext x
  simp only [Assignment.apply, extractedAssign]
  split_ifs with h
  · exact h.symm
  · rfl

/-- The `i`-action `action(s →ᵢ t) = (s ↾ i, B → A, t ↾ i)` extracted from a transition `s →ᵢ t`
(Section 6.2, L1200–1201). -/
noncomputable def extractedAction [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s t : GlobalState ι Loc ShVar ShVal) :
    ProcessAction ι Loc LocAP ShVar ShVal where
  src := s.localState i
  guard := extractedGuard locLabel i s
  assign := extractedAssign s t
  dst := t.localState i

@[simp] theorem extractedAction_src [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s t : GlobalState ι Loc ShVar ShVal) :
    (extractedAction locLabel i s t).src = s.localState i := by rfl

@[simp] theorem extractedAction_guard [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s t : GlobalState ι Loc ShVar ShVal) :
    (extractedAction locLabel i s t).guard = extractedGuard locLabel i s := by rfl

@[simp] theorem extractedAction_assign [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s t : GlobalState ι Loc ShVar ShVal) :
    (extractedAction locLabel i s t).assign = extractedAssign s t := by rfl

@[simp] theorem extractedAction_dst [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (i : ι) (s t : GlobalState ι Loc ShVar ShVal) :
    (extractedAction locLabel i s t).dst = t.localState i := by rfl

/-- Under injective local labeling, `action(s →ᵢ t)` fires on `(u, v)` iff `u = s` and `v = t`,
for any single-process transition `IsSingleProcessStep i s t`. -/
theorem extractedAction_fires_iff [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {i : ι} {s t : GlobalState ι Loc ShVar ShVal} (hstep : IsSingleProcessStep i s t)
    (u v : GlobalState ι Loc ShVar ShVal) :
    (extractedAction locLabel i s t).Fires locLabel i u v ↔ u = s ∧ v = t := by
  rw [ProcessAction.fires_iff]
  constructor
  · rintro ⟨hsrc, hguard, hloc, hsh⟩
    have hu : u = s := (extractedGuard_unique_state hInj i s u).1 ⟨hsrc, hguard⟩
    subst hu
    refine ⟨rfl, ?_⟩
    apply GlobalState.ext
    · rw [hloc]
      funext j
      by_cases hji : j = i
      · subst hji; simp [extractedAction]
      · simp [Function.update_of_ne hji, hstep j hji]
    · rw [hsh]
      exact extractedAssign_apply_self u t
  · rintro ⟨rfl, rfl⟩
    have huniq := (extractedGuard_unique_state hInj i u u).2 rfl
    refine ⟨rfl, huniq.2, ?_, ?_⟩
    · funext j
      by_cases hji : j = i
      · subst hji; simp [extractedAction]
      · simp [Function.update_of_ne hji, hstep j hji]
    · exact (extractedAssign_apply_self u v).symm

/-- A valid set of single-process lifted transitions `L` realizing a repaired quotient
substructure `N' ≤ M / (G, ϑ_G)`: every `(s, i, t) ∈ L` is a single-process transition of `M`
projecting into `N'.rel`, and every transition of `N'` has at least one lift in `L`. -/
structure ValidLiftSelection
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    (L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)) : Prop where
  /-- Every chosen transition belongs to `M.rel`. -/
  mem_rel : ∀ ⦃s i t⦄, (s, i, t) ∈ L → M.rel s t
  /-- Every chosen transition is executed by a single process `i`. -/
  single_step : ∀ ⦃s i t⦄, (s, i, t) ∈ L → IsSingleProcessStep i s t
  /-- Every chosen transition projects into `N'.rel`. -/
  proj_mem : ∀ ⦃s i t⦄, (s, i, t) ∈ L → N'.rel (ϑ s) (ϑ t)
  /-- Every transition of `N'` admits at least one lift in `L`. -/
  surj : ∀ ⦃q₁ q₂⦄, N'.rel q₁ q₂ →
    ∃ s i t, (s, i, t) ∈ L ∧ ϑ s = q₁ ∧ ϑ t = q₂

/-- The canonical all-lifts selection `allLifts` collecting every single-process transition of
`M` projecting into `N'.rel` (producing the largest `G`-closed extracted program, L1231). -/
def allLifts
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) :
    Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal) :=
  { e | M.rel e.1 e.2.2 ∧ IsSingleProcessStep e.2.1 e.1 e.2.2 ∧ N'.rel (ϑ e.1) (ϑ e.2.2) }

theorem mem_allLifts_iff
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    (e : GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal) :
    e ∈ allLifts hH ϑ N' ↔
      M.rel e.1 e.2.2 ∧ IsSingleProcessStep e.2.1 e.1 e.2.2 ∧ N'.rel (ϑ e.1) (ϑ e.2.2) := by rfl

theorem allLifts_valid
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    (hSingle : ∀ ⦃s t⦄, M.rel s t → ∃ i : ι, IsSingleProcessStep i s t) :
    ValidLiftSelection hH ϑ N' (allLifts hH ϑ N') where
  mem_rel _ _ _ h := h.1
  single_step _ _ _ h := h.2.1
  proj_mem _ _ _ h := h.2.2
  surj q₁ q₂ hq := by
    have hM := N'.rel_subset hq
    rw [KripkeStructure.quotient_rel_iff] at hM
    rcases hM with ⟨s, t, hrel, hs, ht⟩
    obtain ⟨i, hi⟩ := hSingle hrel
    exact ⟨s, i, t, ⟨hrel, hi, hs.symm ▸ ht.symm ▸ hq⟩, hs, ht⟩

/-- The `G`-closed concurrent program `P'` extracted from a lift selection `L` of a repaired
quotient structure `N'` by taking the `H`-closure of the extracted actions
`action(s →ᵢ t)` (Section 6.2, L1221–1231). -/
noncomputable def extractProgram [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    (locLabel : Loc → Set LocAP) (H : Subgroup (Equiv.Perm ι))
    (L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)) :
    ConcurrentProgram ι Loc LocAP ShVar ShVal where
  actions j :=
    { act | ∃ π ∈ H, ∃ s i t, (s, i, t) ∈ L ∧ π i = j ∧
      act = (extractedAction locLabel i s t).mapPerm π }

theorem mem_extractProgram_actions_iff [Fintype ι] [DecidableEq ι] [Fintype LocAP]
    [Fintype ShVar] (locLabel : Loc → Set LocAP) (H : Subgroup (Equiv.Perm ι))
    (L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal))
    (j : ι) (act : ProcessAction ι Loc LocAP ShVar ShVal) :
    act ∈ (extractProgram locLabel H L).actions j ↔
      ∃ π ∈ H, ∃ s i t, (s, i, t) ∈ L ∧ π i = j ∧
        act = (extractedAction locLabel i s t).mapPerm π := by rfl

/-- Exact characterization of transitions generated by `extractProgram locLabel H L`. -/
theorem extractProgram_step_iff [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    {ϑ : RepMap M (permSubgroup hH)}
    {N' : Substructure (M.quotient (permSubgroup hH) ϑ)}
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) (u v : GlobalState ι Loc ShVar ShVal) :
    (extractProgram locLabel H L).Step locLabel u v ↔
      ∃ π ∈ H, ∃ s i t, (s, i, t) ∈ L ∧ u = π • s ∧ v = π • t := by
  rw [ConcurrentProgram.step_iff]
  constructor
  · rintro ⟨j, act, ⟨π, hπ, s, i, t, hmem, rfl, rfl⟩, hfire⟩
    have hfire' : (extractedAction locLabel i s t).Fires locLabel i (π⁻¹ • u) (π⁻¹ • v) := by
      have h1 := (ProcessAction.fires_mapPerm_iff locLabel π i
        (extractedAction locLabel i s t) (π⁻¹ • u) (π⁻¹ • v)).1
      simpa [smul_inv_smul] using h1 (by simpa [smul_inv_smul] using hfire)
    obtain ⟨hu, hv⟩ := (extractedAction_fires_iff hInj (hL.single_step hmem) _ _).1 hfire'
    refine ⟨π, hπ, s, i, t, hmem, ?_, ?_⟩
    · rw [← hu, smul_inv_smul]
    · rw [← hv, smul_inv_smul]
  · rintro ⟨π, hπ, s, i, t, hmem, rfl, rfl⟩
    refine ⟨π i, (extractedAction locLabel i s t).mapPerm π,
      ⟨π, hπ, s, i, t, hmem, rfl, rfl⟩, ?_⟩
    rw [ProcessAction.fires_mapPerm_iff]
    exact (extractedAction_fires_iff hInj (hL.single_step hmem) s t).2 ⟨rfl, rfl⟩

/-- The `G`-closed substructure of `M` whose transitions are precisely the execution steps of
the extracted concurrent program `extractProgram locLabel H L`. -/
noncomputable def extractedSubstructure [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) :
    GClosedSubstructure M (permSubgroup hH) :=
  GClosedSubstructure.mkOfIsGClosed
    { states := { s | s ∈ M.states ∧ ϑ s ∈ N'.states }
      states_subset := fun _ hs ↦ hs.1
      edges := { p | (extractProgram locLabel H L).Step locLabel p.1 p.2 }
      rel_subset := fun u v hstep ↦ by
        rw [Set.mem_ofPred_eq, extractProgram_step_iff hInj hH hL] at hstep
        rcases hstep with ⟨π, hπ, s, _, t, hmem, rfl, rfl⟩
        exact (hH.rel_iff π hπ s t).2 (hL.mem_rel hmem)
      rel_left := fun u v hstep ↦ by
        rw [Set.mem_ofPred_eq, extractProgram_step_iff hInj hH hL] at hstep
        rcases hstep with ⟨π, hπ, s, _, t, hmem, rfl, rfl⟩
        have hsM : s ∈ M.states := M.rel_left (hL.mem_rel hmem)
        have hgs : permStateMapping hH ⟨π, hπ⟩ s = π • s :=
          permStateMapping_apply_of_mem hH ⟨π, hπ⟩ hsM
        refine ⟨(hH.states_iff π hπ s).2 hsM, ?_⟩
        rw [← hgs, ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) hsM]
        exact N'.rel_left (hL.proj_mem hmem)
      rel_right := fun u v hstep ↦ by
        rw [Set.mem_ofPred_eq, extractProgram_step_iff hInj hH hL] at hstep
        rcases hstep with ⟨π, hπ, s, _, t, hmem, rfl, rfl⟩
        have htM : t ∈ M.states := M.rel_right (hL.mem_rel hmem)
        have hgt : permStateMapping hH ⟨π, hπ⟩ t = π • t :=
          permStateMapping_apply_of_mem hH ⟨π, hπ⟩ htM
        refine ⟨(hH.states_iff π hπ t).2 htM, ?_⟩
        rw [← hgt, ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) htM]
        exact N'.rel_right (hL.proj_mem hmem)
      total := fun u ⟨huM, huN'⟩ ↦ by
        obtain ⟨q', hq'N', hrelN'⟩ := N'.total huN'
        obtain ⟨s, i, t, hmem, hs_eq, ht_eq⟩ := hL.surj hrelN'
        have hsM : s ∈ M.states := M.rel_left (hL.mem_rel hmem)
        have htM : t ∈ M.states := M.rel_right (hL.mem_rel hmem)
        obtain ⟨g, hg, hgs⟩ := (ϑ.eq_iff_same_orbit hsM huM).1 hs_eq
        rcases (mem_permSubgroup_iff hH g).1 hg with ⟨⟨π, hπ⟩, rfl⟩
        have hπs : π • s = u := by
          rw [← permStateMapping_apply_of_mem hH ⟨π, hπ⟩ hsM]
          exact hgs
        have hπtM : π • t ∈ M.states := (hH.states_iff π hπ t).2 htM
        have hϑπt : ϑ (π • t) = q' := by
          rw [← permStateMapping_apply_of_mem hH ⟨π, hπ⟩ htM,
            ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) htM, ht_eq]
        refine ⟨π • t, ⟨hπtM, hϑπt.symm ▸ hq'N'⟩, ?_⟩
        rw [Set.mem_ofPred_eq, extractProgram_step_iff hInj hH hL]
        exact ⟨π, hπ, s, i, t, hmem, hπs.symm, rfl⟩
      nonempty_init := fun ⟨s, _, hsN'⟩ ↦ by
        obtain ⟨q₀, hq₀init, hq₀N'⟩ := N'.nonempty_init ⟨ϑ s, hsN'⟩
        rw [KripkeStructure.quotient_init] at hq₀init
        rcases hq₀init with ⟨s₀, hs₀M, rfl⟩
        exact ⟨s₀, hs₀M, M.init_subset hs₀M, hq₀N'⟩ }
    { states_closed := fun g hg s ⟨hsM, hsN'⟩ ↦
        ⟨(g.mem_states_iff s).2 hsM, by rwa [ϑ.map_smul hg hsM]⟩
      rel_closed := fun g hg u v hstep ↦ by
        rcases (mem_permSubgroup_iff hH g).1 hg with ⟨⟨π₁, hπ₁⟩, rfl⟩
        change (extractProgram locLabel H L).Step locLabel u v at hstep
        change (extractProgram locLabel H L).Step locLabel _ _
        rw [extractProgram_step_iff hInj hH hL] at hstep ⊢
        rcases hstep with ⟨π₂, hπ₂, s, i, t, hmem, rfl, rfl⟩
        have hsM : π₂ • s ∈ M.states := (hH.states_iff π₂ hπ₂ s).2 (M.rel_left (hL.mem_rel hmem))
        have htM : π₂ • t ∈ M.states := (hH.states_iff π₂ hπ₂ t).2 (M.rel_right (hL.mem_rel hmem))
        rw [permStateMapping_apply_of_mem hH ⟨π₁, hπ₁⟩ hsM,
          permStateMapping_apply_of_mem hH ⟨π₁, hπ₁⟩ htM, ← mul_smul, ← mul_smul]
        exact ⟨π₁ * π₂, H.mul_mem hπ₁ hπ₂, s, i, t, hmem, rfl, rfl⟩ }

@[simp] theorem extractedSubstructure_states [Fintype ι] [DecidableEq ι] [Fintype LocAP]
    [Fintype ShVar] {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) :
    (extractedSubstructure hInj hH ϑ N' hL).1.states =
      { s | s ∈ M.states ∧ ϑ s ∈ N'.states } := by
  have _ := N'.states
  have _ := hH.states_iff
  have _ := hL.mem_rel
  rw [extractedSubstructure, GClosedSubstructure.mkOfIsGClosed_val]

@[simp] theorem extractedSubstructure_rel [Fintype ι] [DecidableEq ι] [Fintype LocAP]
    [Fintype ShVar] {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) :
    (extractedSubstructure hInj hH ϑ N' hL).1.rel =
      (extractProgram locLabel H L).Step locLabel := by
  have _ := N'.states
  have _ := hH.states_iff
  have _ := hL.mem_rel
  rw [extractedSubstructure, GClosedSubstructure.mkOfIsGClosed_val]
  rfl

/-- The quotient of the extracted program's substructure is identically `N'`. -/
theorem extractedSubstructure_quotient_eq [Fintype ι] [DecidableEq ι] [Fintype LocAP]
    [Fintype ShVar] {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) :
    quotientMap (permSubgroup hH) ϑ (extractedSubstructure hInj hH ϑ N' hL) = N' := by
  apply Substructure.ext
  · ext q
    rw [quotientMap_states, extractedSubstructure_states]
    constructor
    · rintro ⟨s, ⟨_, hsN'⟩, rfl⟩
      exact hsN'
    · intro hqN'
      have ⟨hqM, hqfix⟩ :=
        (M.mem_quotient_states_iff (permSubgroup hH) ϑ q).1 (N'.states_subset hqN')
      exact ⟨q, ⟨hqM, hqfix.symm ▸ hqN'⟩, hqfix⟩
  · ext ⟨q₁, q₂⟩
    simp only [Substructure.mem_edges_iff, quotientMap_rel_iff, extractedSubstructure_rel]
    constructor
    · rintro ⟨u, v, hstep, rfl, rfl⟩
      rw [extractProgram_step_iff hInj hH hL] at hstep
      rcases hstep with ⟨π, hπ, s, _, t, hmem, rfl, rfl⟩
      have hsM : s ∈ M.states := M.rel_left (hL.mem_rel hmem)
      have htM : t ∈ M.states := M.rel_right (hL.mem_rel hmem)
      rw [← permStateMapping_apply_of_mem hH ⟨π, hπ⟩ hsM,
        ← permStateMapping_apply_of_mem hH ⟨π, hπ⟩ htM,
        ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) hsM,
        ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) htM]
      exact hL.proj_mem hmem
    · intro hrelN'
      obtain ⟨s, i, t, hmem, hs_eq, ht_eq⟩ := hL.surj hrelN'
      refine ⟨s, t, ?_, hs_eq, ht_eq⟩
      rw [extractProgram_step_iff hInj hH hL]
      exact ⟨1, H.one_mem, s, i, t, hmem, (one_smul _ s).symm, (one_smul _ t).symm⟩

/-- Using all single-process lifts yields the `G`-maximal lift `liftSubstructure G ϑ N'`
(the largest correct repaired program of Section 6.2, L1231). -/
theorem extractedSubstructure_allLifts_eq_lift [Fintype ι] [DecidableEq ι] [Fintype LocAP]
    [Fintype ShVar] {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ))
    (hSingle : ∀ ⦃s t⦄, M.rel s t → ∃ i : ι, IsSingleProcessStep i s t) :
    extractedSubstructure hInj hH ϑ N' (allLifts_valid hH ϑ N' hSingle) =
      liftSubstructure (permSubgroup hH) ϑ N' := by
  apply Subtype.ext
  apply Substructure.ext
  · rw [extractedSubstructure_states, liftSubstructure_states]
  · ext ⟨u, v⟩
    simp only [Substructure.mem_edges_iff]
    rw [extractedSubstructure_rel, liftSubstructure_rel_iff,
      extractProgram_step_iff hInj hH (allLifts_valid hH ϑ N' hSingle)]
    constructor
    · rintro ⟨π, hπ, s, _, t, ⟨hrel, _, hproj⟩, rfl, rfl⟩
      have hsM : s ∈ M.states := M.rel_left hrel
      have htM : t ∈ M.states := M.rel_right hrel
      refine ⟨(hH.rel_iff π hπ s t).2 hrel, ?_⟩
      rw [← permStateMapping_apply_of_mem hH ⟨π, hπ⟩ hsM,
        ← permStateMapping_apply_of_mem hH ⟨π, hπ⟩ htM,
        ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) hsM,
        ϑ.map_smul (permStateMapping_mem_permSubgroup hH ⟨π, hπ⟩) htM]
      exact hproj
    · rintro ⟨hrel, hproj⟩
      obtain ⟨i, hi⟩ := hSingle hrel
      exact ⟨1, H.one_mem, u, i, v, ⟨hrel, hi, hproj⟩, (one_smul _ u).symm, (one_smul _ v).symm⟩

/-- The global state transition diagram `M'` of the extracted concurrent program `P'`
from a nonempty repaired quotient structure `N'`. -/
noncomputable def extractedKripke [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) (hN' : N'.states.Nonempty)
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) :
    KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP) :=
  (extractedSubstructure hInj hH ϑ N' hL).1.toKripkeStructure
    ((quotientMap_states_nonempty_iff (permSubgroup hH) ϑ _).1
      (by rwa [extractedSubstructure_quotient_eq hInj hH ϑ N' hL]))

/-! ### Theorem `thm:correctRepair` and Lemma `lem:correctRepair` (Section 6.2) -/

/-- **Theorem `thm:correctRepair`** (Section 6.2, L1243–1261): let `N'` be a nonempty repaired
quotient Kripke structure, `P'` the `G`-closed concurrent program extracted from `N'`, and `M'`
its global state transition diagram (`extractedKripke`). Then the orbit relation
`R s t := s ∈ N'_S ∧ t ∈ M'_S ∧ ∃ g ∈ G, t = g s` is a `G`-bisimulation between `N'` and `M'`
that relates every initial state of `M'` to some initial state of `N'` and vice versa. -/
theorem correctRepair_bisimulation [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) (hN' : N'.states.Nonempty)
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L) :
    let M' := extractedKripke hInj hH ϑ N' hN' hL
    let R : GlobalState ι Loc ShVar ShVal → GlobalState ι Loc ShVar ShVal → Prop :=
      fun s t ↦ s ∈ (N'.toKripkeStructure hN').states ∧ t ∈ M'.states ∧
        ∃ g ∈ permSubgroup hH, t = g s
    IsGBisimulationBetween M (N'.toKripkeStructure hN') M' (permSubgroup hH) R ∧
      (∀ t₀ ∈ M'.init, ∃ s₀ ∈ (N'.toKripkeStructure hN').init, R s₀ t₀) ∧
      (∀ s₀ ∈ (N'.toKripkeStructure hN').init, ∃ t₀ ∈ M'.init, R s₀ t₀) := by
  intro M' R
  let Nsub := extractedSubstructure hInj hH ϑ N' hL
  have hQ : quotientMap (permSubgroup hH) ϑ Nsub = N' :=
    extractedSubstructure_quotient_eq hInj hH ϑ N' hL
  have hNsub_ne : Nsub.1.states.Nonempty :=
    (quotientMap_states_nonempty_iff (permSubgroup hH) ϑ Nsub).1 (hQ.symm ▸ hN')
  have hR_iff : ∀ s t, R s t ↔ t ∈ Nsub.1.states ∧ s = ϑ t := by
    intro s t
    change (s ∈ (N'.toKripkeStructure hN').states ∧ t ∈ M'.states ∧
      ∃ g ∈ permSubgroup hH, t = g s) ↔ t ∈ Nsub.1.states ∧ s = ϑ t
    rw [Substructure.toKripkeStructure_states]
    have hM'states : M'.states = Nsub.1.states :=
      Substructure.toKripkeStructure_states Nsub.1 _
    rw [hM'states]
    constructor
    · rintro ⟨hsN', htNsub, g, hg, rfl⟩
      refine ⟨htNsub, ?_⟩
      have hsQ := (M.mem_quotient_states_iff (permSubgroup hH) ϑ s).1 (N'.states_subset hsN')
      rw [ϑ.map_smul hg hsQ.1, hsQ.2]
    · rintro ⟨htNsub, rfl⟩
      have htM : t ∈ M.states := Nsub.1.states_subset htNsub
      have htN' : ϑ t ∈ N'.states := by
        rw [← hQ, quotientMap_states]
        exact ⟨t, htNsub, rfl⟩
      obtain ⟨g, hg, hgt⟩ := ϑ.exists_smul_eq htM
      refine ⟨htN', htNsub, g⁻¹, (permSubgroup hH).inv_mem hg, ?_⟩
      rw [← hgt, StateMapping.inv_apply_apply]
  have hbisim_fwd := quotient_substructure_isGBisimulation (permSubgroup hH) ϑ Nsub hNsub_ne
  have hbisim : IsGBisimulationBetween M (N'.toKripkeStructure hN') M' (permSubgroup hH) R := by
    refine
      { dom := fun s t hst ↦ ⟨hst.1, hst.2.1⟩
        state_orbit := fun s t hst ↦ hst.2.2
        transfer_left := fun s t s' hst hrel ↦ ?_
        transfer_right := fun s t t' hst hrel ↦ ?_ }
    · obtain ⟨ht, hs_eq⟩ := (hR_iff s t).1 hst
      have hrel' : ((quotientMap (permSubgroup hH) ϑ Nsub).toKripkeStructure
          ((quotientMap_states_nonempty_iff (permSubgroup hH) ϑ Nsub).2 hNsub_ne)).rel s s' := by
        rw [Substructure.toKripkeStructure_rel, hQ]
        simpa [Substructure.toKripkeStructure_rel] using hrel
      obtain ⟨t', ht'rel, ht'mem, hs'eq⟩ := hbisim_fwd.transfer_right ⟨ht, hs_eq⟩ hrel'
      exact ⟨t', ht'rel, (hR_iff s' t').2 ⟨ht'mem, hs'eq⟩⟩
    · obtain ⟨ht, hs_eq⟩ := (hR_iff s t).1 hst
      obtain ⟨s', hs'rel, ht'mem, hs'eq⟩ := hbisim_fwd.transfer_left ⟨ht, hs_eq⟩ hrel
      refine ⟨s', ?_, (hR_iff s' t').2 ⟨ht'mem, hs'eq⟩⟩
      rw [Substructure.toKripkeStructure_rel] at hs'rel ⊢
      rwa [hQ] at hs'rel
  refine ⟨hbisim, ?_, ?_⟩
  · intro t₀ ht₀
    have ht₀' : t₀ ∈ Nsub.1.init := by
      simpa [M', extractedKripke, Substructure.toKripkeStructure_init] using ht₀
    have hq₀ : ϑ t₀ ∈ (N'.toKripkeStructure hN').init := by
      rw [Substructure.toKripkeStructure_init, ← hQ, quotientMap_init]
      exact ⟨t₀, ht₀', rfl⟩
    exact ⟨ϑ t₀, hq₀, (hR_iff (ϑ t₀) t₀).2 ⟨((Substructure.mem_init_iff Nsub.1 t₀).1 ht₀').2, rfl⟩⟩
  · intro s₀ hs₀
    have hs₀' : s₀ ∈ ϑ '' Nsub.1.init := by
      rw [← quotientMap_init (permSubgroup hH) ϑ Nsub, hQ]
      simpa [Substructure.toKripkeStructure_init] using hs₀
    rcases hs₀' with ⟨t₀, ht₀, rfl⟩
    refine ⟨t₀, ?_, (hR_iff (ϑ t₀) t₀).2 ⟨((Substructure.mem_init_iff Nsub.1 t₀).1 ht₀).2, rfl⟩⟩
    simpa [M', extractedKripke, Substructure.toKripkeStructure_init] using ht₀

/-- **Lemma `lem:correctRepair`** (Section 6.2, L1264–1280): if `N'` is repaired with respect
to a `G`-invariant CTL formula `f` (`N' ⊨ f`), then the global state transition diagram `M'` of
the extracted concurrent program `P'` satisfies `M' ⊨ f`. -/
theorem correctRepair_models [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) (hN' : N'.states.Nonempty)
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L)
    {f : CTLFormula (ι × LocAP)} (hf : IsGInvariant M (permSubgroup hH) f)
    (hRep : (N'.toKripkeStructure hN').Models f) :
    (extractedKripke hInj hH ϑ N' hN' hL).Models f := by
  have hMain := correctRepair_bisimulation hInj hH ϑ N' hN' hL
  rcases hMain with ⟨hbisim, hinit_M', _⟩
  rw [KripkeStructure.models_iff] at hRep ⊢
  intro t₀ ht₀
  obtain ⟨s₀, hs₀, hRst⟩ := hinit_M' t₀ ht₀
  have hsat := hbisim.satisfies_iff
    (by
      rw [Substructure.toKripkeStructure_states]
      exact fun q hq ↦ ((M.mem_quotient_states_iff (permSubgroup hH) ϑ q).1
        (N'.states_subset hq)).1)
    (fun q hq ↦ by
      have hq' : q ∈ N'.states := by simpa [Substructure.toKripkeStructure_states] using hq
      rw [N'.toKripkeStructure_label_of_mem hN' hq',
        M.quotient_label_of_mem (permSubgroup hH) ϑ (N'.states_subset hq')])
    (fun t ht ↦ by
      have ht' : t ∈ (extractedSubstructure hInj hH ϑ N' hL).1.states := by
        simpa [extractedKripke, Substructure.toKripkeStructure_states] using ht
      exact (extractedSubstructure hInj hH ϑ N' hL).1.toKripkeStructure_label_of_mem _ ht')
    hf hRst
  exact hsat.1 (hRep s₀ hs₀)

/-- Reachability preservation for program extraction: if every state of the repaired quotient
`N'` is reachable from `N'.init`, then every state of `extractedKripke` is reachable from its
initial states by executing actions of `P'`. -/
theorem extractedKripke_allReachable [Fintype ι] [DecidableEq ι] [Fintype LocAP] [Fintype ShVar]
    {locLabel : Loc → Set LocAP} (hInj : Function.Injective locLabel)
    {M : KripkeStructure (GlobalState ι Loc ShVar ShVal) (ι × LocAP)}
    {H : Subgroup (Equiv.Perm ι)} (hH : IsPermSymmetry M H)
    (ϑ : RepMap M (permSubgroup hH))
    (N' : Substructure (M.quotient (permSubgroup hH) ϑ)) (hN' : N'.states.Nonempty)
    {L : Set (GlobalState ι Loc ShVar ShVal × ι × GlobalState ι Loc ShVar ShVal)}
    (hL : ValidLiftSelection hH ϑ N' L)
    (hReach : (N'.toKripkeStructure hN').AllReachable) :
    (extractedKripke hInj hH ϑ N' hN' hL).AllReachable := by
  let M' := extractedKripke hInj hH ϑ N' hN' hL
  let Nsub := extractedSubstructure hInj hH ϑ N' hL
  have hQ : quotientMap (permSubgroup hH) ϑ Nsub = N' :=
    extractedSubstructure_quotient_eq hInj hH ϑ N' hL
  rw [KripkeStructure.allReachable_iff] at hReach ⊢
  intro x hx
  have hxNsub : x ∈ Nsub.1.states := by
    change x ∈ (Nsub.1.toKripkeStructure _).states at hx
    rwa [Substructure.toKripkeStructure_states] at hx
  have hϑxN' : ϑ x ∈ (N'.toKripkeStructure hN').states := by
    rw [Substructure.toKripkeStructure_states, ← hQ, quotientMap_states]
    exact ⟨x, hxNsub, rfl⟩
  have hreach := hReach (ϑ x) hϑxN'
  rw [KripkeStructure.reachable_iff] at hreach
  rcases hreach with ⟨q₀, hq₀, hrf⟩
  rw [KripkeStructure.reachableFrom_iff] at hrf
  rcases hrf with ⟨_, hrt⟩
  suffices h : ∀ {a b : GlobalState ι Loc ShVar ShVal},
      Relation.ReflTransGen (N'.toKripkeStructure hN').rel a b →
      a ∈ (N'.toKripkeStructure hN').init →
      ∀ y ∈ M'.states, ϑ y = b → M'.Reachable y by
    exact h hrt hq₀ x hx rfl
  intro a b hrt'
  induction hrt' with
  | refl =>
      intro ha y hy hϑy
      have ha' : a ∈ ϑ '' Nsub.1.init := by
        rw [← quotientMap_init (permSubgroup hH) ϑ Nsub, hQ]
        simpa [Substructure.toKripkeStructure_init] using ha
      rcases ha' with ⟨s₀, hs₀, rfl⟩
      have hs₀_init : s₀ ∈ M.init := ((Substructure.mem_init_iff Nsub.1 s₀).1 hs₀).1
      have hyNsub : y ∈ Nsub.1.states := by
        change y ∈ (Nsub.1.toKripkeStructure _).states at hy
        rwa [Substructure.toKripkeStructure_states] at hy
      obtain ⟨g, hg, hgs⟩ := (ϑ.eq_iff_same_orbit (M.init_subset hs₀_init)
        (Nsub.1.states_subset hyNsub)).1 hϑy.symm
      have hyInit : y ∈ M'.init := by
        change y ∈ (Nsub.1.toKripkeStructure _).init
        rw [Substructure.toKripkeStructure_init, Substructure.mem_init_iff]
        refine ⟨?_, hyNsub⟩
        rw [← hgs]
        exact (g.mem_init_iff s₀).2 hs₀_init
      rw [KripkeStructure.reachable_iff]
      exact ⟨y, hyInit, (KripkeStructure.reachableFrom_iff _).2 ⟨hy, Relation.ReflTransGen.refl⟩⟩
  | @tail b c _ hbc ih =>
      intro ha y hy hϑy
      have hyNsub : y ∈ Nsub.1.states := by
        change y ∈ (Nsub.1.toKripkeStructure _).states at hy
        rwa [Substructure.toKripkeStructure_states] at hy
      have hbc' : (quotientMap (permSubgroup hH) ϑ Nsub).rel b c := by
        rw [hQ]
        simpa [Substructure.toKripkeStructure_rel] using hbc
      rw [quotientMap_rel_iff] at hbc'
      rcases hbc' with ⟨u, v, huv, rfl, hvc⟩
      obtain ⟨g, hg, hgv⟩ := (ϑ.eq_iff_same_orbit (Nsub.1.states_subset (Nsub.1.rel_right huv))
        (Nsub.1.states_subset hyNsub)).1 (hvc.trans hϑy.symm)
      have hgu_mem : g u ∈ M'.states := by
        change g u ∈ (Nsub.1.toKripkeStructure _).states
        rw [Substructure.toKripkeStructure_states]
        exact Nsub.isGClosed.states_closed g hg (Nsub.1.rel_left huv)
      have hgu_ϑ : ϑ (g u) = ϑ u := ϑ.map_smul hg (Nsub.1.states_subset (Nsub.1.rel_left huv))
      have hprev := ih ha (g u) hgu_mem hgu_ϑ
      rw [KripkeStructure.reachable_iff] at hprev ⊢
      rcases hprev with ⟨s₀, hs₀, hrf⟩
      rw [KripkeStructure.reachableFrom_iff] at hrf
      rcases hrf with ⟨hs₀M', hpath⟩
      have hstep : M'.rel (g u) y := by
        change (Nsub.1.toKripkeStructure _).rel (g u) y
        rw [Substructure.toKripkeStructure_rel, ← hgv]
        exact Nsub.isGClosed.rel_closed g hg huv
      exact ⟨s₀, hs₀, (KripkeStructure.reachableFrom_iff _).2 ⟨hs₀M', hpath.tail hstep⟩⟩

end Extraction

end Papers.arxiv_2204_11376
