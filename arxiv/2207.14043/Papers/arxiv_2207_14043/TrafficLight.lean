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

public import Papers.arxiv_2207_14043.BertB
public import Papers.arxiv_2207_14043.BertEventBAnalysis

import Mathlib.Data.Fintype.EquivFin

/-!
# Traffic Light Case Study and Joint Non-Vacuity Witnesses

This module formalizes the running Traffic Light refinement example from Section 2.1
(`subsec:refinement`, `main.tex:114–120`) and Section 3.2 (`sec:descriptionEventB`,
`main.tex:172`) of *Trace Refinement in B and Event-B* (`arXiv:2207.14043`), together with a
concrete 1:1 classical B interleaved-machine witness. Together they provide unconditional
non-degenerate intended-domain witnesses for the paper's definitions, Algorithm 1 (`bertB`),
Algorithm 2 (`bertEBFinite`), and the literal `t ∩ entry(2)` counterexample (`main.tex:280`).

## Main definitions

- `Papers.arxiv_2207_14043.CarColor`, `Papers.arxiv_2207_14043.PedColor`: concrete traffic
  light color phases (`green → yellow → red → red,yellow → green` for cars; `red`/`green` for
  pedestrians, `main.tex:117`).
- `Papers.arxiv_2207_14043.TrafficAbsState`, `Papers.arxiv_2207_14043.TrafficAbsOp`,
  `Papers.arxiv_2207_14043.trafficAbstractLTS`: abstract traffic light machine with safety
  invariant `@inv3` (`¬(carsGo ∧ pedsGo)`, `main.tex:114`).
- `Papers.arxiv_2207_14043.TrafficConcState`, `Papers.arxiv_2207_14043.TrafficConcOp`,
  `Papers.arxiv_2207_14043.trafficConcreteLTS`: refined Event-B machine with `activateSystem`
  refining `skip`, `setCarsColors` stuttering through four color phases, and gluing invariants
  `@inv7` / `@inv8` (`main.tex:116–120`).
- `Papers.arxiv_2207_14043.trafficAbstractTrace`: the abstract trace
  `INITIALISATION → set_cars(TRUE) → set_cars(FALSE)` (`main.tex:172`).
- `Papers.arxiv_2207_14043.bLightAbstract`, `Papers.arxiv_2207_14043.bLightConcrete`:
  concrete classical B machine pair instantiating `Machine.interleave` and `bertB`.

## Main results

- `trafficAbstract_safety_inv`, `trafficConcrete_safety_inv`: safety invariants `@inv3` and
  concrete mutual exclusion (coupled via `@inv7`/`@inv8`) hold along all reachable executions.
- `trafficAbstractTrace_valid`: `trafficAbstractTrace` is a valid trace of `trafficAbstractLTS`.
- `trafficConcrete_bertEB_minimal`: Algorithm 2 (`bertEBFinite`) halts at exact minimum length 5
  and returns the concrete trace inserting `activateSystem` (`skip`) and stuttering
  `setCarsColors` (`red → redYellow`), matching Section 3.2 (`main.tex:172`).
- `trafficConcrete_literalInter_fails`: the literal `t ∩ entry(2)` variant (`main.tex:280`)
  returns `[]` at every iteration `k` on `trafficAbstractTrace`.
- `trafficConcrete_eqStutter_fails`: under `stutter := Eq` (forced by literal same-domain
  `s' ⊑ cS` on line 20, `main.tex:279`), Algorithm 2 returns `[]` at every iteration `k`.
- `trafficExpectedConcreteTrace_to_sMTr`: hiding `activateSystem` (`skip`) and stuttering
  `setCarsColors` steps via `hideEventBLTS` yields a `Cslib.LTS.SMTr` run (`main.tex:427`).
- `bLight_interleave_bertB_witness`: unconditional non-degenerate witness for `Machine.interleave`
  and `bertB` (`mem_bertB_iff`, `bertB_interleave_projects_to_abstract`).
-/

public section

namespace Papers.arxiv_2207_14043

open Cslib

/-! ### Traffic Light Event-B Case Study (`main.tex:114–120, 172`) -/

/-- Four consecutive German car traffic light phases (`main.tex:117`):
`green → yellow → red → redYellow → green`. -/
inductive CarColor where
  | green
  | yellow
  | red
  | redYellow
deriving DecidableEq, Repr

/-- Two pedestrian traffic light colors (`main.tex:117`). -/
inductive PedColor where
  | red
  | green
deriving DecidableEq, Repr

/-- Abstract traffic light state (`main.tex:114`): initialization flag plus Boolean flags for
whether cars or pedestrians may pass. -/
@[ext]
structure TrafficAbsState where
  /-- Whether `INITIALISATION` has occurred. -/
  initialized : Bool
  /-- Abstract Boolean variable for cars (`TRUE` = cars may pass). -/
  carsGo : Bool
  /-- Abstract Boolean variable for pedestrians (`TRUE` = pedestrians may pass). -/
  pedsGo : Bool
deriving DecidableEq, Repr

/-- Abstract traffic light events (`main.tex:114, 172`). -/
inductive TrafficAbsOp where
  | initialisation
  | setCars (val : Bool)
  | setPeds (val : Bool)
deriving DecidableEq, Repr

/-- Concrete refined traffic light state (`main.tex:116–120`): initialization flag, system
activation flag (`activateSystem`), car color phase, and pedestrian color. -/
@[ext]
structure TrafficConcState where
  /-- Whether `INITIALISATION` has occurred. -/
  initialized : Bool
  /-- Whether `activateSystem` (refining `skip`) has fired. -/
  active : Bool
  /-- Current car traffic light color phase. -/
  carsColor : CarColor
  /-- Current pedestrian traffic light color. -/
  pedsColor : PedColor
deriving DecidableEq, Repr

/-- Concrete refined traffic light events (`main.tex:117, 172`). -/
inductive TrafficConcOp where
  | initialisation
  | activateSystem
  | setCarsColors
  | setPedsColors
deriving DecidableEq, Repr

/-- Finite enumeration of `CarColor`. -/
instance instFintypeCarColor : Fintype CarColor :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i ↦ match i.val with
        | 0 => .green
        | 1 => .yellow
        | 2 => .red
        | _ => .redYellow
      invFun := fun c ↦ match c with
        | .green => 0
        | .yellow => 1
        | .red => 2
        | .redYellow => 3
      left_inv := fun i ↦ by
        rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega
      right_inv := fun c ↦ by cases c <;> rfl }

/-- Finite enumeration of `PedColor`. -/
instance instFintypePedColor : Fintype PedColor :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .green else .red
      invFun := fun c ↦ match c with | .red => false | .green => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

/-- Finite enumeration of `TrafficConcOp`. -/
instance instFintypeTrafficConcOp : Fintype TrafficConcOp :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i ↦ match i.val with
        | 0 => .initialisation
        | 1 => .activateSystem
        | 2 => .setCarsColors
        | _ => .setPedsColors
      invFun := fun o ↦ match o with
        | .initialisation => 0
        | .activateSystem => 1
        | .setCarsColors => 2
        | .setPedsColors => 3
      left_inv := fun i ↦ by
        rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega
      right_inv := fun o ↦ by cases o <;> rfl }

/-- Finite enumeration of `TrafficConcState`. -/
instance instFintypeTrafficConcState : Fintype TrafficConcState :=
  Fintype.ofEquiv (Bool × Bool × CarColor × PedColor)
    { toFun := fun ⟨i, a, c, p⟩ ↦ ⟨i, a, c, p⟩
      invFun := fun s ↦ ⟨s.initialized, s.active, s.carsColor, s.pedsColor⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Next phase in the four-phase German car traffic light cycle (`main.tex:117`):
`green → yellow → red → redYellow → green`. -/
@[expose]
def nextCarColor : CarColor → CarColor
  | .green => .yellow
  | .yellow => .red
  | .red => .redYellow
  | .redYellow => .green

/-- Abstract safety invariant `@inv3` (`main.tex:114`): cars and pedestrians cannot pass at the
same time. -/
def trafficAbsInv (s : TrafficAbsState) : Prop :=
  ¬ (s.carsGo = true ∧ s.pedsGo = true)

/-- Gluing projection (`@inv7` and `@inv8`, `main.tex:116, 120`): the abstract car light is `TRUE`
iff the concrete car light is `green`, and the abstract pedestrian light is `TRUE` iff the
concrete pedestrian light is `green`. -/
@[expose]
def trafficAbsProj (c : TrafficConcState) : TrafficAbsState :=
  ⟨c.initialized, decide (c.carsColor = .green), decide (c.pedsColor = .green)⟩

/-- Concrete safety invariant induced by `@inv3`, `@inv7`, and `@inv8`. -/
def trafficConcInv (c : TrafficConcState) : Prop :=
  trafficAbsInv (trafficAbsProj c)

/-- Abstract traffic light LTS (`main.tex:114, 172`). -/
def trafficAbstractLTS : LTS TrafficAbsState TrafficAbsOp where
  Tr s op s' :=
    match op with
    | .initialisation => s.initialized = false ∧ s' = ⟨true, false, false⟩
    | .setCars b => s.initialized = true ∧ (b = true → s.pedsGo = false) ∧ s' = ⟨true, b, s.pedsGo⟩
    | .setPeds b => s.initialized = true ∧ (b = true → s.carsGo = false) ∧ s' = ⟨true, s.carsGo, b⟩

/-- Computable successor enumerator for the refined concrete traffic light machine
(`main.tex:116–120`). -/
@[expose]
def trafficConcSucc (c : TrafficConcState) (op : TrafficConcOp) : List TrafficConcState :=
  match op with
  | .initialisation =>
    if !c.initialized then [⟨true, false, .red, .red⟩] else []
  | .activateSystem =>
    if c.initialized && !c.active then [⟨true, true, c.carsColor, c.pedsColor⟩] else []
  | .setCarsColors =>
    if c.initialized && c.active then
      let nextC := nextCarColor c.carsColor
      if nextC = .green && c.pedsColor = .green then []
      else [⟨true, true, nextC, c.pedsColor⟩]
    else []
  | .setPedsColors =>
    if c.initialized && c.active then
      let nextP := match c.pedsColor with | .red => PedColor.green | .green => PedColor.red
      if nextP = .green && c.carsColor = .green then []
      else [⟨true, true, c.carsColor, nextP⟩]
    else []

/-- Concrete traffic light LTS (`main.tex:116–120`). -/
def trafficConcreteLTS : LTS TrafficConcState TrafficConcOp where
  Tr c op c' := c' ∈ trafficConcSucc c op

/-- Abstract-to-concrete event mapping `alt` for the traffic light refinement (`main.tex:117`). -/
@[expose]
def trafficAltList : TrafficAbsOp → List TrafficConcOp
  | .initialisation => [.initialisation]
  | .setCars _ => [.setCarsColors]
  | .setPeds _ => [.setPedsColors]

/-- Set view of `trafficAltList`. -/
def trafficAlt (op : TrafficAbsOp) : Set TrafficConcOp :=
  { op' | op' ∈ trafficAltList op }

/-- `skip`-refining events for the traffic light refinement (`main.tex:117`): `activateSystem`. -/
@[expose]
def trafficSkipList : List TrafficConcOp := [.activateSystem]

/-- Set view of `trafficSkipList`. -/
def trafficSkip : Set TrafficConcOp := { op' | op' ∈ trafficSkipList }

/-- State coupling `s ⊑ s'` via `@inv7` and `@inv8`: `trafficAbsProj c = a`. -/
@[expose]
def trafficSub (a : TrafficAbsState) (c : TrafficConcState) : Prop :=
  trafficAbsProj c = a

/-- Abstract-state preservation for stuttering and `skip` steps (`main.tex:119–120, 172`). -/
@[expose]
def trafficStutter (c₁ c₂ : TrafficConcState) : Prop :=
  trafficAbsProj c₁ = trafficAbsProj c₂

instance instDecidableTrafficSub (a : TrafficAbsState) (c : TrafficConcState) :
    Decidable (trafficSub a c) :=
  inferInstanceAs (Decidable (trafficAbsProj c = a))

instance instDecidableTrafficStutter (c₁ c₂ : TrafficConcState) :
    Decidable (trafficStutter c₁ c₂) :=
  inferInstanceAs (Decidable (trafficAbsProj c₁ = trafficAbsProj c₂))

/-- Pre-initialization root state of the abstract traffic light machine. -/
@[expose]
def trafficAbsRoot : TrafficAbsState := ⟨false, false, false⟩

/-- Pre-initialization root state of the concrete traffic light machine. -/
@[expose]
def trafficConcRoot : TrafficConcState := ⟨false, false, .red, .red⟩

/-- The abstract trace from Section 3.2 (`main.tex:172`):
`INITIALISATION → set_cars(TRUE) → set_cars(FALSE)`. -/
@[expose]
def trafficAbstractTrace : Trace TrafficAbsOp TrafficAbsState :=
  [⟨.initialisation, ⟨true, false, false⟩⟩,
   ⟨.setCars true, ⟨true, true, false⟩⟩,
   ⟨.setCars false, ⟨true, false, false⟩⟩]

/-- Expected refined concrete trace (`main.tex:172`), inserting `activateSystem` (`skip`) and
stuttering `setCarsColors` (`red → redYellow`) before reaching `green` (`TRUE`) and then `yellow`
(`FALSE`). -/
@[expose]
def trafficExpectedConcreteTrace : Trace TrafficConcOp TrafficConcState :=
  [⟨.initialisation, ⟨true, false, .red, .red⟩⟩,
   ⟨.activateSystem, ⟨true, true, .red, .red⟩⟩,
   ⟨.setCarsColors, ⟨true, true, .redYellow, .red⟩⟩,
   ⟨.setCarsColors, ⟨true, true, .green, .red⟩⟩,
   ⟨.setCarsColors, ⟨true, true, .yellow, .red⟩⟩]

/-- Safety invariant `@inv3` (`main.tex:114`) is preserved across all multistep executions of
`trafficAbstractLTS`. -/
theorem trafficAbstract_safety_inv : trafficAbstractLTS.MTrInv trafficAbsInv := by
  apply LTS.mtrInv_of_trInv
  intro s op s' htr hinv
  cases op with
  | initialisation =>
    rcases htr with ⟨_, rfl⟩
    simp [trafficAbsInv]
  | setCars b =>
    rcases htr with ⟨_, hguard, rfl⟩
    cases b
    · simp [trafficAbsInv]
    · simp [trafficAbsInv, hguard rfl]
  | setPeds b =>
    rcases htr with ⟨_, hguard, rfl⟩
    cases b
    · simp [trafficAbsInv]
    · simp [trafficAbsInv, hguard rfl]

/-- Concrete safety invariant (coupled via `@inv7`/`@inv8`, `main.tex:116`) is preserved across
all multistep executions of `trafficConcreteLTS`. -/
theorem trafficConcrete_safety_inv : trafficConcreteLTS.MTrInv trafficConcInv := by
  apply LTS.mtrInv_of_trInv
  intro c op c' htr hinv
  cases op with
  | initialisation =>
    simp only [trafficConcreteLTS, trafficConcSucc] at htr
    split_ifs at htr with h
    · simp only [List.mem_singleton] at htr
      subst htr
      simp [trafficConcInv, trafficAbsInv, trafficAbsProj]
    · exact absurd htr (List.not_mem_nil)
  | activateSystem =>
    simp only [trafficConcreteLTS, trafficConcSucc] at htr
    split_ifs at htr with h
    · simp only [List.mem_singleton] at htr
      subst htr
      simpa [trafficConcInv, trafficAbsInv, trafficAbsProj] using hinv
    · exact absurd htr (List.not_mem_nil)
  | setCarsColors =>
    simp only [trafficConcreteLTS, trafficConcSucc] at htr
    split_ifs at htr with h₁ h₂
    · exact absurd htr (List.not_mem_nil)
    · simp only [List.mem_singleton] at htr
      subst htr
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h₂
      simp only [trafficConcInv, trafficAbsInv, trafficAbsProj, decide_eq_true_eq]
      intro ⟨hcg, hpg⟩
      exact h₂ hcg hpg
    · exact absurd htr (List.not_mem_nil)
  | setPedsColors =>
    simp only [trafficConcreteLTS, trafficConcSucc] at htr
    split_ifs at htr with h₁ h₂
    · exact absurd htr (List.not_mem_nil)
    · simp only [List.mem_singleton] at htr
      subst htr
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h₂
      simp only [trafficConcInv, trafficAbsInv, trafficAbsProj, decide_eq_true_eq]
      intro ⟨hcg, hpg⟩
      exact h₂ hpg hcg
    · exact absurd htr (List.not_mem_nil)

/-- The abstract trace `INITIALISATION → set_cars(TRUE) → set_cars(FALSE)` (`main.tex:172`) is a
valid trace of `trafficAbstractLTS`. -/
theorem trafficAbstractTrace_valid :
    ValidTrace trafficAbstractLTS trafficAbsRoot trafficAbstractTrace := by
  refine validTrace_cons_iff.mpr ⟨⟨rfl, rfl⟩, ?_⟩
  refine validTrace_cons_iff.mpr ⟨⟨rfl, fun _ ↦ rfl, rfl⟩, ?_⟩
  refine validTrace_cons_iff.mpr ⟨⟨rfl, fun h ↦ Bool.noConfusion h, rfl⟩, ?_⟩
  exact validTrace_nil trafficAbstractLTS _

/-- The expected 5-step concrete trace is a valid Event-B trace refinement of
`trafficAbstractTrace` (`main.tex:172`). -/
theorem trafficExpectedConcreteTrace_refines :
    EventBRefinesFrom trafficConcreteLTS trafficSub trafficStutter trafficAlt trafficSkip
      trafficConcRoot trafficAbstractTrace trafficExpectedConcreteTrace := by
  refine EventBRefinesFrom.direct (by simp [trafficAlt, trafficAltList])
    (by simp [trafficConcreteLTS, trafficConcSucc, trafficConcRoot]) rfl ?_
  refine EventBRefinesFrom.hidden (Or.inl (by simp [trafficSkip, trafficSkipList]))
    (by simp [trafficConcreteLTS, trafficConcSucc]) rfl ?_
  refine EventBRefinesFrom.hidden (Or.inr (by simp [trafficAlt, trafficAltList]))
    (by simp [trafficConcreteLTS, trafficConcSucc, nextCarColor]) rfl ?_
  refine EventBRefinesFrom.direct (by simp [trafficAlt, trafficAltList])
    (by simp [trafficConcreteLTS, trafficConcSucc, nextCarColor]) rfl ?_
  refine EventBRefinesFrom.direct (by simp [trafficAlt, trafficAltList])
    (by simp [trafficConcreteLTS, trafficConcSucc, nextCarColor]) rfl ?_
  exact EventBRefinesFrom.nil _

/-- Every valid Event-B trace refinement of `trafficAbstractTrace` in `trafficConcreteLTS` has
length at least 5 (showing both `activateSystem` and stuttering `setCarsColors` are strictly
unavoidable, matching Section 3.2, `main.tex:172`). -/
theorem trafficConcrete_refinement_length_ge_five :
    ∀ T', EventBRefinesFrom trafficConcreteLTS trafficSub trafficStutter trafficAlt trafficSkip
      trafficConcRoot trafficAbstractTrace T' → 5 ≤ T'.length := by
  intro T' href
  -- Step 1: from trafficConcRoot (initialized = false), only `.initialisation` is enabled.
  cases href with
  | @direct _ s₁ _ _ op₁ _ T₁ halt₁ htr₁ _ hrest₁ =>
    have hop₁ : op₁ = .initialisation := by simpa [trafficAlt, trafficAltList] using halt₁
    subst hop₁
    have hs₁ : s₁ = ⟨true, false, .red, .red⟩ := by
      simpa [trafficConcreteLTS, trafficConcSucc, trafficConcRoot] using htr₁
    subst hs₁
    -- Step 2: at ⟨true, false, .red, .red⟩, `active = false`, so only `activateSystem` is enabled.
    cases hrest₁ with
    | @direct _ _ _ _ op₂ _ _ halt₂ htr₂ _ _ =>
      have hop₂ : op₂ = .setCarsColors := by simpa [trafficAlt, trafficAltList] using halt₂
      subst hop₂
      simp [trafficConcreteLTS, trafficConcSucc] at htr₂
    | @hidden _ s₂ _ _ op₂ _ T₂ hkind₂ htr₂ _ hrest₂ =>
      have hstep₂ : op₂ = .activateSystem ∧ s₂ = ⟨true, true, .red, .red⟩ := by
        rcases hkind₂ with hsk | hal
        · have hop₂ : op₂ = .activateSystem := by simpa [trafficSkip, trafficSkipList] using hsk
          subst hop₂
          exact ⟨rfl, by simpa [trafficConcreteLTS, trafficConcSucc] using htr₂⟩
        · have hop₂ : op₂ = .setCarsColors := by simpa [trafficAlt, trafficAltList] using hal
          subst hop₂
          simp [trafficConcreteLTS, trafficConcSucc] at htr₂
      rcases hstep₂ with ⟨rfl, rfl⟩
      -- Step 3: at ⟨true, true, .red, .red⟩, `setCarsColors` goes to `.redYellow` (not `.green`),
      -- so no direct match for `setCars true` is possible yet.
      cases hrest₂ with
      | @direct _ s₃ _ _ op₃ _ _ halt₃ htr₃ hsub₃ _ =>
        have hop₃ : op₃ = .setCarsColors := by simpa [trafficAlt, trafficAltList] using halt₃
        subst hop₃
        have hs₃ : s₃ = ⟨true, true, .redYellow, .red⟩ := by
          simpa [trafficConcreteLTS, trafficConcSucc, nextCarColor] using htr₃
        subst hs₃
        simp [trafficSub, trafficAbsProj] at hsub₃
      | @hidden _ _ _ _ _ _ T₃ _ _ _ hrest₃ =>
        have hlen := hrest₃.length_le
        simp only [List.length_cons] at hlen ⊢
        omega
  | @hidden _ s₁ _ _ op₁ _ T₁ hkind₁ htr₁ hstut _ =>
    rcases hkind₁ with hsk | hal
    · have hop₁ : op₁ = .activateSystem := by simpa [trafficSkip, trafficSkipList] using hsk
      subst hop₁
      simp [trafficConcreteLTS, trafficConcSucc, trafficConcRoot] at htr₁
    · have hop₁ : op₁ = .initialisation := by simpa [trafficAlt, trafficAltList] using hal
      subst hop₁
      have hs₁ : s₁ = ⟨true, false, .red, .red⟩ := by
        simpa [trafficConcreteLTS, trafficConcSucc, trafficConcRoot] using htr₁
      subst hs₁
      simp [trafficStutter, trafficAbsProj, trafficConcRoot] at hstut

/-- Main Traffic Light theorem (`main.tex:114–120, 172`): Algorithm 2 (`bertEBFinite`) halts at
exact minimum length 5 on `trafficConcreteLTS` and returns `trafficExpectedConcreteTrace`, which
is a minimum-length Event-B trace refinement of `trafficAbstractTrace`. -/
theorem trafficConcrete_bertEB_minimal :
    bertEBHaltsAt trafficConcSucc trafficAltList trafficSkipList trafficSub trafficStutter
      trafficConcRoot 5 trafficAbstractTrace ∧
    trafficExpectedConcreteTrace ∈
      bertEBFinite trafficConcSucc trafficAltList trafficSkipList trafficSub trafficStutter
        trafficConcRoot trafficAbstractTrace ∧
    ∀ T' ∈ bertEBFinite trafficConcSucc trafficAltList trafficSkipList trafficSub trafficStutter
      trafficConcRoot trafficAbstractTrace, T'.length = 5 := by
  have hsucc : ∀ cS op' s', s' ∈ trafficConcSucc cS op' ↔ trafficConcreteLTS.Tr cS op' s' :=
    fun _ _ _ ↦ Iff.rfl
  have halt : ∀ op op', op' ∈ trafficAltList op ↔ op' ∈ trafficAlt op := fun _ _ ↦ Iff.rfl
  have hskip : ∀ op', op' ∈ trafficSkipList ↔ op' ∈ trafficSkip := fun _ ↦ Iff.rfl
  have hmain := bertEB_halts_and_minimal_at hsucc halt hskip trafficConcRoot trafficAbstractTrace 5
    ⟨trafficExpectedConcreteTrace, trafficExpectedConcreteTrace_refines, rfl⟩
    trafficConcrete_refinement_length_ge_five
  refine ⟨hmain.2.1, ?_, ?_⟩
  · exact (mem_bertEBFinite_iff hsucc halt hskip trafficConcRoot trafficAbstractTrace
      trafficExpectedConcreteTrace).mpr
      ⟨trafficExpectedConcreteTrace_refines, trafficConcrete_refinement_length_ge_five⟩
  · intro T' hmem
    obtain ⟨href, hmin⟩ := (mem_bertEBFinite_iff hsucc halt hskip trafficConcRoot
      trafficAbstractTrace T').mp hmem
    exact le_antisymm (hmin trafficExpectedConcreteTrace trafficExpectedConcreteTrace_refines)
      (trafficConcrete_refinement_length_ge_five T' href)

/-- Concrete counterexample on the Traffic Light example (`alg:algEB`, `main.tex:172, 280`):
the literal `t ∩ entry(2)` version of Algorithm 2 returns `[]` at every iteration `k`, failing
to translate `trafficAbstractTrace` even though `trafficExpectedConcreteTrace` is a valid
Event-B trace refinement of length 5. -/
theorem trafficConcrete_literalInter_fails (k : ℕ) :
    bertEBResultAtLiteralInter trafficConcSucc trafficAltList trafficSkipList trafficSub
      trafficStutter trafficConcRoot k trafficAbstractTrace = [] := by
  have hsucc : ∀ cS op' s', s' ∈ trafficConcSucc cS op' ↔ trafficConcreteLTS.Tr cS op' s' :=
    fun _ _ _ ↦ Iff.rfl
  have halt : ∀ op op', op' ∈ trafficAltList op ↔ op' ∈ trafficAlt op := fun _ _ ↦ Iff.rfl
  exact literalInter_incomplete_when_hidden_required (skip := trafficSkip) hsucc halt
    (fun T' href ↦ by
      have hge := trafficConcrete_refinement_length_ge_five T' href
      simp only [trafficAbstractTrace, List.length_cons, List.length_nil]
      omega) k

/-- Concrete counterexample on the Traffic Light example (`alg:algEB`, `main.tex:172, 279`):
under `stutter := Eq` (forced by full-domain `valLe s' cS` per `valLe_antisymm_of_same_domain`),
Algorithm 2 returns `[]` at every iteration `k` because both `activateSystem` and stuttering
`setCarsColors` modify concrete state variables. -/
theorem trafficConcrete_eqStutter_fails (k : ℕ) :
    bertEBResultAt trafficConcSucc trafficAltList trafficSkipList trafficSub Eq
      trafficConcRoot k trafficAbstractTrace = [] := by
  have hsucc : ∀ cS op' s', s' ∈ trafficConcSucc cS op' ↔ trafficConcreteLTS.Tr cS op' s' :=
    fun _ _ _ ↦ Iff.rfl
  have halt : ∀ op op', op' ∈ trafficAltList op ↔ op' ∈ trafficAlt op := fun _ _ ↦ Iff.rfl
  have hskip : ∀ op', op' ∈ trafficSkipList ↔ op' ∈ trafficSkip := fun _ ↦ Iff.rfl
  refine eqStutter_incomplete_when_concrete_evolves hsucc halt hskip
    (stutter := trafficStutter) ?_ (fun _ _ h ↦ h ▸ rfl) ?_ k
  · intro cS op' s' _ htr heq
    subst heq
    cases op' <;> simp only [trafficConcreteLTS, trafficConcSucc] at htr
    · split_ifs at htr with h1
      · have hinit := congrArg TrafficConcState.initialized (List.mem_singleton.mp htr)
        simp only [Bool.not_eq_true'] at h1
        change s'.initialized = true at hinit
        rw [h1] at hinit
        exact Bool.noConfusion hinit
      · exact List.not_mem_nil htr
    · split_ifs at htr with h1
      · have hact := congrArg TrafficConcState.active (List.mem_singleton.mp htr)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        change s'.active = true at hact
        rw [h1.2] at hact
        exact Bool.noConfusion hact
      · exact List.not_mem_nil htr
    · split_ifs at htr
      · exact List.not_mem_nil htr
      · have hcol := congrArg TrafficConcState.carsColor (List.mem_singleton.mp htr)
        cases hcc : s'.carsColor <;> simp [hcc, nextCarColor] at hcol
      · exact List.not_mem_nil htr
    · split_ifs at htr
      · exact List.not_mem_nil htr
      · have hcol := congrArg TrafficConcState.pedsColor (List.mem_singleton.mp htr)
        cases hpc : s'.pedsColor <;> simp [hpc] at hcol
      · exact List.not_mem_nil htr
  · intro T' href
    have hge := trafficConcrete_refinement_length_ge_five T' href
    simp only [trafficAbstractTrace, List.length_cons, List.length_nil]
    omega

/-- CSP-style transition hiding on the Traffic Light case study (Section 7, `main.tex:427`):
hiding `activateSystem` (`skip`) and the stuttering `setCarsColors` transitions (`red → redYellow`)
as `HasTau.τ` maps `trafficExpectedConcreteTrace` to a weak multistep transition
`Cslib.LTS.SMTr` executing the exact abstract trace operations. -/
theorem trafficExpectedConcreteTrace_to_sMTr :
    (hideEventBLTS trafficConcreteLTS trafficStutter trafficAlt trafficSkip).SMTr
      trafficConcRoot (trafficAbstractTrace.map (fun t ↦ HiddenOp.visible t.op))
      (lastState trafficConcRoot trafficExpectedConcreteTrace) :=
  trafficExpectedConcreteTrace_refines.to_sMTr

/-! ### Classical B Interleaved Machine and `bertB` Non-Degenerate Witness (`main.tex:188–239`) -/

/-- Variable identifiers for a non-degenerate classical B data-refinement witness: abstract
variable `absFlag` (`Bool`) and concrete variable `concCode` (`Nat`, encoding `false ↦ 0`,
`true ↦ 1`). -/
inductive BLightVar where
  | absFlag
  | concCode
deriving DecidableEq, Repr

/-- Operation names for the classical B data-refinement witness (`turnOn` and `turnOff`). -/
inductive BLightOp where
  | turnOn
  | turnOff
deriving DecidableEq, Repr

/-- Abstract classical B machine `M_A` with one Boolean variable `absFlag` and two operations
`turnOn` (`0 ↦ 1`) and `turnOff` (`1 ↦ 0`). -/
def bLightAbstract : Machine BLightOp BLightOp BLightVar ℕ where
  refs := ∅
  vars := {.absFlag}
  inv := { s | s .absFlag = some 0 ∨ s .absFlag = some 1 }
  ops :=
    { ⟨.turnOn, ∅, ∅, { t | t.2.1 .absFlag = some 0 ∧ t.2.2.2 .absFlag = some 1 }⟩,
      ⟨.turnOff, ∅, ∅, { t | t.2.1 .absFlag = some 1 ∧ t.2.2.2 .absFlag = some 0 }⟩ }

/-- Concrete classical B machine `M_C` with concrete variable `concCode` (with data-refinement
gluing invariant `concCode = absFlag` when interleaved with `M_A`) and matching `turnOn`/`turnOff`
operations. -/
def bLightConcrete : Machine BLightOp BLightOp BLightVar ℕ where
  refs := ∅
  vars := {.concCode}
  inv := { s | (s .concCode = some 0 ∨ s .concCode = some 1) ∧
    (s .absFlag = none ∨ s .concCode = s .absFlag) }
  ops :=
    { ⟨.turnOn, ∅, ∅, { t | t.2.1 .concCode = some 0 ∧ t.2.2.2 .concCode = some 1 }⟩,
      ⟨.turnOff, ∅, ∅, { t | t.2.1 .concCode = some 1 ∧ t.2.2.2 .concCode = some 0 }⟩ }

/-- Helper valuation assigning `absFlag := a` and `concCode := none` (an abstract state of
`bLightAbstract`). -/
@[expose]
def bLightAbsVal (a : ℕ) : Valuation BLightVar ℕ
  | .absFlag => some a
  | .concCode => none

/-- Helper valuation assigning `absFlag := a` and `concCode := c` (an interleaved state of
`bLightAbstract ∥ bLightConcrete`). -/
@[expose]
def bLightInterVal (a c : ℕ) : Valuation BLightVar ℕ
  | .absFlag => some a
  | .concCode => some c

/-- Parameterless operation call for `op : BLightOp`. -/
@[expose]
def bLightOpCall (op : BLightOp) : OpCall BLightOp BLightVar ℕ :=
  ⟨op, fun _ ↦ none, fun _ ↦ none⟩

/-- Decidable `valLe` on the 2-variable `BLightVar` domain, allowing computable execution of
`bertB` on `bLightAbstract ∥ bLightConcrete`. -/
instance instDecidableValLeBLight (a c : Valuation BLightVar ℕ) : Decidable (valLe a c) :=
  decidable_of_iff
    ((((a .absFlag).isNone || c .absFlag == a .absFlag) &&
      ((a .concCode).isNone || c .concCode == a .concCode)) = true)
    (by
      rw [valLe_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq]
      constructor
      · rintro ⟨h₁, h₂⟩ x v hx
        cases x
        · rcases h₁ with hnone | heq
          · rw [hnone] at hx; cases hx
          · rw [heq, hx]
        · rcases h₂ with hnone | heq
          · rw [hnone] at hx; cases hx
          · rw [heq, hx]
      · intro h
        constructor
        · cases ha : a .absFlag with
          | none => exact Or.inl rfl
          | some v => exact Or.inr (h .absFlag v ha)
        · cases hc : a .concCode with
          | none => exact Or.inl rfl
          | some v => exact Or.inr (h .concCode v hc))

/-- Sound and complete successor enumerator for `(bLightAbstract.interleave bLightConcrete).toLTS`.
-/
@[expose]
def bLightInterSucc (s : Valuation BLightVar ℕ) (call : OpCall BLightOp BLightVar ℕ) :
    List (Valuation BLightVar ℕ) :=
  if call.inputs .absFlag = none ∧ call.inputs .concCode = none ∧
     call.outputs .absFlag = none ∧ call.outputs .concCode = none then
    match call.name with
    | .turnOn =>
      if s .absFlag = some 0 ∧ s .concCode = some 0 then [bLightInterVal 1 1] else []
    | .turnOff =>
      if s .absFlag = some 1 ∧ s .concCode = some 1 then [bLightInterVal 0 0] else []
  else []

/-- Unconditional non-degenerate intended-domain witness jointly inhabiting `Machine.interleave`
(`M_A ∥ M_C`), `DependsOnlyOn`, `Machine.interleave_isSimulationMap_left`, `IsBTraceRefinement`,
and Algorithm 1 (`bertB`) on a 2-step trace `0 → 1 → 0` using distinct operations `turnOn` and
`turnOff`. -/
theorem bLight_interleave_bertB_witness :
    let M_I := bLightAbstract.interleave bLightConcrete
    let rootI := bLightInterVal 0 0
    let T_A : Trace (OpCall BLightOp BLightVar ℕ) (Valuation BLightVar ℕ) :=
      [⟨bLightOpCall .turnOn, bLightAbsVal 1⟩, ⟨bLightOpCall .turnOff, bLightAbsVal 0⟩]
    let T_I : Trace (OpCall BLightOp BLightVar ℕ) (Valuation BLightVar ℕ) :=
      [⟨bLightOpCall .turnOn, bLightInterVal 1 1⟩, ⟨bLightOpCall .turnOff, bLightInterVal 0 0⟩]
    DependsOnlyOn bLightAbstract.vars bLightAbstract.inv ∧
    LTS.IsSimulationMap M_I.toLTS bLightAbstract.toLTS (restrict bLightAbstract.vars) ∧
    (∀ s call s', s' ∈ bLightInterSucc s call ↔ M_I.toLTS.Tr s call s') ∧
    ValidTrace bLightAbstract.toLTS (bLightAbsVal 0) T_A ∧
    T_I ∈ bertB bLightInterSucc valLe rootI T_A ∧
    IsBTraceRefinement M_I.toLTS valLe rootI T_A T_I ∧
    T_I.map (fun t ↦ ⟨t.op, restrict bLightAbstract.vars t.state⟩) = T_A := by
  intro M_I rootI T_A T_I
  have hdep : DependsOnlyOn bLightAbstract.vars bLightAbstract.inv := by
    rw [dependsOnlyOn_iff]
    intro s
    simp [bLightAbstract]
  have hdom0 : HasDomain M_I.vars (bLightInterVal 0 0) := by
    rw [hasDomain_iff]
    intro x; cases x <;> simp [M_I, bLightAbstract, bLightConcrete, bLightInterVal]
  have hdom1 : HasDomain M_I.vars (bLightInterVal 1 1) := by
    rw [hasDomain_iff]
    intro x; cases x <;> simp [M_I, bLightAbstract, bLightConcrete, bLightInterVal]
  have hopOn_mem :
      ⟨.turnOn, ∅, ∅, parBody bLightAbstract.vars bLightConcrete.vars
        { t | t.2.1 .absFlag = some 0 ∧ t.2.2.2 .absFlag = some 1 }
        { t | t.2.1 .concCode = some 0 ∧ t.2.2.2 .concCode = some 1 }⟩ ∈ M_I.ops := by
    rw [Machine.mem_interleave_ops_iff]
    exact ⟨_, Or.inl rfl, _, Or.inl rfl, rfl, rfl, rfl, rfl⟩
  have hopOff_mem :
      ⟨.turnOff, ∅, ∅, parBody bLightAbstract.vars bLightConcrete.vars
        { t | t.2.1 .absFlag = some 1 ∧ t.2.2.2 .absFlag = some 0 }
        { t | t.2.1 .concCode = some 1 ∧ t.2.2.2 .concCode = some 0 }⟩ ∈ M_I.ops := by
    rw [Machine.mem_interleave_ops_iff]
    exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl, rfl, rfl, rfl⟩
  have hsucc : ∀ s call s', s' ∈ bLightInterSucc s call ↔ M_I.toLTS.Tr s call s' := by
    intro s call s'
    rw [Machine.toLTS_tr_iff]
    constructor
    · intro hmem
      cases hname : call.name <;> simp only [bLightInterSucc, hname] at hmem
      · split_ifs at hmem with hcall h0
        · simp only [List.mem_singleton] at hmem
          subst hmem
          have hs_eq : s = bLightInterVal 0 0 := by
            funext x; cases x
            · exact h0.1
            · exact h0.2
          subst hs_eq
          refine ⟨hdom0, hdom1, ?_, ?_, _, hopOn_mem, rfl, ?_, ?_, ?_⟩
          · rw [Machine.interleave_inv_iff]; simp [bLightAbstract, bLightConcrete, bLightInterVal]
          · rw [Machine.interleave_inv_iff]; simp [bLightAbstract, bLightConcrete, bLightInterVal]
          · rw [hasDomain_iff]; intro x; cases x <;> simp [hcall.1, hcall.2.1]
          · rw [hasDomain_iff]; intro x; cases x <;> simp [hcall.2.2.1, hcall.2.2.2]
          · dsimp only
            rw [parBody_iff]
            exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · exact absurd hmem List.not_mem_nil
        · exact absurd hmem List.not_mem_nil
      · split_ifs at hmem with hcall h1
        · simp only [List.mem_singleton] at hmem
          subst hmem
          have hs_eq : s = bLightInterVal 1 1 := by
            funext x; cases x
            · exact h1.1
            · exact h1.2
          subst hs_eq
          refine ⟨hdom1, hdom0, ?_, ?_, _, hopOff_mem, rfl, ?_, ?_, ?_⟩
          · rw [Machine.interleave_inv_iff]; simp [bLightAbstract, bLightConcrete, bLightInterVal]
          · rw [Machine.interleave_inv_iff]; simp [bLightAbstract, bLightConcrete, bLightInterVal]
          · rw [hasDomain_iff]; intro x; cases x <;> simp [hcall.1, hcall.2.1]
          · rw [hasDomain_iff]; intro x; cases x <;> simp [hcall.2.2.1, hcall.2.2.2]
          · dsimp only
            rw [parBody_iff]
            exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · exact absurd hmem List.not_mem_nil
        · exact absurd hmem List.not_mem_nil
    · rintro ⟨_, _, _, _, op, hop, hname_tr, hin, hout, hbody⟩
      rw [Machine.mem_interleave_ops_iff] at hop
      rcases hop with ⟨opA, hopA, opC, hopC, hname_eq, _, _, rfl⟩
      simp only [bLightAbstract, bLightConcrete, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hopA hopC
      have hmemA : BLightVar.absFlag ∈ bLightAbstract.vars := Finset.mem_singleton_self _
      have hmemC : BLightVar.concCode ∈ bLightConcrete.vars := Finset.mem_singleton_self _
      rcases hopA with rfl | rfl <;> rcases hopC with rfl | rfl
      · have hcall : call.inputs .absFlag = none ∧ call.inputs .concCode = none ∧
            call.outputs .absFlag = none ∧ call.outputs .concCode = none := by
          rw [hasDomain_iff] at hin hout
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact Option.not_isSome_iff_eq_none.mp (by simpa using (hin .absFlag).not.mpr (by simp))
          · exact Option.not_isSome_iff_eq_none.mp
              (by simpa using (hin .concCode).not.mpr (by simp))
          · exact Option.not_isSome_iff_eq_none.mp
              (by simpa using (hout .absFlag).not.mpr (by simp))
          · exact Option.not_isSome_iff_eq_none.mp
              (by simpa using (hout .concCode).not.mpr (by simp))
        dsimp only at hname_tr hbody
        rw [parBody_iff] at hbody
        rcases hbody with ⟨⟨ha0, ha1⟩, ⟨hc0, hc1⟩⟩
        simp only [restrict_apply_mem hmemA, restrict_apply_mem hmemC] at ha0 ha1 hc0 hc1
        simp only [bLightInterSucc, hcall, and_self, ite_true, ← hname_tr, ha0, hc0,
          List.mem_singleton]
        funext x; cases x
        · exact ha1
        · exact hc1
      · simp at hname_eq
      · simp at hname_eq
      · have hcall : call.inputs .absFlag = none ∧ call.inputs .concCode = none ∧
            call.outputs .absFlag = none ∧ call.outputs .concCode = none := by
          rw [hasDomain_iff] at hin hout
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact Option.not_isSome_iff_eq_none.mp (by simpa using (hin .absFlag).not.mpr (by simp))
          · exact Option.not_isSome_iff_eq_none.mp
              (by simpa using (hin .concCode).not.mpr (by simp))
          · exact Option.not_isSome_iff_eq_none.mp
              (by simpa using (hout .absFlag).not.mpr (by simp))
          · exact Option.not_isSome_iff_eq_none.mp
              (by simpa using (hout .concCode).not.mpr (by simp))
        dsimp only at hname_tr hbody
        rw [parBody_iff] at hbody
        rcases hbody with ⟨⟨ha1, ha0⟩, ⟨hc1, hc0⟩⟩
        simp only [restrict_apply_mem hmemA, restrict_apply_mem hmemC] at ha0 ha1 hc0 hc1
        simp only [bLightInterSucc, hcall, and_self, ite_true, ← hname_tr, ha1, hc1,
          List.mem_singleton]
        funext x; cases x
        · exact ha0
        · exact hc0
  have htr01 : M_I.toLTS.Tr (bLightInterVal 0 0) (bLightOpCall .turnOn) (bLightInterVal 1 1) :=
    (hsucc _ _ _).mp (by simp [bLightInterSucc, bLightOpCall, bLightInterVal])
  have htr10 : M_I.toLTS.Tr (bLightInterVal 1 1) (bLightOpCall .turnOff) (bLightInterVal 0 0) :=
    (hsucc _ _ _).mp (by simp [bLightInterSucc, bLightOpCall, bLightInterVal])
  have hvalI : ValidTrace M_I.toLTS rootI T_I :=
    validTrace_cons_iff.mpr ⟨htr01, validTrace_cons_iff.mpr ⟨htr10, validTrace_nil M_I.toLTS _⟩⟩
  have hproj := Machine.interleave_trace_refines_projection hdep hvalI
  have hres0 : restrict bLightAbstract.vars (bLightInterVal 0 0) = bLightAbsVal 0 := by
    funext x; cases x <;> rfl
  have hres1 : restrict bLightAbstract.vars (bLightInterVal 1 1) = bLightAbsVal 1 := by
    funext x; cases x <;> rfl
  have hmap : T_I.map (fun t ↦ ⟨t.op, restrict bLightAbstract.vars t.state⟩) = T_A := by
    simp [T_I, T_A, hres0, hres1]
  have href : IsBTraceRefinement M_I.toLTS valLe rootI T_A T_I := by
    simpa [hmap] using hproj.2
  have hmem_bertB : T_I ∈ bertB bLightInterSucc valLe rootI T_A :=
    (mem_bertB_iff hsucc rootI T_A T_I).mpr href
  refine ⟨hdep, Machine.interleave_isSimulationMap_left hdep, hsucc, ?_, hmem_bertB, href, hmap⟩
  simpa [rootI, hres0, hmap] using hproj.1

end Papers.arxiv_2207_14043
