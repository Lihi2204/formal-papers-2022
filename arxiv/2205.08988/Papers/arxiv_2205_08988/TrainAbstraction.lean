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

public import Papers.arxiv_2205_08988.TrainTraces

import Mathlib.Data.Set.Insert

/-!
# Alternate View Abstraction (`train_routes`), Flattening (`train_1_flatten`), VO3, and VO3.1

This module formalizes Section 5.3 (Listings 4, 5, 6, 7, `main.tex:691-913`) of `arXiv:2205.08988`:

- Abstract context `train_routes_ctx` (Listing 5, `main.tex:740-751`) and abstract machine
  `train_routes` (Listing 4, `main.tex:703-737`).
- Gluing invariants `@glue1`, `@glue2`, `@glue3` (`main.tex:802-804`) and flattened machine
  `train_1_flatten` (`train_1_merged`, Listing 7, `main.tex:788-850`).
- Behavioral equivalence (`BehaviorEquiv`, `Cslib.LTS.IsBisimulation`, `TraceEq`) between
  `train_1` and `train_1_flatten` (`main.tex:347, 762, 878`).
- Alternate view abstraction theorem proving `train_routes` abstracts `train_1` (and
  `train_1_beebook` via instantiation-abstraction commutation, `main.tex:389-393`).
- **REQ3 / VO3** on `train_routes` (`main.tex:853-876`): every route status cycles strictly
  `free → reserved → formed → free`.
- **VO3 → VO3.1 Gluing Translation** (`main.tex:882-912`): exact formalization of the relational
  maplet-image translation formula (`main.tex:885, 899`) and transfer of REQ3 to `train_1` and
  `train_1_beebook` (including Route 8 and a concrete `point_positionning` stuttering step,
  `main.tex:902-912`).
- Compiling formalization-note witness showing why the omitted `...` invariant (`inv2_3`) in
  Listing 7 (`main.tex:805`) is essential to discharge `route_freeing` refinement, plus a joint
  non-vacuity theorem on `train_ctx0_beebook`.

## Main definitions

- `RoutesStatus`, `statusCode`, `nextStatus`, `RouteStatusStep`: `train_routes_ctx` and REQ3 step.
- `RoutesEvent`, `RoutesTr`, `trainRoutesMachine`: abstract machine `train_routes`.
- `TrainRoutesGluing`, `gluedStatus`, `train1ToRoutesEvent`, `train1FlattenMachine`.
- `vo31StatusTranslation`, `Vo31CodeStep`: exact VO3.1 translation formula (`main.tex:885, 899`).

## Main results

- `trainRoutes_req3_step`, `trainRoutes_req3_cycle_of_mTr`, `trainRoutes_satisfies_vo3`.
- `trainRoutesGluing_iff_eq_gluedStatus`, `train1Flatten_bisimilar_train1`,
  `train1Flatten_refines_trainRoutes`, `trainRoutes_abstracts_train1`,
  `trainRoutes_abstracts_train1Beebook`.
- `vo31StatusTranslation_eq_singleton`, `train1_vo31_req3_projection`,
  `train1Beebook_vo31_R8_projection`, `train1Beebook_R8_dotted_stuttering_witness`.
- `listing7_printed_invariants_insufficient_for_route_freeing`,
  `nonvacuity_complete_interlocking_system`.
-/

public section

namespace Papers.arxiv_2205_08988

open Cslib

universe u v

/-! ### Abstract Context `train_routes_ctx` and Machine `train_routes` (Listings 4 & 5) -/

/-- `RoutesStatus` from `train_routes_ctx` (`@axm_r`, Listing 5, `main.tex:745-750`):
partitioned into `{free}`, `{reserved}`, and `{formed}`. -/
inductive RoutesStatus : Type
  | free
  | reserved
  | formed
  deriving DecidableEq, Repr

/-- Numerical status code used in the VO3.1 translation (`main.tex:889-891`):
`1` for `free`, `2` for `reserved`, `3` for `formed`. -/
@[expose] def statusCode : RoutesStatus → ℕ
  | .free => 1
  | .reserved => 2
  | .formed => 3

/-- Cyclic successor status along REQ3 (`free → reserved → formed → free`, `main.tex:854`). -/
@[expose] def nextStatus : RoutesStatus → RoutesStatus
  | .free => .reserved
  | .reserved => .formed
  | .formed => .free

/-- Allowed non-stuttering status transition for a single route under REQ3 (`main.tex:854`). -/
def RouteStatusStep (a b : RoutesStatus) : Prop :=
  (a = .free ∧ b = .reserved) ∨ (a = .reserved ∧ b = .formed) ∨ (a = .formed ∧ b = .free)

theorem routeStatusStep_iff_eq_nextStatus (a b : RoutesStatus) :
    RouteStatusStep a b ↔ b = nextStatus a := by
  cases a <;> cases b <;> simp [RouteStatusStep, nextStatus]

/-- Events of `train_routes` (Listing 4, `main.tex:715-735`). -/
inductive RoutesEvent (ROUTES : Type u) : Type u where
  /-- `route_reservation(r)`: transitions `rs(r)` from `free` to `reserved`. -/
  | routeReservation (r : ROUTES)
  /-- `route_freeing(r)`: transitions `rs(r)` from `formed` to `free`. -/
  | routeFreeing (r : ROUTES)
  /-- `route_formation(r)`: transitions `rs(r)` from `reserved` to `formed`. -/
  | routeFormation (r : ROUTES)
  deriving DecidableEq, Repr

/-- Single-step transition relation of `train_routes` (Listing 4, `main.tex:715-735`). -/
inductive RoutesTr {ROUTES : Type u} :
    (ROUTES → RoutesStatus) → RoutesEvent ROUTES → (ROUTES → RoutesStatus) → Prop where
  | routeReservation {rs rs' : ROUTES → RoutesStatus} {r : ROUTES}
      (hgrd : rs r = .free)
      (hact : rs' r = .reserved)
      (hother : ∀ r', r' ≠ r → rs' r' = rs r') :
      RoutesTr rs (.routeReservation r) rs'
  | routeFreeing {rs rs' : ROUTES → RoutesStatus} {r : ROUTES}
      (hgrd : rs r = .formed)
      (hact : rs' r = .free)
      (hother : ∀ r', r' ≠ r → rs' r' = rs r') :
      RoutesTr rs (.routeFreeing r) rs'
  | routeFormation {rs rs' : ROUTES → RoutesStatus} {r : ROUTES}
      (hgrd : rs r = .reserved)
      (hact : rs' r = .formed)
      (hother : ∀ r', r' ≠ r → rs' r' = rs r') :
      RoutesTr rs (.routeFormation r) rs'

/-- The abstracted Event-B machine `train_routes` (Listing 4, `main.tex:703-737`). -/
def trainRoutesMachine (ROUTES : Type u) :
    EventBMachine (ROUTES → RoutesStatus) (RoutesEvent ROUTES) where
  lts := { Tr := RoutesTr }
  init := {fun _ ↦ .free}
  inv := Set.univ
  init_inv _ _ := trivial
  tr_inv _ _ _ _ _ := trivial

@[simp] theorem trainRoutesMachine_init (ROUTES : Type u) (rs : ROUTES → RoutesStatus) :
    rs ∈ (trainRoutesMachine ROUTES).init ↔ rs = fun _ ↦ .free :=
  Iff.rfl

@[simp] theorem trainRoutesMachine_inv (ROUTES : Type u) (rs : ROUTES → RoutesStatus) :
    rs ∈ (trainRoutesMachine ROUTES).inv ↔ True :=
  iff_true_intro trivial

@[simp] theorem trainRoutesMachine_tr (ROUTES : Type u) (rs rs' : ROUTES → RoutesStatus)
    (e : RoutesEvent ROUTES) :
    (trainRoutesMachine ROUTES).lts.Tr rs e rs' ↔ RoutesTr rs e rs' :=
  Iff.rfl

/-- `train_routes` is a deterministic `Cslib.LTS`. -/
theorem trainRoutes_deterministic (ROUTES : Type u) :
    (trainRoutesMachine ROUTES).lts.Deterministic := by
  refine ⟨fun rs e rs₁ rs₂ h₁ h₂ ↦ ?_⟩
  rw [trainRoutesMachine_tr] at h₁ h₂
  cases h₁ with
  | routeReservation _hgrd₁ hact₁ hother₁ =>
    rename_i r
    cases h₂ with
    | routeReservation _hgrd₂ hact₂ hother₂ =>
      funext r'
      by_cases hrr' : r' = r
      · subst hrr'; exact hact₁.trans hact₂.symm
      · exact (hother₁ r' hrr').trans (hother₂ r' hrr').symm
  | routeFreeing _hgrd₁ hact₁ hother₁ =>
    rename_i r
    cases h₂ with
    | routeFreeing _hgrd₂ hact₂ hother₂ =>
      funext r'
      by_cases hrr' : r' = r
      · subst hrr'; exact hact₁.trans hact₂.symm
      · exact (hother₁ r' hrr').trans (hother₂ r' hrr').symm
  | routeFormation _hgrd₁ hact₁ hother₁ =>
    rename_i r
    cases h₂ with
    | routeFormation _hgrd₂ hact₂ hother₂ =>
      funext r'
      by_cases hrr' : r' = r
      · subst hrr'; exact hact₁.trans hact₂.symm
      · exact (hother₁ r' hrr').trans (hother₂ r' hrr').symm

/-! ### REQ3 / VO3 on `train_routes` (`main.tex:853-876`) -/

/-- **REQ3 Single-Step Property on `train_routes`** (`main.tex:854-876`):
For every route `r`, every transition of `train_routes` either leaves `rs(r)` unchanged (acting on
another route) or advances `rs(r)` strictly along `free → reserved → formed → free`. -/
theorem trainRoutes_req3_step {ROUTES : Type u} (r : ROUTES)
    {rs rs' : ROUTES → RoutesStatus} {e : RoutesEvent ROUTES} (htr : RoutesTr rs e rs') :
    rs' r = rs r ∨ RouteStatusStep (rs r) (rs' r) := by
  cases htr with
  | routeReservation hgrd hact hother =>
    rename_i r₀
    by_cases h : r = r₀
    · subst h; exact Or.inr (Or.inl ⟨hgrd, hact⟩)
    · exact Or.inl (hother r h)
  | routeFormation hgrd hact hother =>
    rename_i r₀
    by_cases h : r = r₀
    · subst h; exact Or.inr (Or.inr (Or.inl ⟨hgrd, hact⟩))
    · exact Or.inl (hother r h)
  | routeFreeing hgrd hact hother =>
    rename_i r₀
    by_cases h : r = r₀
    · subst h; exact Or.inr (Or.inr (Or.inr ⟨hgrd, hact⟩))
    · exact Or.inl (hother r h)

/-- `train_routes` satisfies the VO3 state-space projection task `MC; SPRJ(rs(r))` for every
route `r` (`main.tex:858-876`). -/
theorem trainRoutes_satisfies_vo3 (ROUTES : Type u) (r : ROUTES) :
    SatisfiesVO (trainRoutesMachine ROUTES)
      {stateProjectionTask (fun rs ↦ rs r) RouteStatusStep} := by
  rw [satisfiesVO_iff]
  intro vt hvt
  have hEq : vt = stateProjectionTask (fun rs ↦ rs r) RouteStatusStep :=
    Set.mem_singleton_iff.mp hvt
  subst hEq
  rw [stateProjectionTask_iff]
  intro rs e rs' _ htr
  exact trainRoutes_req3_step r ((trainRoutesMachine_tr ROUTES rs rs' e).mp htr)

/-- Target route of a `RoutesEvent`. -/
@[expose] def RoutesEvent.route {ROUTES : Type u} : RoutesEvent ROUTES → ROUTES
  | .routeReservation r => r
  | .routeFreeing r => r
  | .routeFormation r => r

/-- Number of events in a `train_routes` trace acting on route `r`. -/
noncomputable def countRouteEvents {ROUTES : Type u} (r : ROUTES) :
    List (RoutesEvent ROUTES) → ℕ
  | [] => 0
  | e :: es =>
    let := Classical.propDecidable (e.route = r)
    (if e.route = r then 1 else 0) + countRouteEvents r es

/-- **REQ3 Cyclic Execution Theorem on `train_routes`** (`main.tex:854`):
Along every finite execution of `train_routes` starting from `INITIALISATION` (`fun _ ↦ .free`),
the status of any route `r` after `k = countRouteEvents r μs` transitions on `r` equals
`nextStatus^[k] .free`, strictly cycling `free → reserved → formed → free`. -/
theorem trainRoutes_req3_cycle_of_mTr {ROUTES : Type u} (r : ROUTES)
    {rs₀ rs : ROUTES → RoutesStatus} {μs : List (RoutesEvent ROUTES)}
    (hmtr : (trainRoutesMachine ROUTES).lts.MTr rs₀ μs rs) :
    rs r = nextStatus^[countRouteEvents r μs] (rs₀ r) := by
  classical
  induction hmtr with
  | refl => rfl
  | @stepL rs₁ e rs₂ es rs₃ htr _ ih =>
    have htr' : RoutesTr rs₁ e rs₂ := (trainRoutesMachine_tr ROUTES rs₁ rs₂ e).mp htr
    rw [ih]
    have hstep : rs₂ r = if e.route = r then nextStatus (rs₁ r) else rs₁ r := by
      cases htr' with
      | routeReservation hgrd hact hother =>
        rename_i r₀
        by_cases h : r₀ = r
        · subst h; simp [RoutesEvent.route, hact, hgrd, nextStatus]
        · have hne : r ≠ r₀ := Ne.symm h
          simp [RoutesEvent.route, h, hother r hne]
      | routeFormation hgrd hact hother =>
        rename_i r₀
        by_cases h : r₀ = r
        · subst h; simp [RoutesEvent.route, hact, hgrd, nextStatus]
        · have hne : r ≠ r₀ := Ne.symm h
          simp [RoutesEvent.route, h, hother r hne]
      | routeFreeing hgrd hact hother =>
        rename_i r₀
        by_cases h : r₀ = r
        · subst h; simp [RoutesEvent.route, hact, hgrd, nextStatus]
        · have hne : r ≠ r₀ := Ne.symm h
          simp [RoutesEvent.route, h, hother r hne]
    by_cases h : e.route = r
    · have hcnt : countRouteEvents r (e :: es) = countRouteEvents r es + 1 := by
        simp [countRouteEvents, h, Nat.add_comm]
      rw [hcnt, Function.iterate_succ_apply, hstep]
      simp [h]
    · have hcnt : countRouteEvents r (e :: es) = countRouteEvents r es := by
        simp [countRouteEvents, h]
      rw [hcnt, hstep]
      simp [h]

/-! ### Gluing Invariants (`@glue1`–`@glue3`) and Flattened Machine `train_1_flatten` (Listing 7) -/

/-- The three gluing invariants linking `train_1_flatten` and `train_routes`
(`@glue1`, `@glue2`, `@glue3`, Listing 7, `main.tex:802-804`):
- `@glue1`: `rs~[{free}] ∩ (resrt ∪ frm) = ∅`
- `@glue2`: `rs~[{reserved}] = resrt \ frm`
- `@glue3`: `rs~[{formed}] = frm` -/
structure TrainRoutesGluing {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) (rs : ROUTES → RoutesStatus) : Prop where
  /-- `@glue1`: `rs~[{free}] ∩ (resrt ∪ frm) = ∅`. -/
  glue1 : ∀ r, rs r = .free → r ∉ s.resrt ∪ s.frm
  /-- `@glue2`: `rs~[{reserved}] = resrt \ frm`. -/
  glue2 : ∀ r, rs r = .reserved ↔ r ∈ s.resrt \ s.frm
  /-- `@glue3`: `rs~[{formed}] = frm`. -/
  glue3 : ∀ r, rs r = .formed ↔ r ∈ s.frm

/-- `@glue2` and `@glue3` alone already entail `@glue1` (and in fact characterize `rs~[{free}]`
exactly as `(resrt ∪ frm)ᶜ`). -/
theorem glue1_of_glue2_glue3 {ROUTES : Type u} {BLOCKS : Type v}
    {s : Train1State ROUTES BLOCKS} {rs : ROUTES → RoutesStatus}
    (hg2 : ∀ r, rs r = .reserved ↔ r ∈ s.resrt \ s.frm)
    (hg3 : ∀ r, rs r = .formed ↔ r ∈ s.frm) :
    ∀ r, rs r = .free ↔ r ∉ s.resrt ∪ s.frm := by
  intro r
  constructor
  · intro hfree hmem
    rcases hmem with hres | hfrm
    · by_cases hfrm : r ∈ s.frm
      · have h := (hg3 r).mpr hfrm; rw [hfree] at h; cases h
      · have h := (hg2 r).mpr ⟨hres, hfrm⟩; rw [hfree] at h; cases h
    · have h := (hg3 r).mpr hfrm; rw [hfree] at h; cases h
  · intro hnot
    cases hrs : rs r with
    | free => rfl
    | reserved =>
      exact False.elim (hnot (Or.inl ((hg2 r).mp hrs).1))
    | formed =>
      exact False.elim (hnot (Or.inr ((hg3 r).mp hrs)))

/-- Unique functional route-status assignment determined by `Train1State` (`main.tex:802-804`). -/
noncomputable def gluedStatus {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) (r : ROUTES) : RoutesStatus :=
  let := Classical.propDecidable (r ∈ s.frm)
  let := Classical.propDecidable (r ∈ s.resrt)
  if r ∈ s.frm then .formed else if r ∈ s.resrt then .reserved else .free

private theorem gluedStatus_congr {ROUTES : Type u} {BLOCKS : Type v}
    {s s' : Train1State ROUTES BLOCKS}
    (hresrt : s'.resrt = s.resrt) (hfrm : s'.frm = s.frm) :
    gluedStatus s' = gluedStatus s := by
  classical
  funext r
  by_cases hf : r ∈ s.frm <;> by_cases hr : r ∈ s.resrt <;>
    simp [gluedStatus, hresrt, hfrm, hf, hr]

/-- The three gluing invariants `@glue1`, `@glue2`, `@glue3` hold if and only if
`rs = gluedStatus s`. -/
theorem trainRoutesGluing_iff_eq_gluedStatus {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) (rs : ROUTES → RoutesStatus) :
    TrainRoutesGluing s rs ↔ rs = gluedStatus s := by
  classical
  constructor
  · intro hg
    funext r
    by_cases hfrm : r ∈ s.frm
    · simp only [gluedStatus, hfrm, ↓reduceIte]
      exact (hg.glue3 r).mpr hfrm
    · by_cases hres : r ∈ s.resrt
      · simp only [gluedStatus, hfrm, hres, ↓reduceIte]
        exact (hg.glue2 r).mpr ⟨hres, hfrm⟩
      · simp only [gluedStatus, hfrm, hres, ↓reduceIte]
        exact (glue1_of_glue2_glue3 hg.glue2 hg.glue3 r).mpr
          (fun h ↦ by rcases h with h | h <;> contradiction)
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro r hfree
      simp only [gluedStatus] at hfree
      by_cases hfrm : r ∈ s.frm
      · simp [hfrm] at hfree
      · by_cases hres : r ∈ s.resrt
        · simp [hfrm, hres] at hfree
        · rintro (h | h) <;> contradiction
    · intro r
      simp only [gluedStatus]
      by_cases hfrm : r ∈ s.frm
      · simp [hfrm]
      · by_cases hres : r ∈ s.resrt <;> simp [hfrm, hres]
    · intro r
      simp only [gluedStatus]
      by_cases hfrm : r ∈ s.frm
      · simp [hfrm]
      · by_cases hres : r ∈ s.resrt <;> simp [hfrm, hres]

/-- Event refinement map from `train_1` / `train_1_flatten` to `train_routes`
(Listing 7, `main.tex:817-848`): `route_reservation`, `route_formation`, and `route_freeing`
refine the identically named events of `train_routes`, while train-movement and point-positioning
events map to `skip`. -/
@[expose] def train1ToRoutesEvent {ROUTES : Type u} {BLOCKS : Type v} :
    Train1Event ROUTES BLOCKS → EventLabel (RoutesEvent ROUTES)
  | .routeReservation r => .event (.routeReservation r)
  | .routeFreeing r => .event (.routeFreeing r)
  | .routeFormation r => .event (.routeFormation r)
  | .frontMove1 _ => .skip
  | .frontMove2 _ _ => .skip
  | .backMove1 _ => .skip
  | .backMove2 _ => .skip
  | .pointPositionning _ => .skip

/-- The flattened machine `train_1_flatten` (`train_1_merged`, Listing 7, `main.tex:753-850`),
constructed as the conservative gluing extension of `train_1` with `gluedStatus` (adding the
gluing invariants without strengthening any guard, `main.tex:347, 878`). -/
noncomputable def train1FlattenMachine {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    EventBMachine (Train1State ROUTES BLOCKS × (ROUTES → RoutesStatus))
      (Train1Event ROUTES BLOCKS) :=
  conservativeGluingMachine (train1Machine ctx) gluedStatus

/-- `train_1` and `train_1_flatten` are strongly bisimilar (`main.tex:347, 762, 878`). -/
theorem train1Flatten_bisimilar_train1 {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    BehaviorEquiv (train1Machine ctx) (train1FlattenMachine ctx)
      (fun s p ↦ s ∈ (train1Machine ctx).inv ∧ p = (s, gluedStatus s)) :=
  conservative_gluing_bisimilar (train1Machine ctx) gluedStatus

/-- `train_1` and `train_1_flatten` have the exact same set of traces (`main.tex:762`). -/
theorem train1Flatten_traceEq_train1 {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    (train1Machine ctx).traces = (train1FlattenMachine ctx).traces :=
  conservative_gluing_traceEq (train1Machine ctx) gluedStatus

/-- **Refinement `train_routes ⊑ train_1_flatten`** (Listing 7, `main.tex:757-850`):
`train_1_flatten` is a valid Event-B refinement of `train_routes` under `train1ToRoutesEvent` and
the gluing invariants `@glue1`–`@glue3`. Note that `route_freeing` uses
`train1_route_freeing_implies_formed` (deriving `r ∈ frm` from `r ∈ resrt \ ran(rsrtbl)` via
`inv2_3` and `@axm3`). -/
theorem train1Flatten_refines_trainRoutes {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    EventBRefines (trainRoutesMachine ROUTES) (train1FlattenMachine ctx)
      train1ToRoutesEvent (fun p rs ↦ rs = p.2) where
  init_refines p₀ hp₀ := by
    classical
    rcases hp₀ with ⟨hinit₁, hglue₀⟩
    have hs₀ : p₀.1 = train1InitState ROUTES BLOCKS := (train1Machine_init ctx p₀.1).mp hinit₁
    have hrs₀ : p₀.2 = fun _ ↦ .free := by
      rw [hglue₀, hs₀]
      funext r
      simp [gluedStatus]
    exact ⟨fun _ ↦ .free, (trainRoutesMachine_init ROUTES _).mpr rfl, hrs₀.symm⟩
  step_event p rs p' e_c e_a hp _ hEq htr hρ := by
    classical
    rcases hp with ⟨hinv₁_m, hp2⟩
    have hinv₁ : Train1Inv ctx p.1 := (train1Machine_inv ctx p.1).mp hinv₁_m
    rcases htr with ⟨htr₁_m, hp'2⟩
    have htr₁ : Train1Tr ctx p.1 e_c p'.1 := (train1Machine_tr ctx p.1 p'.1 e_c).mp htr₁_m
    subst hEq
    rw [hp2, hp'2]
    cases htr₁ with
    | routeReservation hr _hdisj hresrt _hresbl _hrs1 _hrs2 _hocc _htrk hfrm _hlbt =>
      rename_i r
      cases hρ
      have hnfrm : r ∉ p.1.frm := fun h ↦ hr (hinv₁.inv2_2 h)
      refine ⟨gluedStatus p'.1, (trainRoutesMachine_tr ROUTES _ _ _).mpr ?_, rfl⟩
      refine RoutesTr.routeReservation ?_ ?_ ?_
      · simp [gluedStatus, hnfrm, hr]
      · simp [gluedStatus, hfrm, hnfrm, hresrt]
      · intro r' hne
        by_cases hf' : r' ∈ p.1.frm <;> by_cases hr' : r' ∈ p.1.resrt <;>
          simp [gluedStatus, hfrm, hresrt, hne, hf', hr']
    | routeFormation hr _htrk_eq hresrt _hresbl _hrsrtbl _hocc _htrk hfrm _hlbt =>
      rename_i r
      cases hρ
      refine ⟨gluedStatus p'.1, (trainRoutesMachine_tr ROUTES _ _ _).mpr ?_, rfl⟩
      refine RoutesTr.routeFormation ?_ ?_ ?_
      · simp [gluedStatus, hr.2, hr.1]
      · simp [gluedStatus, hfrm]
      · intro r' hne
        by_cases hf' : r' ∈ p.1.frm <;> by_cases hr' : r' ∈ p.1.resrt <;>
          simp [gluedStatus, hfrm, hresrt, hne, hf', hr']
    | routeFreeing hr hfree hresrt _hresbl _hrsrtbl _hocc _htrk hfrm _hlbt =>
      rename_i r
      cases hρ
      have hfrm_r : r ∈ p.1.frm := train1_route_freeing_implies_formed hinv₁ hr hfree
      refine ⟨gluedStatus p'.1, (trainRoutesMachine_tr ROUTES _ _ _).mpr ?_, rfl⟩
      refine RoutesTr.routeFreeing ?_ ?_ ?_
      · simp [gluedStatus, hfrm_r]
      · simp [gluedStatus, hfrm, hresrt]
      · intro r' hne
        by_cases hf' : r' ∈ p.1.frm <;> by_cases hr' : r' ∈ p.1.resrt <;>
          simp [gluedStatus, hfrm, hresrt, hne, hf', hr']
    | pointPositionning => cases hρ
    | frontMove1 => cases hρ
    | frontMove2 => cases hρ
    | backMove1 => cases hρ
    | backMove2 => cases hρ
  step_skip p rs p' e_c hp _ hEq htr hρ := by
    rcases hp with ⟨_, hp2⟩
    rcases htr with ⟨htr₁_m, hp'2⟩
    have htr₁ : Train1Tr ctx p.1 e_c p'.1 := (train1Machine_tr ctx p.1 p'.1 e_c).mp htr₁_m
    subst hEq
    rw [hp2, hp'2]
    cases htr₁ with
    | pointPositionning _ hresrt _ _ _ _ hfrm _ =>
      exact (gluedStatus_congr hresrt hfrm).symm
    | frontMove1 _ _ _ hresrt _ _ _ _ hfrm _ =>
      exact (gluedStatus_congr hresrt hfrm).symm
    | frontMove2 _ _ _ hresrt _ _ _ _ hfrm _ =>
      exact (gluedStatus_congr hresrt hfrm).symm
    | backMove1 _ _ _ _ hresrt _ _ _ _ _ hfrm _ =>
      exact (gluedStatus_congr hresrt hfrm).symm
    | backMove2 _ _ _ hresrt _ _ _ _ _ hfrm _ =>
      exact (gluedStatus_congr hresrt hfrm).symm
    | routeReservation => simp [train1ToRoutesEvent] at hρ
    | routeFormation => simp [train1ToRoutesEvent] at hρ
    | routeFreeing => simp [train1ToRoutesEvent] at hρ

/-- **Main Alternate View Abstraction Theorem** (§4.1.2 & §5.3, `main.tex:335-349, 753-850`):
Combining behavioral equivalence `train_1 ~ train_1_flatten` with the refinement
`train_routes ⊑ train_1_flatten` via `alternateViewAbstraction_of_flattened_refinement`,
`train_routes` is a valid alternate view abstraction of `train_1` under the gluing map
`gluedStatus` (equivalently `TrainRoutesGluing`). -/
theorem trainRoutes_abstracts_train1 {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    AlternateViewAbstraction (train1Machine ctx) (trainRoutesMachine ROUTES)
      train1ToRoutesEvent (fun s rs ↦ rs = gluedStatus s) := by
  have habs_comp := (alternateViewAbstraction_iff_refines _ _ _ _).mp
    (alternateViewAbstraction_of_flattened_refinement
      (train1Flatten_bisimilar_train1 ctx) (train1Flatten_refines_trainRoutes ctx))
  rw [alternateViewAbstraction_iff_refines]
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ hc₀
    obtain ⟨a₀, ha₀, _, ⟨_, rfl⟩, hEq⟩ := habs_comp.init_refines c₀ hc₀
    exact ⟨a₀, ha₀, hEq⟩
  · intro c a c' e_c e_a hc ha hEq htr hρ
    obtain ⟨a', htrA, _, ⟨_, rfl⟩, hEq'⟩ :=
      habs_comp.step_event hc ha ⟨(c, gluedStatus c), ⟨hc, rfl⟩, hEq⟩ htr hρ
    exact ⟨a', htrA, hEq'⟩
  · intro c a c' e_c hc ha hEq htr hρ
    obtain ⟨_, ⟨_, rfl⟩, hEq'⟩ :=
      habs_comp.step_skip hc ha ⟨(c, gluedStatus c), ⟨hc, rfl⟩, hEq⟩ htr hρ
    exact hEq'

/-- Equivalent form of `trainRoutes_abstracts_train1` directly in terms of `@glue1`–`@glue3`. -/
theorem trainRoutes_abstracts_train1_gluing {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    AlternateViewAbstraction (train1Machine ctx) (trainRoutesMachine ROUTES)
      train1ToRoutesEvent TrainRoutesGluing := by
  have h := (alternateViewAbstraction_iff_refines _ _ _ _).mp (trainRoutes_abstracts_train1 ctx)
  rw [alternateViewAbstraction_iff_refines]
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ hc₀
    obtain ⟨a₀, ha₀, hEq⟩ := h.init_refines c₀ hc₀
    exact ⟨a₀, ha₀, (trainRoutesGluing_iff_eq_gluedStatus c₀ a₀).mpr hEq⟩
  · intro c a c' e_c e_a hc ha hg htr hρ
    obtain ⟨a', htrA, hEq'⟩ :=
      h.step_event hc ha ((trainRoutesGluing_iff_eq_gluedStatus c a).mp hg) htr hρ
    exact ⟨a', htrA, (trainRoutesGluing_iff_eq_gluedStatus c' a').mpr hEq'⟩
  · intro c a c' e_c hc ha hg htr hρ
    exact (trainRoutesGluing_iff_eq_gluedStatus c' a).mpr
      (h.step_skip hc ha ((trainRoutesGluing_iff_eq_gluedStatus c a).mp hg) htr hρ)

/-- Instantiation-abstraction commutation (§4.2.1, `main.tex:389-393`): `train_routes` on
`BeebookRoute` is a valid alternate view abstraction of `train_1_beebook`. -/
theorem trainRoutes_abstracts_train1Beebook :
    AlternateViewAbstraction train1BeebookMachine (trainRoutesMachine BeebookRoute)
      train1ToRoutesEvent (fun s rs ↦ rs = gluedStatus s) :=
  instantiation_preserves_abstraction
    (fun ctx : TrainCtx0 BeebookRoute BeebookBlock ↦ train1Machine ctx)
    (fun _ ↦ trainRoutesMachine BeebookRoute)
    (fun _ ↦ train1ToRoutesEvent)
    (fun _ s rs ↦ rs = gluedStatus s)
    (fun ctx ↦ trainRoutes_abstracts_train1 ctx)
    beebookCtx

/-! ### VO3 → VO3.1 Gluing Translation Formula & Transfer to `train_1` (`main.tex:878-912`) -/

/-- Exact relational maplet-image translation formula from `main.tex:885, 899`:
`({1 ↦ ({x | x ∉ resrt ∪ frm} \ (ROUTES \ {r}))} ∪ {2 ↦ ((resrt \ frm) \ (ROUTES \ {r}))} ∪`
` {3 ↦ (frm \ (ROUTES \ {r}))})~[{{r}}]`. -/
@[expose] def vo31StatusTranslation {ROUTES : Type u}
    (resrt frm : Set ROUTES) (r : ROUTES) : Set ℕ :=
  let s1 : Set ROUTES := {x | x ∉ resrt ∪ frm} \ (Set.univ \ {r})
  let s2 : Set ROUTES := (resrt \ frm) \ (Set.univ \ {r})
  let s3 : Set ROUTES := frm \ (Set.univ \ {r})
  {k : ℕ | (k = 1 ∧ s1 = {r}) ∨ (k = 2 ∧ s2 = {r}) ∨ (k = 3 ∧ s3 = {r})}

/-- Allowed active transitions on VO3.1 status codes (`{1} → {2} → {3} → {1}`,
`main.tex:889-905`). -/
def Vo31CodeStep (a b : Set ℕ) : Prop :=
  (a = {1} ∧ b = {2}) ∨ (a = {2} ∧ b = {3}) ∨ (a = {3} ∧ b = {1})

private theorem sdiff_compl_singleton_eq_singleton_iff {α : Type u} {A : Set α} {r : α} :
    A \ (Set.univ \ {r}) = {r} ↔ r ∈ A := by
  constructor
  · intro h
    have hmem : r ∈ A \ (Set.univ \ {r}) := by rw [h]; exact Set.mem_singleton r
    exact hmem.1
  · intro hr
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, not_not]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨hr, rfl⟩

/-- **Soundness of VO3 → VO3.1 Translation** (`main.tex:882-901`):
Under `@glue1`–`@glue3` (`TrainRoutesGluing s rs`), `vo31StatusTranslation s.resrt s.frm r`
equals the singleton `{statusCode (rs r)}` (`{1}` for `free`, `{2}` for `reserved`, `{3}` for
`formed`). -/
theorem vo31StatusTranslation_eq_singleton {ROUTES : Type u} {BLOCKS : Type v}
    {s : Train1State ROUTES BLOCKS} {rs : ROUTES → RoutesStatus}
    (hglue : TrainRoutesGluing s rs) (r : ROUTES) :
    vo31StatusTranslation s.resrt s.frm r = {statusCode (rs r)} := by
  ext k
  simp only [vo31StatusTranslation, Set.mem_ofPred_eq, sdiff_compl_singleton_eq_singleton_iff,
    Set.mem_singleton_iff]
  cases hrs : rs r with
  | free =>
    have h1 : r ∉ s.resrt ∪ s.frm := hglue.glue1 r hrs
    have h2 : r ∉ s.resrt \ s.frm := fun h ↦ h1 (Or.inl h.1)
    have h3 : r ∉ s.frm := fun h ↦ h1 (Or.inr h)
    simp [statusCode, h1, h2, h3]
  | reserved =>
    have h2 : r ∈ s.resrt \ s.frm := (hglue.glue2 r).mp hrs
    simp [statusCode, h2.1, h2.2]
  | formed =>
    have h3 : r ∈ s.frm := (hglue.glue3 r).mp hrs
    simp [statusCode, h3]

/-- **VO3.1 State-Space Projection Theorem on `train_1`** (`main.tex:878-905`):
Transferring VO3 from `train_routes` via `vo_projection_transfer_of_abstraction`, every reachable
transition of `train_1` either preserves `vo31StatusTranslation s.resrt s.frm r` (dotted
stuttering edge, `main.tex:902-904`) or advances strictly along `{1} → {2} → {3} → {1}`. -/
theorem train1_vo31_req3_projection {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (r : ROUTES) :
    SatisfiesVO (train1Machine ctx)
      {stateProjectionTask (fun s ↦ vo31StatusTranslation s.resrt s.frm r) Vo31CodeStep} := by
  have hvo_abs := vo_projection_transfer_of_abstraction
    (trainRoutes_abstracts_train1 ctx) (fun rs ↦ rs r) RouteStatusStep
    (trainRoutes_satisfies_vo3 ROUTES r)
  rw [satisfiesVO_iff] at hvo_abs ⊢
  intro vt hvt
  have hEq : vt = stateProjectionTask
      (fun s ↦ vo31StatusTranslation s.resrt s.frm r) Vo31CodeStep :=
    Set.mem_singleton_iff.mp hvt
  subst hEq
  rw [stateProjectionTask_iff]
  intro s e s' hs htr
  have hraw := (stateProjectionTask_iff _ _ _).mp
    (hvo_abs _ (Set.mem_singleton _)) s e s' hs htr
  have htr_s : vo31StatusTranslation s.resrt s.frm r = {statusCode (gluedStatus s r)} :=
    vo31StatusTranslation_eq_singleton ((trainRoutesGluing_iff_eq_gluedStatus s _).mpr rfl) r
  have htr_s' : vo31StatusTranslation s'.resrt s'.frm r = {statusCode (gluedStatus s' r)} :=
    vo31StatusTranslation_eq_singleton ((trainRoutesGluing_iff_eq_gluedStatus s' _).mpr rfl) r
  rw [htr_s, htr_s']
  rcases hraw with hstut | hstep
  · exact Or.inl (congrArg (fun x ↦ {statusCode x}) hstut)
  · rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [Function.comp] at h1 h2
      exact Or.inr (Or.inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩)
    · dsimp only [Function.comp] at h1 h2
      exact Or.inr (Or.inr (Or.inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩))
    · dsimp only [Function.comp] at h1 h2
      exact Or.inr (Or.inr (Or.inr ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩))

/-- Concrete VO3.1 theorem for Route 8 on `train_1_beebook` (Fig. 12–13, `main.tex:871-912`). -/
theorem train1Beebook_vo31_R8_projection :
    SatisfiesVO train1BeebookMachine
      {stateProjectionTask (fun s ↦ vo31StatusTranslation s.resrt s.frm .R8) Vo31CodeStep} :=
  train1_vo31_req3_projection beebookCtx .R8

/-- Concrete stuttering ("dotted line") witness on `train_1_beebook` for Route 8
(`main.tex:902-904`): after `route_reservation R8`, executing `point_positionning R8` is a real
reachable transition whose VO3.1 status projection stays `{2}` (`reserved`). -/
theorem train1Beebook_R8_dotted_stuttering_witness :
    ∃ s₁ s₂, train1BeebookMachine.Reachable s₁ ∧
      train1BeebookMachine.lts.Tr s₁ (.pointPositionning .R8) s₂ ∧
      vo31StatusTranslation s₁.resrt s₁.frm .R8 = {2} ∧
      vo31StatusTranslation s₂.resrt s₂.frm .R8 = {2} := by
  classical
  let s₀ := train1InitState BeebookRoute BeebookBlock
  let s₁ : Train1State BeebookRoute BeebookBlock := {
    s₀ with
    resrt := {.R8}
    resbl := beebookCtx.routeBlocks .R8
    rsrtbl := fun b ↦ if (b, .R8) ∈ beebookCtx.rtbl then some .R8 else none
  }
  have htr₁ : Train1Tr beebookCtx s₀ (.routeReservation .R8) s₁ :=
    Train1Tr.routeReservation (by simp [s₀])
      (fun _ _ ↦ by simp [s₀]) (by simp [s₁, s₀])
      (by simp [s₁, s₀]) (fun b h ↦ by simp [s₁, h])
      (fun b h ↦ by simp [s₁, s₀, h]) rfl rfl rfl rfl
  let s₂ : Train1State BeebookRoute BeebookBlock := {
    s₁ with
    trk := fun b ↦ if (b, .R8) ∈ beebookCtx.rtbl then beebookCtx.nxt .R8 b else none
  }
  have htr₂ : Train1Tr beebookCtx s₁ (.pointPositionning .R8) s₂ := by
    refine Train1Tr.pointPositionning
      ⟨Set.mem_singleton BeebookRoute.R8, by simp [s₁, s₀]⟩
      rfl rfl rfl rfl ?_ rfl rfl
    intro b c
    simp only [s₂, s₁, s₀, train1InitState_trk]
    by_cases h : (b, .R8) ∈ beebookCtx.rtbl <;> simp [h]
  have hreach₁ : train1BeebookMachine.Reachable s₁ :=
    EventBMachine.Reachable.step train1BeebookMachine
      (train1BeebookMachine.reachable_of_init ((train1Machine_init beebookCtx s₀).mpr rfl))
      ((train1Machine_tr beebookCtx s₀ s₁ _).mpr htr₁)
  have hval₁ : vo31StatusTranslation s₁.resrt s₁.frm .R8 = {2} := by
    have hgl := vo31StatusTranslation_eq_singleton
      ((trainRoutesGluing_iff_eq_gluedStatus s₁ _).mpr rfl) .R8
    rw [hgl]
    simp [gluedStatus, statusCode, s₁, s₀]
  exact ⟨s₁, s₂, hreach₁, (train1Machine_tr beebookCtx s₁ s₂ _).mpr htr₂, hval₁, hval₁⟩

/-! ### Formalization Note Witness (Listing 7 Omitted Invariants) & Joint Non-Vacuity -/

/-- **Formalization Note Witness for Listing 7** (`main.tex:795-833`):
Listing 7 prints invariants `@inv1.1`–`@inv2.2` and `@glue1`–`@glue3` while eliding remaining
invariants and events with `...` (`main.tex:805, 814, 843-847`). Using *only* the six printed
invariants `@inv1.1`–`@inv2.2` and `@glue1`–`@glue3` (without `inv2_3`), there exists a state
on `beebookCtx` where `route_freeing R1` is enabled in `train_1_merged` (`R1 ∈ resrt \ ran(rsrtbl)`)
while `rs(R1) = reserved ≠ formed`, so `train_routes.route_freeing R1` is disabled. This proves
that the omitted `inv2_3` (`rtbl ▷ (resrt \ frm) ⊆ rsrtbl`) is mathematically essential. -/
theorem listing7_printed_invariants_insufficient_for_route_freeing :
    ∃ (s : Train1State BeebookRoute BeebookBlock) (rs : BeebookRoute → RoutesStatus),
      Train0Inv beebookCtx s.toTrain0 ∧
      (∀ b₁ b₂ c, s.trk b₁ = some c → s.trk b₂ = some c → b₁ = b₂) ∧
      s.frm ⊆ s.resrt ∧
      TrainRoutesGluing s rs ∧
      (.R1 ∈ s.resrt ∧ ∀ b, s.rsrtbl b ≠ some .R1) ∧
      rs .R1 ≠ .formed := by
  let s : Train1State BeebookRoute BeebookBlock := {
    resrt := {.R1}
    resbl := ∅
    rsrtbl := fun _ ↦ none
    occ := ∅
    trk := fun _ ↦ none
    frm := ∅
    lbt := ∅
  }
  let rs : BeebookRoute → RoutesStatus := fun r ↦ if r = .R1 then .reserved else .free
  refine ⟨s, rs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact {
      inv1_3_dom := fun _ ↦ by simp [s]
      inv1_3_ran := fun _ _ h ↦ by simp [s] at h
      inv1_5 := fun _ _ h ↦ by simp [s] at h
      inv1_6 := fun _ h ↦ h
      inv1_7 := fun _ _ _ h ↦ by simp [s] at h
    }
  · intro _ _ _ h; simp [s] at h
  · intro _ h; exact False.elim h
  · refine ⟨?_, ?_, ?_⟩
    · intro r hfree hmem
      simp only [s, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hmem
      subst hmem
      simp [rs] at hfree
    · intro r
      by_cases h : r = .R1 <;> simp [rs, s, h]
    · intro r
      by_cases h : r = .R1 <;> simp [rs, s, h]
  · exact ⟨Set.mem_singleton BeebookRoute.R1, fun _ ↦ by simp [s]⟩
  · simp [rs]

/-- **Joint Non-Vacuity Theorem**:
All core components of the formalization (`TrainCtx0`, classical refinement `train_0 ⊑ train_1`,
instantiation `train_1_beebook`, VO1/VO1.1 trace refinement, VO2 concurrent full-route occupancy,
alternate view abstraction `train_routes` via `train_1_flatten`, VO3, and VO3.1 projection
translation) are simultaneously inhabited on the non-degenerate 14-block, 10-route Beebook railway
interlocking model. -/
theorem nonvacuity_complete_interlocking_system :
    EventBRefines train0BeebookMachine train1BeebookMachine
      train1ToTrain0Event (fun c a ↦ a = c.toTrain0) ∧
    AlternateViewAbstraction train1BeebookMachine (trainRoutesMachine BeebookRoute)
      train1ToRoutesEvent (fun s rs ↦ rs = gluedStatus s) ∧
    traceReplayTask (req1Train1Trace .R1 (beebookPath .R1))
      (fun s ↦ .R1 ∉ s.resrt) train1BeebookMachine ∧
    traceReplayTask
      (occupyRouteTrace .R2 (beebookPath .R2) ++ occupyRouteTrace .R5 (beebookPath .R5))
      (fun s ↦ .R2 ∈ s.frm ∧ .R5 ∈ s.frm ∧
        beebookCtx.routeBlocks .R2 ∪ beebookCtx.routeBlocks .R5 ⊆ s.occ)
      train1BeebookMachine ∧
    SatisfiesVO (trainRoutesMachine BeebookRoute)
      {stateProjectionTask (fun rs ↦ rs .R8) RouteStatusStep} ∧
    SatisfiesVO train1BeebookMachine
      {stateProjectionTask (fun s ↦ vo31StatusTranslation s.resrt s.frm .R8) Vo31CodeStep} :=
  ⟨train1Beebook_refines_train0Beebook,
   trainRoutes_abstracts_train1Beebook,
   vo1_beebook_R1.1,
   vo2_beebook_R2_R5.1,
   trainRoutes_satisfies_vo3 BeebookRoute .R8,
   train1Beebook_vo31_R8_projection⟩

end Papers.arxiv_2205_08988
