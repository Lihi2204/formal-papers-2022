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

public import Papers.arxiv_2205_08988.Refinement
public import Papers.arxiv_2205_08988.TrainContext

import Mathlib.Data.Set.Insert

/-!
# Railway Interlocking Machines (`train_0`, `train_1`, `train_1_beebook`) and Refinement

This module formalizes the classical railway interlocking refinement chain `train_0 ⊑ train_1`
and its instantiation `train_1_beebook` (Listing 1, `main.tex:559-574`) from Sections 5.1–5.2
of `arXiv:2205.08988`, including:

- Classical Event-B refinement `train_0 ⊑ train_1` with `skip`-inserted events
  `point_positionning` and `route_formation` and split events `BACK_MOVE_1` / `BACK_MOVE_2`
  refining `BACK_MOVE` (`main.tex:502-505`).
- The key unformed-route invariant proving `r ∈ resrt \ ran(rsrtbl) → r ∈ frm` for `route_freeing`
  refinement into `train_routes` (`main.tex:827-833`).

## Main definitions

- `Train0State`, `Train0Event`, `Train0Inv`, `Train0Tr`, `train0Machine`: abstract interlocking
  machine `train_0` (`main.tex:446`).
- `Train1State`, `Train1Event`, `Train1Inv`, `Train1Tr`, `train1Machine`: refined interlocking
  machine `train_1` (`main.tex:447, 562-573, 793-848`).
- `train1ToTrain0Event`: event refinement map sending `point_positionning` and `route_formation`
  to `skip`, and `backMove1` / `backMove2` to `backMove`.
- `train0BeebookMachine`, `train1BeebookMachine`: instantiations on `train_ctx0_beebook`
  (Listing 1, `main.tex:559-574`).

## Main results

- `train1_refines_train0`, `train1Beebook_refines_train0Beebook`: Event-B refinement theorems.
- `train1_route_freeing_implies_formed`: reachable invariant ensuring freed routes are formed.
-/

public section

namespace Papers.arxiv_2205_08988

open Cslib

universe u v

/-! ### Abstract Interlocking Machine `train_0` (`main.tex:446`) -/

/-- State of the abstract interlocking machine `train_0` (`main.tex:446, 794-799`). -/
@[ext]
structure Train0State (ROUTES : Type u) (BLOCKS : Type v) where
  /-- Reserved routes (`resrt ⊆ ROUTES`). -/
  resrt : Set ROUTES
  /-- Reserved blocks (`resbl ⊆ BLOCKS`). -/
  resbl : Set BLOCKS
  /-- Partial map from reserved blocks to their reserving route (`rsrtbl ∈ resbl → resrt`). -/
  rsrtbl : BLOCKS → Option ROUTES
  /-- Occupied blocks (`OCC ⊆ resbl`). -/
  occ : Set BLOCKS

/-- Initial state of `train_0` (`INITIALISATION`, `main.tex:807-814`). -/
@[expose] def train0InitState (ROUTES : Type u) (BLOCKS : Type v) : Train0State ROUTES BLOCKS where
  resrt := ∅
  resbl := ∅
  rsrtbl := fun _ ↦ none
  occ := ∅

/-- Events of `train_0` (`main.tex:446, 505`). -/
inductive Train0Event (ROUTES : Type u) (BLOCKS : Type v) : Type (max u v) where
  /-- Reserve a route `r`. -/
  | routeReservation (r : ROUTES)
  /-- Free a route `r` once none of its blocks remain reserved. -/
  | routeFreeing (r : ROUTES)
  /-- A train enters route `r` at its first block `fst(r)`. -/
  | frontMove1 (r : ROUTES)
  /-- A train front advances from block `b` to its route successor `c = nxt(r)(b)`. -/
  | frontMove2 (b c : BLOCKS)
  /-- A train rear vacates and frees block `b` (`BACK_MOVE`, `main.tex:505`). -/
  | backMove (b : BLOCKS)
  deriving DecidableEq, Repr

/-- Inductive invariants of `train_0` (`@inv1.1`–`@inv1.5` in `main.tex:796-799` plus occupancy
and route-suffix closure). -/
structure Train0Inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s : Train0State ROUTES BLOCKS) : Prop where
  /-- `@inv1.3` (domain): `dom(rsrtbl) = resbl`. -/
  inv1_3_dom : ∀ b, (s.rsrtbl b).isSome ↔ b ∈ s.resbl
  /-- `@inv1.3` (range): `ran(rsrtbl) ⊆ resrt`. -/
  inv1_3_ran : ∀ b r, s.rsrtbl b = some r → r ∈ s.resrt
  /-- `@inv1.5`: `rsrtbl ⊆ rtbl`. -/
  inv1_5 : ∀ b r, s.rsrtbl b = some r → (b, r) ∈ ctx.rtbl
  /-- Occupancy invariant: every occupied block is reserved (`OCC ⊆ resbl`). -/
  inv1_6 : s.occ ⊆ s.resbl
  /-- Suffix closure: if block `b` is still reserved for `r`, so is its successor `nxt(r)(b)`. -/
  inv1_7 : ∀ r b c, s.rsrtbl b = some r → ctx.nxt r b = some c → s.rsrtbl c = some r

/-- Single-step transition relation of `train_0`. -/
inductive Train0Tr {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    Train0State ROUTES BLOCKS → Train0Event ROUTES BLOCKS → Train0State ROUTES BLOCKS → Prop where
  | routeReservation {s s' : Train0State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∉ s.resrt)
      (hdisj : ∀ b, (b, r) ∈ ctx.rtbl → b ∉ s.resbl)
      (hresrt : s'.resrt = s.resrt ∪ {r})
      (hresbl : s'.resbl = s.resbl ∪ ctx.routeBlocks r)
      (hrsrtbl_on : ∀ b, (b, r) ∈ ctx.rtbl → s'.rsrtbl b = some r)
      (hrsrtbl_off : ∀ b, (b, r) ∉ ctx.rtbl → s'.rsrtbl b = s.rsrtbl b)
      (hocc : s'.occ = s.occ) :
      Train0Tr ctx s (.routeReservation r) s'
  | routeFreeing {s s' : Train0State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∈ s.resrt)
      (hfree : ∀ b, s.rsrtbl b ≠ some r)
      (hresrt : s'.resrt = s.resrt \ {r})
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ) :
      Train0Tr ctx s (.routeFreeing r) s'
  | frontMove1 {s s' : Train0State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∈ s.resrt)
      (hblk : s.rsrtbl (ctx.fst r) = some r)
      (hnocc : ctx.fst r ∉ s.occ)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ ∪ {ctx.fst r}) :
      Train0Tr ctx s (.frontMove1 r) s'
  | frontMove2 {s s' : Train0State ROUTES BLOCKS} {r : ROUTES} {b c : BLOCKS}
      (hb : b ∈ s.occ)
      (hblk : s.rsrtbl b = some r)
      (hnxt : ctx.nxt r b = some c)
      (hnocc : c ∉ s.occ)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ ∪ {c}) :
      Train0Tr ctx s (.frontMove2 b c) s'
  | backMove {s s' : Train0State ROUTES BLOCKS} {r : ROUTES} {b : BLOCKS}
      (hb : b ∈ s.occ)
      (hblk : s.rsrtbl b = some r)
      (hrear : ∀ a, s.rsrtbl a = some r → ctx.nxt r a ≠ some b)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl \ {b})
      (hrsrtbl_b : s'.rsrtbl b = none)
      (hrsrtbl_other : ∀ x, x ≠ b → s'.rsrtbl x = s.rsrtbl x)
      (hocc : s'.occ = s.occ \ {b}) :
      Train0Tr ctx s (.backMove b) s'

private theorem train0InitState_inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    Train0Inv ctx (train0InitState ROUTES BLOCKS) where
  inv1_3_dom b := by simp [train0InitState]
  inv1_3_ran b r h := by simp [train0InitState] at h
  inv1_5 b r h := by simp [train0InitState] at h
  inv1_6 b h := h
  inv1_7 r b c h := by simp [train0InitState] at h

private theorem train0Tr_inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    ({ Tr := Train0Tr ctx } : LTS _ _).TrInv (Train0Inv ctx) := by
  intro s e s' htr hinv
  cases htr with
  | routeReservation _hr hdisj hresrt hresbl hrs_on hrs_off hocc =>
    rename_i r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b
      by_cases hbr : (b, r) ∈ ctx.rtbl
      · simp [hrs_on b hbr, hresbl, hbr]
      · simp [hrs_off b hbr, hresbl, hbr, hinv.inv1_3_dom b]
    · intro b r' hmap
      by_cases hbr : (b, r) ∈ ctx.rtbl
      · rw [hrs_on b hbr] at hmap
        cases hmap
        rw [hresrt]
        exact Or.inr rfl
      · rw [hrs_off b hbr] at hmap
        rw [hresrt]
        exact Or.inl (hinv.inv1_3_ran b r' hmap)
    · intro b r' hmap
      by_cases hbr : (b, r) ∈ ctx.rtbl
      · rw [hrs_on b hbr] at hmap
        cases hmap
        exact hbr
      · rw [hrs_off b hbr] at hmap
        exact hinv.inv1_5 b r' hmap
    · intro b hb
      rw [hocc] at hb
      rw [hresbl]
      exact Or.inl (hinv.inv1_6 hb)
    · intro r' b c hmap hnxt
      by_cases hbr : (b, r) ∈ ctx.rtbl
      · rw [hrs_on b hbr] at hmap
        cases hmap
        exact hrs_on c (ctx.axm9_ran r b c hnxt).1
      · rw [hrs_off b hbr] at hmap
        have hsc : s.rsrtbl c = some r' := hinv.inv1_7 r' b c hmap hnxt
        have hcres : c ∈ s.resbl := (hinv.inv1_3_dom c).mp (by simp [hsc])
        have hncr : (c, r) ∉ ctx.rtbl := fun hcr ↦ hdisj c hcr hcres
        rw [hrs_off c hncr, hsc]
  | routeFreeing _hr hfree hresrt hresbl hrsrtbl hocc =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b
      rw [hrsrtbl, hresbl]
      exact hinv.inv1_3_dom b
    · intro b r' hmap
      rw [hrsrtbl] at hmap
      rw [hresrt]
      exact ⟨hinv.inv1_3_ran b r' hmap, fun heq ↦ hfree b (heq ▸ hmap)⟩
    · intro b r' hmap
      rw [hrsrtbl] at hmap
      exact hinv.inv1_5 b r' hmap
    · rw [hocc, hresbl]
      exact hinv.inv1_6
    · intro r' b c hmap hnxt
      rw [hrsrtbl] at hmap ⊢
      exact hinv.inv1_7 r' b c hmap hnxt
  | frontMove1 _hr hblk _hnocc hresrt hresbl hrsrtbl hocc =>
    rename_i r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b; rw [hrsrtbl, hresbl]; exact hinv.inv1_3_dom b
    · intro b r' hmap; rw [hrsrtbl] at hmap; rw [hresrt]; exact hinv.inv1_3_ran b r' hmap
    · intro b r' hmap; rw [hrsrtbl] at hmap; exact hinv.inv1_5 b r' hmap
    · intro b hb
      rw [hocc] at hb
      rw [hresbl]
      rcases hb with hb | rfl
      · exact hinv.inv1_6 hb
      · exact (hinv.inv1_3_dom (ctx.fst r)).mp (by simp [hblk])
    · intro r' b c hmap hnxt; rw [hrsrtbl] at hmap ⊢; exact hinv.inv1_7 r' b c hmap hnxt
  | frontMove2 _hb hblk hnxt _hnocc hresrt hresbl hrsrtbl hocc =>
    rename_i r b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x; rw [hrsrtbl, hresbl]; exact hinv.inv1_3_dom x
    · intro x r' hmap; rw [hrsrtbl] at hmap; rw [hresrt]; exact hinv.inv1_3_ran x r' hmap
    · intro x r' hmap; rw [hrsrtbl] at hmap; exact hinv.inv1_5 x r' hmap
    · intro x hx
      rw [hocc] at hx
      rw [hresbl]
      rcases hx with hx | rfl
      · exact hinv.inv1_6 hx
      · exact (hinv.inv1_3_dom x).mp (by simp [hinv.inv1_7 r b x hblk hnxt])
    · intro r' x y hmap hnxt'; rw [hrsrtbl] at hmap ⊢; exact hinv.inv1_7 r' x y hmap hnxt'
  | backMove _hb hblk hrear hresrt hresbl hrs_b hrs_other hocc =>
    rename_i r b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hxb : x = b
      · subst hxb; simp [hrs_b, hresbl]
      · simp [hrs_other x hxb, hresbl, hxb, hinv.inv1_3_dom x]
    · intro x r' hmap
      by_cases hxb : x = b
      · subst hxb; simp [hrs_b] at hmap
      · rw [hrs_other x hxb] at hmap; rw [hresrt]; exact hinv.inv1_3_ran x r' hmap
    · intro x r' hmap
      by_cases hxb : x = b
      · subst hxb; simp [hrs_b] at hmap
      · rw [hrs_other x hxb] at hmap; exact hinv.inv1_5 x r' hmap
    · intro x hx
      rw [hocc] at hx
      rw [hresbl]
      exact ⟨hinv.inv1_6 hx.1, hx.2⟩
    · intro r' x y hmap hnxt
      have hxb : x ≠ b := fun h ↦ by subst h; simp [hrs_b] at hmap
      rw [hrs_other x hxb] at hmap
      have hsy : s.rsrtbl y = some r' := hinv.inv1_7 r' x y hmap hnxt
      have hyb : y ≠ b := by
        rintro rfl
        have hrEq : r' = r := Option.some.inj (hsy.symm.trans hblk)
        subst hrEq
        exact hrear x hmap hnxt
      rw [hrs_other y hyb, hsy]

/-- The abstract railway interlocking Event-B machine `train_0` (`main.tex:446`). -/
def train0Machine {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    EventBMachine (Train0State ROUTES BLOCKS) (Train0Event ROUTES BLOCKS) where
  lts := { Tr := Train0Tr ctx }
  init := {train0InitState ROUTES BLOCKS}
  inv := {s | Train0Inv ctx s}
  init_inv _ hs := hs ▸ train0InitState_inv ctx
  tr_inv := train0Tr_inv ctx

@[simp] theorem train0Machine_init {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s : Train0State ROUTES BLOCKS) :
    s ∈ (train0Machine ctx).init ↔ s = train0InitState ROUTES BLOCKS :=
  Iff.rfl

@[simp] theorem train0Machine_inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s : Train0State ROUTES BLOCKS) :
    s ∈ (train0Machine ctx).inv ↔ Train0Inv ctx s :=
  Iff.rfl

@[simp] theorem train0Machine_tr {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s s' : Train0State ROUTES BLOCKS)
    (e : Train0Event ROUTES BLOCKS) :
    (train0Machine ctx).lts.Tr s e s' ↔ Train0Tr ctx s e s' :=
  Iff.rfl

/-! ### Refined Interlocking Machine `train_1` (Listing 1 & 7, `main.tex:559-574, 793-848`) -/

/-- State of the refined interlocking machine `train_1` carrying all seven variables
`resrt`, `resbl`, `rsrtbl`, `OCC`, `TRK`, `frm`, `LBT` (`main.tex:562, 794`). -/
@[ext]
structure Train1State (ROUTES : Type u) (BLOCKS : Type v) where
  /-- Reserved routes (`resrt ⊆ ROUTES`). -/
  resrt : Set ROUTES
  /-- Reserved blocks (`resbl ⊆ BLOCKS`). -/
  resbl : Set BLOCKS
  /-- Map from reserved blocks to their reserving route (`rsrtbl ∈ resbl → resrt`). -/
  rsrtbl : BLOCKS → Option ROUTES
  /-- Occupied blocks (`OCC ⊆ resbl`). -/
  occ : Set BLOCKS
  /-- Positioned track switches (`TRK ∈ BLOCKS ⤔ BLOCKS`). -/
  trk : BLOCKS → Option BLOCKS
  /-- Formed routes (`frm ⊆ resrt`). -/
  frm : Set ROUTES
  /-- Rear/last blocks of trains (`LBT ⊆ OCC`). -/
  lbt : Set BLOCKS

/-- State projection from `train_1` to `train_0` (forgetting `TRK`, `frm`, `LBT`). -/
@[expose] def Train1State.toTrain0 {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) : Train0State ROUTES BLOCKS where
  resrt := s.resrt
  resbl := s.resbl
  rsrtbl := s.rsrtbl
  occ := s.occ

@[simp] theorem Train1State.toTrain0_resrt {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) : s.toTrain0.resrt = s.resrt := rfl

@[simp] theorem Train1State.toTrain0_resbl {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) : s.toTrain0.resbl = s.resbl := rfl

@[simp] theorem Train1State.toTrain0_rsrtbl {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) : s.toTrain0.rsrtbl = s.rsrtbl := rfl

@[simp] theorem Train1State.toTrain0_occ {ROUTES : Type u} {BLOCKS : Type v}
    (s : Train1State ROUTES BLOCKS) : s.toTrain0.occ = s.occ := rfl

/-- Initial state of `train_1` (`INITIALISATION`, `main.tex:807-815`). -/
@[expose] def train1InitState (ROUTES : Type u) (BLOCKS : Type v) : Train1State ROUTES BLOCKS where
  resrt := ∅
  resbl := ∅
  rsrtbl := fun _ ↦ none
  occ := ∅
  trk := fun _ ↦ none
  frm := ∅
  lbt := ∅

@[simp] theorem train1InitState_resrt (ROUTES : Type u) (BLOCKS : Type v) :
    (train1InitState ROUTES BLOCKS).resrt = ∅ := rfl

@[simp] theorem train1InitState_resbl (ROUTES : Type u) (BLOCKS : Type v) :
    (train1InitState ROUTES BLOCKS).resbl = ∅ := rfl

@[simp] theorem train1InitState_rsrtbl (ROUTES : Type u) (BLOCKS : Type v) (b : BLOCKS) :
    (train1InitState ROUTES BLOCKS).rsrtbl b = none := rfl

@[simp] theorem train1InitState_occ (ROUTES : Type u) (BLOCKS : Type v) :
    (train1InitState ROUTES BLOCKS).occ = ∅ := rfl

@[simp] theorem train1InitState_trk (ROUTES : Type u) (BLOCKS : Type v) (b : BLOCKS) :
    (train1InitState ROUTES BLOCKS).trk b = none := rfl

@[simp] theorem train1InitState_frm (ROUTES : Type u) (BLOCKS : Type v) :
    (train1InitState ROUTES BLOCKS).frm = ∅ := rfl

@[simp] theorem train1InitState_lbt (ROUTES : Type u) (BLOCKS : Type v) :
    (train1InitState ROUTES BLOCKS).lbt = ∅ := rfl

/-- Events of `train_1` and `train_1_beebook` (Listing 1 `main.tex:564-572`,
Listing 7 `main.tex:807-848`). -/
inductive Train1Event (ROUTES : Type u) (BLOCKS : Type v) : Type (max u v) where
  /-- `route_reservation` refines `train_0.route_reservation`. -/
  | routeReservation (r : ROUTES)
  /-- `route_freeing` refines `train_0.route_freeing`. -/
  | routeFreeing (r : ROUTES)
  /-- `FRONT_MOVE_1` refines `train_0.FRONT_MOVE_1`. -/
  | frontMove1 (r : ROUTES)
  /-- `FRONT_MOVE_2` refines `train_0.FRONT_MOVE_2`. -/
  | frontMove2 (b c : BLOCKS)
  /-- `BACK_MOVE_1` refines `train_0.BACK_MOVE` (train rear advances to next occupied block). -/
  | backMove1 (b : BLOCKS)
  /-- `BACK_MOVE_2` refines `train_0.BACK_MOVE` (train exits route at last block). -/
  | backMove2 (b : BLOCKS)
  /-- `point_positionning` (newly introduced concrete event, `skip` in `train_0`). -/
  | pointPositionning (r : ROUTES)
  /-- `route_formation` (newly introduced concrete event, `skip` in `train_0`). -/
  | routeFormation (r : ROUTES)
  deriving DecidableEq, Repr

/-- Event refinement map from `train_1` to `train_0` (`main.tex:502-505`):
`point_positionning` and `route_formation` map to `skip`, while `BACK_MOVE_1` and `BACK_MOVE_2`
both refine `BACK_MOVE`. -/
@[expose] def train1ToTrain0Event {ROUTES : Type u} {BLOCKS : Type v} :
    Train1Event ROUTES BLOCKS → EventLabel (Train0Event ROUTES BLOCKS)
  | .routeReservation r => .event (.routeReservation r)
  | .routeFreeing r => .event (.routeFreeing r)
  | .frontMove1 r => .event (.frontMove1 r)
  | .frontMove2 b c => .event (.frontMove2 b c)
  | .backMove1 b => .event (.backMove b)
  | .backMove2 b => .event (.backMove b)
  | .pointPositionning _ => .skip
  | .routeFormation _ => .skip

@[simp] theorem train1ToTrain0Event_routeReservation {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) :
    train1ToTrain0Event (BLOCKS := BLOCKS) (.routeReservation r) =
      .event (.routeReservation r) := rfl

@[simp] theorem train1ToTrain0Event_routeFreeing {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) :
    train1ToTrain0Event (BLOCKS := BLOCKS) (.routeFreeing r) =
      .event (.routeFreeing r) := rfl

@[simp] theorem train1ToTrain0Event_frontMove1 {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) :
    train1ToTrain0Event (BLOCKS := BLOCKS) (.frontMove1 r) =
      .event (.frontMove1 r) := rfl

@[simp] theorem train1ToTrain0Event_frontMove2 {ROUTES : Type u} {BLOCKS : Type v}
    (b c : BLOCKS) :
    train1ToTrain0Event (ROUTES := ROUTES) (.frontMove2 b c) =
      .event (.frontMove2 b c) := rfl

@[simp] theorem train1ToTrain0Event_backMove1 {ROUTES : Type u} {BLOCKS : Type v}
    (b : BLOCKS) :
    train1ToTrain0Event (ROUTES := ROUTES) (.backMove1 b) =
      .event (.backMove b) := rfl

@[simp] theorem train1ToTrain0Event_backMove2 {ROUTES : Type u} {BLOCKS : Type v}
    (b : BLOCKS) :
    train1ToTrain0Event (ROUTES := ROUTES) (.backMove2 b) =
      .event (.backMove b) := rfl

@[simp] theorem train1ToTrain0Event_pointPositionning {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) :
    train1ToTrain0Event (BLOCKS := BLOCKS) (.pointPositionning r) = .skip := rfl

@[simp] theorem train1ToTrain0Event_routeFormation {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) :
    train1ToTrain0Event (BLOCKS := BLOCKS) (.routeFormation r) = .skip := rfl

/-- Inductive invariants of `train_1` combining `Train0Inv` (`@inv1.1`–`@inv1.5`) with
`@inv2.1` (`TRK ∈ BLOCKS ⤔ BLOCKS`), `@inv2.2` (`frm ⊆ resrt`), and the unformed/formed track
invariants of Abrial's `train_1` (`main.tex:795-805`). -/
structure Train1Inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s : Train1State ROUTES BLOCKS) : Prop where
  /-- Abstract `train_0` invariants `@inv1.1`–`@inv1.7`. -/
  toTrain0_inv : Train0Inv ctx s.toTrain0
  /-- `@inv2.1`: `TRK ∈ BLOCKS ⤔ BLOCKS` is a partial injection. -/
  inv2_1 : ∀ b₁ b₂ c, s.trk b₁ = some c → s.trk b₂ = some c → b₁ = b₂
  /-- `@inv2.2`: `frm ⊆ resrt`. -/
  inv2_2 : s.frm ⊆ s.resrt
  /-- Unformed reserved routes still have all blocks reserved (`rtbl ▷ (resrt\frm) ⊆ rsrtbl`). -/
  inv2_3 : ∀ r, r ∈ s.resrt \ s.frm → ∀ b, (b, r) ∈ ctx.rtbl → s.rsrtbl b = some r
  /-- Unformed reserved routes have no occupied blocks. -/
  inv2_4 : ∀ r, r ∈ s.resrt \ s.frm → ∀ b, (b, r) ∈ ctx.rtbl → b ∉ s.occ
  /-- Formed routes agree with `TRK` on all their still-reserved blocks. -/
  inv2_5 : ∀ r, r ∈ s.frm → ∀ b, s.rsrtbl b = some r → s.trk b = ctx.nxt r b
  /-- Last-block-of-train invariant: `LBT ⊆ OCC`. -/
  inv2_6 : s.lbt ⊆ s.occ

/-- **Key Invariant Lemma for `route_freeing` Refinement** (`main.tex:827-833`):
Under `Train1Inv` and `@axm3` (`ran(rtbl) = ROUTES`), any reserved route with no remaining
reserved blocks (`r ∈ resrt \ ran(rsrtbl)`) is necessarily formed (`r ∈ frm`). -/
theorem train1_route_freeing_implies_formed {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {s : Train1State ROUTES BLOCKS} {r : ROUTES}
    (hinv : Train1Inv ctx s) (hres : r ∈ s.resrt) (hfree : ∀ b, s.rsrtbl b ≠ some r) :
    r ∈ s.frm := by
  by_contra hnfrm
  obtain ⟨b, hb⟩ := ctx.axm3 r
  exact hfree b (hinv.inv2_3 r ⟨hres, hnfrm⟩ b hb)

/-- Single-step transition relation of `train_1` (Listings 1 & 7, `main.tex:564-572, 817-848`). -/
inductive Train1Tr {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    Train1State ROUTES BLOCKS → Train1Event ROUTES BLOCKS → Train1State ROUTES BLOCKS → Prop where
  | routeReservation {s s' : Train1State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∉ s.resrt)
      (hdisj : ∀ b, (b, r) ∈ ctx.rtbl → b ∉ s.resbl)
      (hresrt : s'.resrt = s.resrt ∪ {r})
      (hresbl : s'.resbl = s.resbl ∪ ctx.routeBlocks r)
      (hrsrtbl_on : ∀ b, (b, r) ∈ ctx.rtbl → s'.rsrtbl b = some r)
      (hrsrtbl_off : ∀ b, (b, r) ∉ ctx.rtbl → s'.rsrtbl b = s.rsrtbl b)
      (hocc : s'.occ = s.occ)
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm)
      (hlbt : s'.lbt = s.lbt) :
      Train1Tr ctx s (.routeReservation r) s'
  | pointPositionning {s s' : Train1State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∈ s.resrt \ s.frm)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ)
      (htrk : ∀ b c, s'.trk b = some c ↔
        ((b, r) ∈ ctx.rtbl ∧ ctx.nxt r b = some c) ∨
        ((b, r) ∉ ctx.rtbl ∧ (c, r) ∉ ctx.rtbl ∧ s.trk b = some c))
      (hfrm : s'.frm = s.frm)
      (hlbt : s'.lbt = s.lbt) :
      Train1Tr ctx s (.pointPositionning r) s'
  | routeFormation {s s' : Train1State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∈ s.resrt \ s.frm)
      (htrk_eq : ∀ b, s.rsrtbl b = some r → s.trk b = ctx.nxt r b)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ)
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm ∪ {r})
      (hlbt : s'.lbt = s.lbt) :
      Train1Tr ctx s (.routeFormation r) s'
  | frontMove1 {s s' : Train1State ROUTES BLOCKS} {r : ROUTES}
      (hfrm_r : r ∈ s.frm)
      (hblk : s.rsrtbl (ctx.fst r) = some r)
      (hnocc : ctx.fst r ∉ s.occ)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ ∪ {ctx.fst r})
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm)
      (hlbt : s'.lbt = s.lbt ∪ {ctx.fst r}) :
      Train1Tr ctx s (.frontMove1 r) s'
  | frontMove2 {s s' : Train1State ROUTES BLOCKS} {b c : BLOCKS}
      (hb : b ∈ s.occ)
      (htrk_bc : s.trk b = some c)
      (hnocc : c ∉ s.occ)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ ∪ {c})
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm)
      (hlbt : s'.lbt = s.lbt) :
      Train1Tr ctx s (.frontMove2 b c) s'
  | backMove1 {s s' : Train1State ROUTES BLOCKS} {b c : BLOCKS}
      (hb : b ∈ s.lbt)
      (htrk_bc : s.trk b = some c)
      (hc_occ : c ∈ s.occ)
      (hrear : ∀ r a, s.rsrtbl b = some r → s.rsrtbl a = some r → ctx.nxt r a ≠ some b)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl \ {b})
      (hrsrtbl_b : s'.rsrtbl b = none)
      (hrsrtbl_other : ∀ x, x ≠ b → s'.rsrtbl x = s.rsrtbl x)
      (hocc : s'.occ = s.occ \ {b})
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm)
      (hlbt : s'.lbt = (s.lbt \ {b}) ∪ {c}) :
      Train1Tr ctx s (.backMove1 b) s'
  | backMove2 {s s' : Train1State ROUTES BLOCKS} {b : BLOCKS}
      (hb : b ∈ s.lbt)
      (htrk_none : s.trk b = none)
      (hrear : ∀ r a, s.rsrtbl b = some r → s.rsrtbl a = some r → ctx.nxt r a ≠ some b)
      (hresrt : s'.resrt = s.resrt)
      (hresbl : s'.resbl = s.resbl \ {b})
      (hrsrtbl_b : s'.rsrtbl b = none)
      (hrsrtbl_other : ∀ x, x ≠ b → s'.rsrtbl x = s.rsrtbl x)
      (hocc : s'.occ = s.occ \ {b})
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm)
      (hlbt : s'.lbt = s.lbt \ {b}) :
      Train1Tr ctx s (.backMove2 b) s'
  | routeFreeing {s s' : Train1State ROUTES BLOCKS} {r : ROUTES}
      (hr : r ∈ s.resrt)
      (hfree : ∀ b, s.rsrtbl b ≠ some r)
      (hresrt : s'.resrt = s.resrt \ {r})
      (hresbl : s'.resbl = s.resbl)
      (hrsrtbl : s'.rsrtbl = s.rsrtbl)
      (hocc : s'.occ = s.occ)
      (htrk : s'.trk = s.trk)
      (hfrm : s'.frm = s.frm \ {r})
      (hlbt : s'.lbt = s.lbt) :
      Train1Tr ctx s (.routeFreeing r) s'

private theorem train1InitState_inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    Train1Inv ctx (train1InitState ROUTES BLOCKS) where
  toTrain0_inv := train0InitState_inv ctx
  inv2_1 b₁ b₂ c h := by simp [train1InitState] at h
  inv2_2 r h := h
  inv2_3 r h := False.elim h.1
  inv2_4 r h := False.elim h.1
  inv2_5 r h := False.elim h
  inv2_6 b h := h

/-- Helper: every occupied block in a `Train1Inv`-satisfying state belongs to a formed route. -/
private theorem train1_occ_formed {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {s : Train1State ROUTES BLOCKS}
    (hinv : Train1Inv ctx s) {b : BLOCKS} (hb : b ∈ s.occ) :
    ∃ r, s.rsrtbl b = some r ∧ r ∈ s.frm ∧ s.trk b = ctx.nxt r b := by
  have hresbl : b ∈ s.resbl := hinv.toTrain0_inv.inv1_6 hb
  have hsome : (s.rsrtbl b).isSome := (hinv.toTrain0_inv.inv1_3_dom b).mpr hresbl
  rcases Option.isSome_iff_exists.mp hsome with ⟨r, hmap⟩
  have hres : r ∈ s.resrt := hinv.toTrain0_inv.inv1_3_ran b r hmap
  have hrtbl : (b, r) ∈ ctx.rtbl := hinv.toTrain0_inv.inv1_5 b r hmap
  have hfrm : r ∈ s.frm := by
    by_contra hnfrm
    exact hinv.inv2_4 r ⟨hres, hnfrm⟩ b hrtbl hb
  exact ⟨r, hmap, hfrm, hinv.inv2_5 r hfrm b hmap⟩

/-- Helper: every non-`skip` transition of `train_1` projects to a valid `train_0` transition. -/
private theorem train1Tr_to_train0Tr {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {s s' : Train1State ROUTES BLOCKS}
    {e : Train1Event ROUTES BLOCKS} {e₀ : Train0Event ROUTES BLOCKS}
    (hinv : Train1Inv ctx s) (htr : Train1Tr ctx s e s')
    (hρ : train1ToTrain0Event e = .event e₀) :
    Train0Tr ctx s.toTrain0 e₀ s'.toTrain0 := by
  cases htr with
  | routeReservation hr hdisj hresrt hresbl hrs_on hrs_off hocc _ _ _ =>
    cases hρ
    exact Train0Tr.routeReservation hr hdisj hresrt hresbl hrs_on hrs_off hocc
  | pointPositionning =>
    cases hρ
  | routeFormation =>
    cases hρ
  | frontMove1 hfrm_r hblk hnocc hresrt hresbl hrsrtbl hocc _ _ _ =>
    cases hρ
    exact Train0Tr.frontMove1 (hinv.inv2_2 hfrm_r) hblk hnocc hresrt hresbl hrsrtbl hocc
  | frontMove2 hb htrk_bc hnocc hresrt hresbl hrsrtbl hocc _ _ _ =>
    cases hρ
    obtain ⟨r, hmap, _, htrk_eq⟩ := train1_occ_formed hinv hb
    have hnxt : ctx.nxt r _ = some _ := htrk_eq.symm.trans htrk_bc
    exact Train0Tr.frontMove2 hb hmap hnxt hnocc hresrt hresbl hrsrtbl hocc
  | backMove1 hb _ _ hrear hresrt hresbl hrs_b hrs_other hocc _ _ _ =>
    cases hρ
    have hbocc : _ ∈ s.occ := hinv.inv2_6 hb
    obtain ⟨r, hmap, _, _⟩ := train1_occ_formed hinv hbocc
    exact Train0Tr.backMove hbocc hmap (fun a ha ↦ hrear r a hmap ha)
      hresrt hresbl hrs_b hrs_other hocc
  | backMove2 hb _ hrear hresrt hresbl hrs_b hrs_other hocc _ _ _ =>
    cases hρ
    have hbocc : _ ∈ s.occ := hinv.inv2_6 hb
    obtain ⟨r, hmap, _, _⟩ := train1_occ_formed hinv hbocc
    exact Train0Tr.backMove hbocc hmap (fun a ha ↦ hrear r a hmap ha)
      hresrt hresbl hrs_b hrs_other hocc
  | routeFreeing hr hfree hresrt hresbl hrsrtbl hocc _ _ _ =>
    cases hρ
    exact Train0Tr.routeFreeing hr hfree hresrt hresbl hrsrtbl hocc

private theorem train1Tr_inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    ({ Tr := Train1Tr ctx } : LTS _ _).TrInv (Train1Inv ctx) := by
  intro s e s' htr hinv
  have h0inv : Train0Inv ctx s'.toTrain0 := by
    cases hρ : train1ToTrain0Event e with
    | event e₀ =>
      exact train0Tr_inv ctx s.toTrain0 e₀ s'.toTrain0
        (train1Tr_to_train0Tr hinv htr hρ) hinv.toTrain0_inv
    | skip =>
      cases htr <;> simp [train1ToTrain0Event] at hρ
      case pointPositionning hresrt hresbl hrsrtbl hocc _ _ _ =>
        have hEq : s'.toTrain0 = s.toTrain0 := by
          ext <;> simp [Train1State.toTrain0, hresrt, hresbl, hrsrtbl, hocc]
        exact hEq ▸ hinv.toTrain0_inv
      case routeFormation hresrt hresbl hrsrtbl hocc _ _ _ =>
        have hEq : s'.toTrain0 = s.toTrain0 := by
          ext <;> simp [Train1State.toTrain0, hresrt, hresbl, hrsrtbl, hocc]
        exact hEq ▸ hinv.toTrain0_inv
  cases htr with
  | routeReservation hr hdisj hresrt hresbl hrs_on hrs_off hocc htrk hfrm hlbt =>
    rename_i r
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · intro x hx; rw [hfrm] at hx; rw [hresrt]; exact Or.inl (hinv.inv2_2 hx)
    · intro r' ⟨hr'res, hr'nfrm⟩ b hbr'
      rw [hresrt] at hr'res
      rw [hfrm] at hr'nfrm
      rcases hr'res with hr'res | rfl
      · have hsb : s.rsrtbl b = some r' := hinv.inv2_3 r' ⟨hr'res, hr'nfrm⟩ b hbr'
        have hbres : b ∈ s.resbl :=
          (hinv.toTrain0_inv.inv1_3_dom b).mp (by simp [Train1State.toTrain0, hsb])
        have hnbr : (b, r) ∉ ctx.rtbl := fun hbr ↦ hdisj b hbr hbres
        rw [hrs_off b hnbr, hsb]
      · exact hrs_on b hbr'
    · intro r' ⟨hr'res, hr'nfrm⟩ b hbr'
      rw [hresrt] at hr'res
      rw [hfrm] at hr'nfrm
      rw [hocc]
      rcases hr'res with hr'res | rfl
      · exact hinv.inv2_4 r' ⟨hr'res, hr'nfrm⟩ b hbr'
      · exact fun hbocc ↦ hdisj b hbr' (hinv.toTrain0_inv.inv1_6 hbocc)
    · intro r' hr'frm b hmap
      rw [hfrm] at hr'frm
      have hne : r' ≠ r := fun heq ↦ hr (heq ▸ hinv.inv2_2 hr'frm)
      have hnbr : (b, r) ∉ ctx.rtbl := by
        intro hbr
        rw [hrs_on b hbr] at hmap
        exact hne (Option.some.inj hmap.symm)
      rw [hrs_off b hnbr] at hmap
      rw [htrk]
      exact hinv.inv2_5 r' hr'frm b hmap
    · rw [hlbt, hocc]; exact hinv.inv2_6
  | pointPositionning hr hresrt hresbl hrsrtbl hocc htrk hfrm hlbt =>
    rename_i r
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b₁ b₂ c h₁ h₂
      rcases (htrk b₁ c).mp h₁ with ⟨_, hn₁⟩ | ⟨_, hnc, ht₁⟩
      · rcases (htrk b₂ c).mp h₂ with ⟨_, hn₂⟩ | ⟨_, hnc, _⟩
        · exact ctx.axm4 r b₁ b₂ c hn₁ hn₂
        · exact False.elim (hnc (ctx.axm9_ran r b₁ c hn₁).1)
      · rcases (htrk b₂ c).mp h₂ with ⟨_, hn₂⟩ | ⟨_, _, ht₂⟩
        · exact False.elim (hnc (ctx.axm9_ran r b₂ c hn₂).1)
        · exact hinv.inv2_1 b₁ b₂ c ht₁ ht₂
    · rw [hfrm, hresrt]; exact hinv.inv2_2
    · rw [hresrt, hfrm, hrsrtbl]; exact hinv.inv2_3
    · rw [hresrt, hfrm, hocc]; exact hinv.inv2_4
    · intro r' hr'frm b hmap
      rw [hfrm] at hr'frm
      rw [hrsrtbl] at hmap
      have hne : r' ≠ r := fun heq ↦ hr.2 (heq ▸ hr'frm)
      have hnbr : (b, r) ∉ ctx.rtbl := fun hbr ↦
        hne (Option.some.inj (hmap.symm.trans (hinv.inv2_3 r hr b hbr)))
      have hold : s.trk b = ctx.nxt r' b := hinv.inv2_5 r' hr'frm b hmap
      cases hnxt : ctx.nxt r' b with
      | none =>
        rw [hnxt] at hold
        cases hnew : s'.trk b with
        | none => rfl
        | some c =>
          rcases (htrk b c).mp hnew with ⟨hbr, _⟩ | ⟨_, _, ht⟩
          · exact False.elim (hnbr hbr)
          · simp [hold] at ht
      | some c =>
        rw [hnxt] at hold
        have hsc : s.rsrtbl c = some r' := hinv.toTrain0_inv.inv1_7 r' b c hmap hnxt
        have hncr : (c, r) ∉ ctx.rtbl := fun hcr ↦
          hne (Option.some.inj (hsc.symm.trans (hinv.inv2_3 r hr c hcr)))
        exact (htrk b c).mpr (Or.inr ⟨hnbr, hncr, hold⟩)
    · rw [hlbt, hocc]; exact hinv.inv2_6
  | routeFormation hr htrk_eq hresrt hresbl hrsrtbl hocc htrk hfrm hlbt =>
    rename_i r
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · intro x hx
      rw [hfrm] at hx
      rw [hresrt]
      rcases hx with hx | rfl
      · exact hinv.inv2_2 hx
      · exact hr.1
    · intro r' ⟨hr'res, hr'nfrm⟩ b hbr'
      rw [hresrt] at hr'res
      rw [hfrm] at hr'nfrm
      rw [hrsrtbl]
      exact hinv.inv2_3 r' ⟨hr'res, fun h ↦ hr'nfrm (Or.inl h)⟩ b hbr'
    · intro r' ⟨hr'res, hr'nfrm⟩ b hbr'
      rw [hresrt] at hr'res
      rw [hfrm] at hr'nfrm
      rw [hocc]
      exact hinv.inv2_4 r' ⟨hr'res, fun h ↦ hr'nfrm (Or.inl h)⟩ b hbr'
    · intro r' hr'frm b hmap
      rw [hfrm] at hr'frm
      rw [hrsrtbl] at hmap
      rw [htrk]
      rcases hr'frm with hr'frm | rfl
      · exact hinv.inv2_5 r' hr'frm b hmap
      · exact htrk_eq b hmap
    · rw [hlbt, hocc]; exact hinv.inv2_6
  | frontMove1 hfrm_r hblk _hnocc hresrt hresbl hrsrtbl hocc htrk hfrm hlbt =>
    rename_i r
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · rw [hfrm, hresrt]; exact hinv.inv2_2
    · rw [hresrt, hfrm, hrsrtbl]; exact hinv.inv2_3
    · intro r' hr' b hbr' hbocc
      rw [hresrt, hfrm] at hr'
      rw [hocc] at hbocc
      rcases hbocc with hbocc | rfl
      · exact hinv.inv2_4 r' hr' b hbr' hbocc
      · have hmap := hinv.inv2_3 r' hr' (ctx.fst r) hbr'
        have hrEq : r' = r := Option.some.inj (hmap.symm.trans hblk)
        exact hr'.2 (hrEq ▸ hfrm_r)
    · rw [hfrm, hrsrtbl, htrk]; exact hinv.inv2_5
    · intro x hx
      rw [hlbt] at hx
      rw [hocc]
      rcases hx with hx | rfl
      · exact Or.inl (hinv.inv2_6 hx)
      · exact Or.inr rfl
  | frontMove2 hb htrk_bc _hnocc hresrt hresbl hrsrtbl hocc htrk hfrm hlbt =>
    rename_i b c
    obtain ⟨r, hmap, hfrm_r, htrk_eq⟩ := train1_occ_formed hinv hb
    have hnxt : ctx.nxt r b = some c := htrk_eq.symm.trans htrk_bc
    have hsc : s.rsrtbl c = some r := hinv.toTrain0_inv.inv1_7 r b c hmap hnxt
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · rw [hfrm, hresrt]; exact hinv.inv2_2
    · rw [hresrt, hfrm, hrsrtbl]; exact hinv.inv2_3
    · intro r' hr' x hxr' hxocc
      rw [hresrt, hfrm] at hr'
      rw [hocc] at hxocc
      rcases hxocc with hxocc | rfl
      · exact hinv.inv2_4 r' hr' x hxr' hxocc
      · have hmap' := hinv.inv2_3 r' hr' x hxr'
        have hrEq : r' = r := Option.some.inj (hmap'.symm.trans hsc)
        exact hr'.2 (hrEq ▸ hfrm_r)
    · rw [hfrm, hrsrtbl, htrk]; exact hinv.inv2_5
    · intro x hx
      rw [hlbt] at hx
      rw [hocc]
      exact Or.inl (hinv.inv2_6 hx)
  | backMove1 hb htrk_bc hc_occ _hrear hresrt hresbl hrs_b hrs_other hocc htrk hfrm hlbt =>
    rename_i b c
    have hbocc : b ∈ s.occ := hinv.inv2_6 hb
    obtain ⟨r, _, _, htrk_eq⟩ := train1_occ_formed hinv hbocc
    have hcb : c ≠ b := by
      rintro rfl
      exact ctx.nxt_ne_self r c (htrk_eq.symm.trans htrk_bc)
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · rw [hfrm, hresrt]; exact hinv.inv2_2
    · intro r' hr' x hxr'
      rw [hresrt, hfrm] at hr'
      have hxb : x ≠ b := fun heq ↦ hinv.inv2_4 r' hr' x hxr' (heq ▸ hbocc)
      rw [hrs_other x hxb]
      exact hinv.inv2_3 r' hr' x hxr'
    · intro r' hr' x hxr' hxocc
      rw [hresrt, hfrm] at hr'
      rw [hocc] at hxocc
      exact hinv.inv2_4 r' hr' x hxr' hxocc.1
    · intro r' hr'frm x hmap
      rw [hfrm] at hr'frm
      have hxb : x ≠ b := fun heq ↦ by subst heq; simp [hrs_b] at hmap
      rw [hrs_other x hxb] at hmap
      rw [htrk]
      exact hinv.inv2_5 r' hr'frm x hmap
    · intro x hx
      rw [hlbt] at hx
      rw [hocc]
      rcases hx with ⟨hxlbt, hxb⟩ | rfl
      · exact ⟨hinv.inv2_6 hxlbt, hxb⟩
      · exact ⟨hc_occ, hcb⟩
  | backMove2 hb _htrk _hrear hresrt hresbl hrs_b hrs_other hocc htrk hfrm hlbt =>
    rename_i b
    have hbocc : b ∈ s.occ := hinv.inv2_6 hb
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · rw [hfrm, hresrt]; exact hinv.inv2_2
    · intro r' hr' x hxr'
      rw [hresrt, hfrm] at hr'
      have hxb : x ≠ b := fun heq ↦ hinv.inv2_4 r' hr' x hxr' (heq ▸ hbocc)
      rw [hrs_other x hxb]
      exact hinv.inv2_3 r' hr' x hxr'
    · intro r' hr' x hxr' hxocc
      rw [hresrt, hfrm] at hr'
      rw [hocc] at hxocc
      exact hinv.inv2_4 r' hr' x hxr' hxocc.1
    · intro r' hr'frm x hmap
      rw [hfrm] at hr'frm
      have hxb : x ≠ b := fun heq ↦ by subst heq; simp [hrs_b] at hmap
      rw [hrs_other x hxb] at hmap
      rw [htrk]
      exact hinv.inv2_5 r' hr'frm x hmap
    · intro x hx
      rw [hlbt] at hx
      rw [hocc]
      exact ⟨hinv.inv2_6 hx.1, hx.2⟩
  | routeFreeing _hr _hfree hresrt hresbl hrsrtbl hocc htrk hfrm hlbt =>
    refine ⟨h0inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrk]; exact hinv.inv2_1
    · intro x hx
      rw [hfrm] at hx
      rw [hresrt]
      exact ⟨hinv.inv2_2 hx.1, hx.2⟩
    · intro r' ⟨hr'res, hr'nfrm⟩ b hbr'
      rw [hresrt] at hr'res
      rw [hfrm] at hr'nfrm
      rw [hrsrtbl]
      have hnfrm : r' ∉ s.frm := fun h ↦ hr'nfrm ⟨h, hr'res.2⟩
      exact hinv.inv2_3 r' ⟨hr'res.1, hnfrm⟩ b hbr'
    · intro r' ⟨hr'res, hr'nfrm⟩ b hbr'
      rw [hresrt] at hr'res
      rw [hfrm] at hr'nfrm
      rw [hocc]
      have hnfrm : r' ∉ s.frm := fun h ↦ hr'nfrm ⟨h, hr'res.2⟩
      exact hinv.inv2_4 r' ⟨hr'res.1, hnfrm⟩ b hbr'
    · intro r' hr'frm b hmap
      rw [hfrm] at hr'frm
      rw [hrsrtbl] at hmap
      rw [htrk]
      exact hinv.inv2_5 r' hr'frm.1 b hmap
    · rw [hlbt, hocc]; exact hinv.inv2_6

/-- The refined railway interlocking Event-B machine `train_1`
(`main.tex:447, 562-573, 793-848`). -/
def train1Machine {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    EventBMachine (Train1State ROUTES BLOCKS) (Train1Event ROUTES BLOCKS) where
  lts := { Tr := Train1Tr ctx }
  init := {train1InitState ROUTES BLOCKS}
  inv := {s | Train1Inv ctx s}
  init_inv _ hs := hs ▸ train1InitState_inv ctx
  tr_inv := train1Tr_inv ctx

@[simp] theorem train1Machine_init {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s : Train1State ROUTES BLOCKS) :
    s ∈ (train1Machine ctx).init ↔ s = train1InitState ROUTES BLOCKS :=
  Iff.rfl

@[simp] theorem train1Machine_inv {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s : Train1State ROUTES BLOCKS) :
    s ∈ (train1Machine ctx).inv ↔ Train1Inv ctx s :=
  Iff.rfl

@[simp] theorem train1Machine_tr {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) (s s' : Train1State ROUTES BLOCKS)
    (e : Train1Event ROUTES BLOCKS) :
    (train1Machine ctx).lts.Tr s e s' ↔ Train1Tr ctx s e s' :=
  Iff.rfl

/-- **Classical Refinement `train_0 ⊑ train_1`** (`main.tex:446-447, 495-509`):
For every generic interlocking context `ctx : TrainCtx0 ROUTES BLOCKS`, `train_1` is a valid
Event-B refinement of `train_0` under `train1ToTrain0Event` and state projection `toTrain0`. -/
theorem train1_refines_train0 {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) :
    EventBRefines (train0Machine ctx) (train1Machine ctx)
      train1ToTrain0Event (fun c a ↦ a = c.toTrain0) where
  init_refines c₀ hc₀ := by
    subst hc₀
    exact ⟨train0InitState ROUTES BLOCKS, rfl, rfl⟩
  step_event c a c' e_c e_a hc _ hEq htr hρ := by
    subst hEq
    exact ⟨c'.toTrain0, train1Tr_to_train0Tr hc htr hρ, rfl⟩
  step_skip c a c' e_c _ _ hEq htr hρ := by
    subst hEq
    cases htr <;> simp [train1ToTrain0Event] at hρ
    case pointPositionning hresrt hresbl hrsrtbl hocc _ _ _ =>
      ext <;> simp [Train1State.toTrain0, hresrt, hresbl, hrsrtbl, hocc]
    case routeFormation hresrt hresbl hrsrtbl hocc _ _ _ =>
      ext <;> simp [Train1State.toTrain0, hresrt, hresbl, hrsrtbl, hocc]

/-! ### Instantiation Refinement `train_1_beebook` (Listing 1, `main.tex:518-575`) -/

/-- Instantiation of `train_0` on `train_ctx0_beebook`. -/
abbrev train0BeebookMachine := train0Machine beebookCtx

/-- Instantiation `train_1_beebook` of `train_1` on `train_ctx0_beebook` (Listing 1,
`main.tex:559-574`), where every event extends the corresponding event of `train_1`. -/
abbrev train1BeebookMachine := train1Machine beebookCtx

/-- Instantiation preserves the classical refinement `train_0_beebook ⊑ train_1_beebook`
(`main.tex:408-411, 523-548`). -/
theorem train1Beebook_refines_train0Beebook :
    EventBRefines train0BeebookMachine train1BeebookMachine
      train1ToTrain0Event (fun c a ↦ a = c.toTrain0) :=
  train1_refines_train0 beebookCtx

end Papers.arxiv_2205_08988
