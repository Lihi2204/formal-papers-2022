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

public import Papers.arxiv_2205_08988.TrainMachines

import Mathlib.Data.Set.Insert

/-!
# Constructive VO1 / VO1.1 Trace Refinement (REQ1) and VO2 Concurrent Traces (REQ2)

This module formalizes the trace-replay validation obligations of Sections 5.1 and 5.2 of
`arXiv:2205.08988`:

- **REQ1 & VO1 → VO1.1 Trace Refinement** (`main.tex:472-515`): constructive trace and refined
  trace for any route with a finite path `IsRoutePath r bs`, showing insertion of `skip` events
  (`point_positionning`, `route_formation`) and splitting of `BACK_MOVE` into `BACK_MOVE_1` and
  `BACK_MOVE_2`, instantiated on `train_1_beebook`.
- **REQ2 & VO2 Concurrent Conflict-Free Traces** (`main.tex:646-686`): general concurrent
  full-route occupancy and freeing theorem for any pair of non-conflicting routes, instantiated on
  `(R2, R5)` (Fig. 10–11, `main.tex:677-686`) and `(R1, R10)` (`main.tex:651`).

## Main definitions

- `frontAdvanceEvents`, `backRetractEvents`: route traversal event sequences.
- `req1Train1Trace`, `req1Train0Trace`: explicit VO1.1 and VO1 traces for REQ1.
- `occupyRouteTrace`, `vacateRouteTrace`: modular route occupation and vacation traces for VO2.

## Main results

- `req1Train1Trace_refines_req1Train0Trace`: syntactic trace refinement verification.
- `train1_exec_occupyRoute`, `train1_exec_vacateRoute`: general route execution lemmas.
- `train1_req1_vo11_and_vo1`, `vo1_beebook_R1`, `vo1_beebook_R8`: REQ1 / VO1 → VO1.1 theorems.
- `train1_vo2_concurrent_nonConflicting`, `vo2_beebook_R2_R5`, `vo2_beebook_R1_R10`:
  REQ2 / VO2 theorems.
-/

public section

namespace Papers.arxiv_2205_08988

open Cslib

universe u v

/-- Sequence of `FRONT_MOVE_2` events advancing a train front along a block chain `bs`. -/
@[expose] def frontAdvanceEvents {ROUTES : Type u} {BLOCKS : Type v} :
    List BLOCKS → List (Train1Event ROUTES BLOCKS)
  | [] => []
  | [_] => []
  | b :: c :: rest => .frontMove2 b c :: frontAdvanceEvents (c :: rest)

/-- Sequence of `BACK_MOVE_1` (interior) and `BACK_MOVE_2` (exit) events retracting a train rear
along a block chain `bs`. -/
@[expose] def backRetractEvents {ROUTES : Type u} {BLOCKS : Type v} :
    List BLOCKS → List (Train1Event ROUTES BLOCKS)
  | [] => []
  | [b] => [.backMove2 b]
  | b :: c :: rest => .backMove1 b :: backRetractEvents (c :: rest)

/-- Complete `train_1` trace for REQ1 (`VO1.1 / VT1.1`, `main.tex:477-509`):
reserve `r`, position points (`skip`), form `r` (`skip`), enter at `fst r`, advance across `bs`,
retract across `bs` (`BACK_MOVE_1` / `BACK_MOVE_2`), and free `r`. -/
@[expose] def req1Train1Trace {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) (bs : List BLOCKS) : List (Train1Event ROUTES BLOCKS) :=
  [.routeReservation r, .pointPositionning r, .routeFormation r, .frontMove1 r] ++
    frontAdvanceEvents bs ++ backRetractEvents bs ++ [.routeFreeing r]

/-- Projected `train_0` trace for REQ1 (`VO1 / TR1`, `main.tex:477-509`). -/
@[expose] def req1Train0Trace {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) (bs : List BLOCKS) : List (Train0Event ROUTES BLOCKS) :=
  projectTrace train1ToTrain0Event (req1Train1Trace r bs)

/-- Concrete trace for reserving, forming, and occupying every block of route `r`. -/
@[expose] def occupyRouteTrace {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) (bs : List BLOCKS) : List (Train1Event ROUTES BLOCKS) :=
  [.routeReservation r, .pointPositionning r, .routeFormation r, .frontMove1 r] ++
    frontAdvanceEvents bs

/-- Concrete trace for retracting and freeing route `r` once fully occupied. -/
@[expose] def vacateRouteTrace {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) (bs : List BLOCKS) : List (Train1Event ROUTES BLOCKS) :=
  backRetractEvents bs ++ [.routeFreeing r]

/-- Projection of `frontAdvanceEvents` keeps every `FRONT_MOVE_2` step. -/
theorem projectTrace_frontAdvanceEvents {ROUTES : Type u} {BLOCKS : Type v}
    (bs : List BLOCKS) :
    projectTrace (train1ToTrain0Event (ROUTES := ROUTES)) (frontAdvanceEvents bs) =
      match bs with
      | [] => []
      | [_] => []
      | b :: c :: rest =>
        .frontMove2 b c ::
          projectTrace (train1ToTrain0Event (ROUTES := ROUTES))
            (frontAdvanceEvents (c :: rest)) := by
  cases bs with
  | nil => rfl
  | cons b tl =>
    cases tl with
    | nil => rfl
    | cons c rest => rfl

/-- Projection of `backRetractEvents` maps both `BACK_MOVE_1` and `BACK_MOVE_2` onto
`Train0Event.backMove` (`main.tex:505`). -/
theorem projectTrace_backRetractEvents {ROUTES : Type u} {BLOCKS : Type v}
    (bs : List BLOCKS) :
    projectTrace (train1ToTrain0Event (ROUTES := ROUTES)) (backRetractEvents bs) =
      bs.map Train0Event.backMove := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases tl with
    | nil => rfl
    | cons c rest =>
      simp only [backRetractEvents,
        projectTrace_cons_event (train1ToTrain0Event_backMove1 (ROUTES := ROUTES) b),
        List.map_cons]
      exact congrArg (List.cons (.backMove b)) ih

/-- `req1Train1Trace` is a valid trace refinement of `req1Train0Trace` (`main.tex:498-509`),
removing `point_positionning` and `route_formation` as `skip` and merging `BACK_MOVE_1`/`2`. -/
theorem req1Train1Trace_refines_req1Train0Trace {ROUTES : Type u} {BLOCKS : Type v}
    (r : ROUTES) (bs : List BLOCKS) :
    TraceRefinement train1ToTrain0Event (req1Train0Trace r bs) (req1Train1Trace r bs) ∧
      req1Train0Trace r bs =
        [.routeReservation r, .frontMove1 r] ++
          projectTrace train1ToTrain0Event (frontAdvanceEvents bs) ++
          bs.map Train0Event.backMove ++ [.routeFreeing r] := by
  refine ⟨(traceRefinement_iff _ _ _).mpr rfl, ?_⟩
  simp only [req1Train0Trace, req1Train1Trace, projectTrace_append,
    projectTrace_cons_event (train1ToTrain0Event_routeReservation (BLOCKS := BLOCKS) r),
    projectTrace_cons_skip (train1ToTrain0Event_pointPositionning (BLOCKS := BLOCKS) r),
    projectTrace_cons_skip (train1ToTrain0Event_routeFormation (BLOCKS := BLOCKS) r),
    projectTrace_cons_event (train1ToTrain0Event_frontMove1 (BLOCKS := BLOCKS) r),
    projectTrace_cons_event (train1ToTrain0Event_routeFreeing (BLOCKS := BLOCKS) r),
    projectTrace_nil, projectTrace_backRetractEvents]

/-- Helper: advancing a train front along a chain `b :: rest` occupies every block in `rest`
without modifying any other state variable. -/
private theorem train1_frontAdvance {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {s : Train1State ROUTES BLOCKS}
    {b : BLOCKS} {rest : List BLOCKS}
    (hnodup : (b :: rest).Nodup)
    (hb_occ : b ∈ s.occ)
    (hrest_nocc : ∀ x ∈ rest, x ∉ s.occ)
    (hchain : ∀ i (hi : i + 1 < (b :: rest).length),
      s.trk (b :: rest)[i] = some (b :: rest)[i + 1]) :
    ∃ s', (train1Machine ctx).lts.MTr s (frontAdvanceEvents (b :: rest)) s' ∧
      s'.resrt = s.resrt ∧ s'.resbl = s.resbl ∧ s'.rsrtbl = s.rsrtbl ∧
      s'.occ = s.occ ∪ {x | x ∈ rest} ∧
      s'.trk = s.trk ∧ s'.frm = s.frm ∧ s'.lbt = s.lbt := by
  induction rest generalizing b s with
  | nil =>
    refine ⟨s, LTS.MTr.refl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    ext x
    simp
  | cons c rest' ih =>
    have htrk_bc : s.trk b = some c := hchain 0 (by simp)
    have hc_nocc : c ∉ s.occ := hrest_nocc c List.mem_cons_self
    let s₁ : Train1State ROUTES BLOCKS := { s with occ := s.occ ∪ {c} }
    have hstep : Train1Tr ctx s (.frontMove2 b c) s₁ :=
      Train1Tr.frontMove2 hb_occ htrk_bc hc_nocc rfl rfl rfl rfl rfl rfl rfl
    have hnodup' : (c :: rest').Nodup := (List.nodup_cons.mp hnodup).2
    have hc_notin : c ∉ rest' := (List.nodup_cons.mp hnodup').1
    have hrest'_nocc : ∀ x ∈ rest', x ∉ s₁.occ := by
      intro x hx hxocc
      rcases hxocc with hxocc | rfl
      · exact hrest_nocc x (List.mem_cons_of_mem c hx) hxocc
      · exact hc_notin hx
    have hchain' : ∀ i (hi : i + 1 < (c :: rest').length),
        s₁.trk (c :: rest')[i] = some (c :: rest')[i + 1] := by
      intro i hi
      exact hchain (i + 1) (by simpa using Nat.succ_lt_succ hi)
    obtain ⟨s', hmtr', hresrt, hresbl, hrsrtbl, hocc, htrk, hfrm, hlbt⟩ :=
      ih hnodup' (Or.inr rfl) hrest'_nocc hchain'
    refine ⟨s', LTS.MTr.stepL ((train1Machine_tr ctx s s₁ _).mpr hstep) hmtr',
      hresrt, hresbl, hrsrtbl, ?_, htrk, hfrm, hlbt⟩
    rw [hocc]
    ext x
    simp only [s₁, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
    tauto

/-- Helper: retracting a train rear along a suffix `b :: rest` frees every block in `b :: rest`
from `occ`, `resbl`, `rsrtbl`, and `lbt`, leaving all other blocks and routes intact. -/
private theorem train1_backRetract {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {r : ROUTES} {s : Train1State ROUTES BLOCKS}
    {b : BLOCKS} {rest : List BLOCKS}
    (hnodup : (b :: rest).Nodup)
    (hall_res : ∀ x ∈ b :: rest, s.rsrtbl x = some r ∧ x ∈ s.occ)
    (honly : ∀ x, s.rsrtbl x = some r → x ∈ b :: rest)
    (hb_lbt : b ∈ s.lbt)
    (hrest_nlbt : ∀ x ∈ rest, x ∉ s.lbt)
    (hno_pred : ∀ a ∈ b :: rest, ctx.nxt r a ≠ some b)
    (hchain : ∀ i (hi : i + 1 < (b :: rest).length),
      s.trk (b :: rest)[i] = some (b :: rest)[i + 1] ∧
      ctx.nxt r (b :: rest)[i] = some (b :: rest)[i + 1])
    (hlast_trk : ∀ z, (b :: rest).getLast? = some z → s.trk z = none) :
    ∃ s', (train1Machine ctx).lts.MTr s (backRetractEvents (b :: rest)) s' ∧
      s'.resrt = s.resrt ∧
      s'.resbl = s.resbl \ {x | x ∈ b :: rest} ∧
      (∀ x ∈ b :: rest, s'.rsrtbl x = none) ∧
      (∀ x, x ∉ b :: rest → s'.rsrtbl x = s.rsrtbl x) ∧
      s'.occ = s.occ \ {x | x ∈ b :: rest} ∧
      s'.trk = s.trk ∧ s'.frm = s.frm ∧
      s'.lbt = s.lbt \ {b} := by
  classical
  induction rest generalizing b s with
  | nil =>
    have htrk_none : s.trk b = none := hlast_trk b rfl
    have hrear : ∀ r' a, s.rsrtbl b = some r' → s.rsrtbl a = some r' → ctx.nxt r' a ≠ some b := by
      intro r' a hbmap hamap
      have hrEq : r' = r := Option.some.inj (hbmap.symm.trans (hall_res b List.mem_cons_self).1)
      subst hrEq
      exact hno_pred a (honly a hamap)
    let s' : Train1State ROUTES BLOCKS := {
      s with
      resbl := s.resbl \ {b}
      rsrtbl := fun x ↦ if x = b then none else s.rsrtbl x
      occ := s.occ \ {b}
      lbt := s.lbt \ {b}
    }
    have hstep : Train1Tr ctx s (.backMove2 b) s' :=
      Train1Tr.backMove2 hb_lbt htrk_none hrear rfl rfl (by simp [s'])
        (fun x hxb ↦ by simp [s', hxb]) rfl rfl rfl rfl
    refine ⟨s', LTS.MTr.single (train1Machine ctx).lts ((train1Machine_tr ctx s s' _).mpr hstep),
      rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · ext x; simp [s']
    · intro x hx
      have hxb : x = b := List.mem_singleton.mp hx
      subst hxb
      simp [s']
    · intro x hx
      have hxb : x ≠ b := fun h ↦ hx (h ▸ List.mem_cons_self)
      simp [s', hxb]
    · ext x; simp [s']
  | cons c rest' ih =>
    have h0 := hchain 0 (by simp)
    have htrk_bc : s.trk b = some c := h0.1
    have hnxt_bc : ctx.nxt r b = some c := h0.2
    have hc_occ : c ∈ s.occ := (hall_res c (List.mem_cons_of_mem b List.mem_cons_self)).2
    have hrear : ∀ r' a, s.rsrtbl b = some r' → s.rsrtbl a = some r' → ctx.nxt r' a ≠ some b := by
      intro r' a hbmap hamap
      have hrEq : r' = r := Option.some.inj (hbmap.symm.trans (hall_res b List.mem_cons_self).1)
      subst hrEq
      exact hno_pred a (honly a hamap)
    let s₁ : Train1State ROUTES BLOCKS := {
      s with
      resbl := s.resbl \ {b}
      rsrtbl := fun x ↦ if x = b then none else s.rsrtbl x
      occ := s.occ \ {b}
      lbt := (s.lbt \ {b}) ∪ {c}
    }
    have hstep : Train1Tr ctx s (.backMove1 b) s₁ :=
      Train1Tr.backMove1 hb_lbt htrk_bc hc_occ hrear rfl rfl (by simp [s₁])
        (fun x hxb ↦ by simp [s₁, hxb]) rfl rfl rfl rfl
    have hnodup_split := List.nodup_cons.mp hnodup
    have hb_notin : b ∉ c :: rest' := hnodup_split.1
    have hnodup' : (c :: rest').Nodup := hnodup_split.2
    have hc_notin : c ∉ rest' := (List.nodup_cons.mp hnodup').1
    have hall_res' : ∀ x ∈ c :: rest', s₁.rsrtbl x = some r ∧ x ∈ s₁.occ := by
      intro x hx
      have hxb : x ≠ b := fun h ↦ hb_notin (h ▸ hx)
      have hold := hall_res x (List.mem_cons_of_mem b hx)
      exact ⟨by simp [s₁, hxb, hold.1], ⟨hold.2, hxb⟩⟩
    have honly' : ∀ x, s₁.rsrtbl x = some r → x ∈ c :: rest' := by
      intro x hmap
      have hxb : x ≠ b := fun h ↦ by subst h; simp [s₁] at hmap
      simp only [s₁, hxb, ↓reduceIte] at hmap
      rcases List.mem_cons.mp (honly x hmap) with rfl | hmem
      · exact False.elim (hxb rfl)
      · exact hmem
    have hrest'_nlbt : ∀ x ∈ rest', x ∉ s₁.lbt := by
      intro x hx hxlbt
      rcases hxlbt with ⟨hxlbt, _⟩ | rfl
      · exact hrest_nlbt x (List.mem_cons_of_mem c hx) hxlbt
      · exact hc_notin hx
    have hno_pred' : ∀ a ∈ c :: rest', ctx.nxt r a ≠ some c := by
      intro a ha hnxt_ac
      have hab : a = b := ctx.axm4 r a b c hnxt_ac hnxt_bc
      exact hb_notin (hab ▸ ha)
    have hchain' : ∀ i (hi : i + 1 < (c :: rest').length),
        s₁.trk (c :: rest')[i] = some (c :: rest')[i + 1] ∧
        ctx.nxt r (c :: rest')[i] = some (c :: rest')[i + 1] := by
      intro i hi
      exact hchain (i + 1) (by simpa using Nat.succ_lt_succ hi)
    have hlast_trk' : ∀ z, (c :: rest').getLast? = some z → s₁.trk z = none := by
      intro z hz
      exact hlast_trk z (by simpa [List.getLast?_cons_cons] using hz)
    obtain ⟨s', hmtr', hresrt, hresbl, hrs_none, hrs_other, hocc, htrk, hfrm, hlbt⟩ :=
      ih hnodup' hall_res' honly' (Or.inr rfl) hrest'_nlbt hno_pred' hchain' hlast_trk'
    refine ⟨s', LTS.MTr.stepL ((train1Machine_tr ctx s s₁ _).mpr hstep) hmtr',
      hresrt, ?_, ?_, ?_, ?_, htrk, hfrm, ?_⟩
    · rw [hresbl]
      ext x
      simp only [s₁, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      tauto
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · rw [hrs_other x hb_notin]
        simp [s₁]
      · exact hrs_none x hmem
    · intro x hx
      have hxb : x ≠ b := fun h ↦ hx (h ▸ List.mem_cons_self)
      have hx' : x ∉ c :: rest' := fun h ↦ hx (List.mem_cons_of_mem b h)
      rw [hrs_other x hx']
      simp [s₁, hxb]
    · rw [hocc]
      ext x
      simp only [s₁, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      tauto
    · rw [hlbt]
      have hc_nlbt : c ∉ s.lbt := hrest_nlbt c List.mem_cons_self
      ext x
      simp only [s₁, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩ | rfl, hxc⟩
        · exact ⟨h1, h2⟩
        · exact False.elim (hxc rfl)
      · rintro ⟨h1, h2⟩
        have hxc : x ≠ c := fun h ↦ hc_nlbt (h ▸ h1)
        exact ⟨Or.inl ⟨h1, h2⟩, hxc⟩

/-- Executing `occupyRouteTrace r bs` from any state `s` where `r` is not reserved and its blocks
are disjoint from `s.resbl` reaches a state where `r` is formed, every block of `r` is reserved
for `r` and occupied (`routeBlocks r ⊆ s'.occ`), and `fst r ∈ s'.lbt`, leaving all blocks outside
`routeBlocks r` unchanged in `resbl`, `rsrtbl`, `occ`, and `lbt`. -/
theorem train1_exec_occupyRoute {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {s : Train1State ROUTES BLOCKS}
    {r : ROUTES} {bs : List BLOCKS}
    (hinv : Train1Inv ctx s) (hpath : ctx.IsRoutePath r bs)
    (hnres : r ∉ s.resrt) (hdisj : ∀ b, (b, r) ∈ ctx.rtbl → b ∉ s.resbl) :
    ∃ s', (train1Machine ctx).lts.MTr s (occupyRouteTrace r bs) s' ∧
      s'.resrt = s.resrt ∪ {r} ∧
      s'.resbl = s.resbl ∪ ctx.routeBlocks r ∧
      (∀ b, (b, r) ∈ ctx.rtbl → s'.rsrtbl b = some r) ∧
      (∀ b, (b, r) ∉ ctx.rtbl → s'.rsrtbl b = s.rsrtbl b) ∧
      s'.occ = s.occ ∪ ctx.routeBlocks r ∧
      s'.frm = s.frm ∪ {r} ∧
      s'.lbt = s.lbt ∪ {ctx.fst r} ∧
      (∀ b, (b, r) ∈ ctx.rtbl → s'.trk b = ctx.nxt r b) := by
  classical
  cases hbs : bs with
  | nil =>
    have hhead := hpath.head_eq
    simp [hbs] at hhead
  | cons b₀ rest =>
    have hb₀_eq : b₀ = ctx.fst r := by
      simpa [hbs] using hpath.head_eq
    subst hb₀_eq
    -- Step 1: route_reservation r
    let s₁ : Train1State ROUTES BLOCKS := {
      s with
      resrt := s.resrt ∪ {r}
      resbl := s.resbl ∪ ctx.routeBlocks r
      rsrtbl := fun b ↦ if (b, r) ∈ ctx.rtbl then some r else s.rsrtbl b
    }
    have htr₁ : Train1Tr ctx s (.routeReservation r) s₁ :=
      Train1Tr.routeReservation hnres hdisj rfl rfl
        (fun b h ↦ by simp [s₁, h]) (fun b h ↦ by simp [s₁, h]) rfl rfl rfl rfl
    -- Step 2: point_positionning r
    have hnfrm : r ∉ s.frm := fun h ↦ hnres (hinv.inv2_2 h)
    let trk₂ : BLOCKS → Option BLOCKS := fun b ↦
      if (b, r) ∈ ctx.rtbl then ctx.nxt r b
      else match s.trk b with
        | some c => if (c, r) ∈ ctx.rtbl then none else some c
        | none => none
    let s₂ : Train1State ROUTES BLOCKS := { s₁ with trk := trk₂ }
    have htrk₂_spec : ∀ b c, s₂.trk b = some c ↔
        ((b, r) ∈ ctx.rtbl ∧ ctx.nxt r b = some c) ∨
        ((b, r) ∉ ctx.rtbl ∧ (c, r) ∉ ctx.rtbl ∧ s₁.trk b = some c) := by
      intro b c
      simp only [s₂, s₁, trk₂]
      by_cases hbr : (b, r) ∈ ctx.rtbl
      · simp [hbr]
      · simp only [hbr, ↓reduceIte, not_false_eq_true, false_and, false_or, true_and]
        cases hsb : s.trk b with
        | none => simp
        | some d =>
          by_cases hdr : (d, r) ∈ ctx.rtbl
          · simp only [hdr, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and]
            intro hncr hdc
            exact hncr (hdc ▸ hdr)
          · simp only [hdr, ↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl; exact ⟨hdr, rfl⟩
            · rintro ⟨_, rfl⟩; rfl
    have htr₂ : Train1Tr ctx s₁ (.pointPositionning r) s₂ :=
      Train1Tr.pointPositionning ⟨Or.inr rfl, hnfrm⟩ rfl rfl rfl rfl htrk₂_spec rfl rfl
    -- Step 3: route_formation r
    let s₃ : Train1State ROUTES BLOCKS := { s₂ with frm := s₂.frm ∪ {r} }
    have htrk₂_on : ∀ b, s₂.rsrtbl b = some r → s₂.trk b = ctx.nxt r b := by
      intro b hmap
      have hbr : (b, r) ∈ ctx.rtbl := by
        by_contra hnbr
        simp only [s₂, s₁, hnbr, ↓reduceIte] at hmap
        exact hnres (hinv.toTrain0_inv.inv1_3_ran b r hmap)
      simp [s₂, trk₂, hbr]
    have htr₃ : Train1Tr ctx s₂ (.routeFormation r) s₃ :=
      Train1Tr.routeFormation ⟨Or.inr rfl, hnfrm⟩ htrk₂_on rfl rfl rfl rfl rfl rfl rfl
    -- Step 4: frontMove1 r
    have hfst_nocc : ctx.fst r ∉ s₃.occ :=
      fun h ↦ hdisj (ctx.fst r) (ctx.axm7 r) (hinv.toTrain0_inv.inv1_6 h)
    have hfst_res : s₃.rsrtbl (ctx.fst r) = some r := by
      simp [s₃, s₂, s₁, ctx.axm7 r]
    let s₄ : Train1State ROUTES BLOCKS := {
      s₃ with
      occ := s₃.occ ∪ {ctx.fst r}
      lbt := s₃.lbt ∪ {ctx.fst r}
    }
    have htr₄ : Train1Tr ctx s₃ (.frontMove1 r) s₄ :=
      Train1Tr.frontMove1 (Or.inr rfl) hfst_res hfst_nocc rfl rfl rfl rfl rfl rfl rfl
    -- Step 5: frontAdvanceEvents (ctx.fst r :: rest)
    have hnodup : (ctx.fst r :: rest).Nodup := hbs ▸ hpath.nodup
    have hrest_nocc : ∀ x ∈ rest, x ∉ s₄.occ := by
      intro x hx hxocc
      have hx_ne : x ≠ ctx.fst r := fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ hx)
      rcases hxocc with hxocc | rfl
      · have hxr : (x, r) ∈ ctx.rtbl := (hpath.mem_iff x).mp (hbs ▸ List.mem_cons_of_mem _ hx)
        exact hdisj x hxr (hinv.toTrain0_inv.inv1_6 hxocc)
      · exact hx_ne rfl
    have hchain : ∀ i (hi : i + 1 < (ctx.fst r :: rest).length),
        s₄.trk (ctx.fst r :: rest)[i] = some (ctx.fst r :: rest)[i + 1] := by
      intro i hi
      have hi_bs : i + 1 < bs.length := hbs ▸ hi
      have hmem : (ctx.fst r :: rest)[i] ∈ bs := hbs ▸ List.getElem_mem (Nat.lt_of_succ_lt hi)
      have hbr : ((ctx.fst r :: rest)[i], r) ∈ ctx.rtbl := (hpath.mem_iff _).mp hmem
      have hstep_nxt := hpath.step_nxt i hi_bs
      have hidx : s₄.trk (ctx.fst r :: rest)[i] = ctx.nxt r (ctx.fst r :: rest)[i] := by
        simp [s₄, s₃, s₂, trk₂, hbr]
      rw [hidx]
      simpa [hbs] using hstep_nxt
    obtain ⟨s', hmtr₅, hresrt, hresbl, hrsrtbl, hocc, htrk, hfrm, hlbt⟩ :=
      train1_frontAdvance hnodup (Or.inr rfl) hrest_nocc hchain
    have hmtr_all : (train1Machine ctx).lts.MTr s (occupyRouteTrace r (ctx.fst r :: rest)) s' :=
      LTS.MTr.stepL ((train1Machine_tr ctx s s₁ _).mpr htr₁)
        (LTS.MTr.stepL ((train1Machine_tr ctx s₁ s₂ _).mpr htr₂)
          (LTS.MTr.stepL ((train1Machine_tr ctx s₂ s₃ _).mpr htr₃)
            (LTS.MTr.stepL ((train1Machine_tr ctx s₃ s₄ _).mpr htr₄) hmtr₅)))
    refine ⟨s', hmtr_all, hresrt, hresbl, ?_, ?_, ?_, hfrm, hlbt, ?_⟩
    · intro b hbr; rw [hrsrtbl]; simp [s₄, s₃, s₂, s₁, hbr]
    · intro b hnbr; rw [hrsrtbl]; simp [s₄, s₃, s₂, s₁, hnbr]
    · rw [hocc]
      ext x
      simp only [s₄, s₃, s₂, s₁, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        TrainCtx0.mem_routeBlocks]
      have hiff : (x, r) ∈ ctx.rtbl ↔ x = ctx.fst r ∨ x ∈ rest := by
        rw [← hpath.mem_iff x, hbs, List.mem_cons]
      tauto
    · intro b hbr; rw [htrk]; simp [s₄, s₃, s₂, trk₂, hbr]

/-- Executing `vacateRouteTrace r bs` from a formed, fully occupied route `r` retracts the train
across all blocks of `r` and frees `r`, leaving all other routes and blocks intact. -/
theorem train1_exec_vacateRoute {ROUTES : Type u} {BLOCKS : Type v}
    {ctx : TrainCtx0 ROUTES BLOCKS} {s : Train1State ROUTES BLOCKS}
    {r : ROUTES} {bs : List BLOCKS}
    (hinv : Train1Inv ctx s) (hpath : ctx.IsRoutePath r bs)
    (hfrm_r : r ∈ s.frm)
    (hall_res : ∀ b, (b, r) ∈ ctx.rtbl → s.rsrtbl b = some r)
    (hall_occ : ∀ b, (b, r) ∈ ctx.rtbl → b ∈ s.occ)
    (hfst_lbt : ctx.fst r ∈ s.lbt)
    (hother_nlbt : ∀ b, (b, r) ∈ ctx.rtbl → b ≠ ctx.fst r → b ∉ s.lbt) :
    ∃ s', (train1Machine ctx).lts.MTr s (vacateRouteTrace r bs) s' ∧
      s'.resrt = s.resrt \ {r} ∧
      s'.resbl = s.resbl \ ctx.routeBlocks r ∧
      (∀ b, (b, r) ∈ ctx.rtbl → s'.rsrtbl b = none) ∧
      (∀ b, (b, r) ∉ ctx.rtbl → s'.rsrtbl b = s.rsrtbl b) ∧
      s'.occ = s.occ \ ctx.routeBlocks r ∧
      s'.trk = s.trk ∧
      s'.frm = s.frm \ {r} ∧
      s'.lbt = s.lbt \ {ctx.fst r} := by
  cases hbs : bs with
  | nil =>
    have hhead := hpath.head_eq
    simp [hbs] at hhead
  | cons b₀ rest =>
    have hb₀_eq : b₀ = ctx.fst r := by
      simpa [hbs] using hpath.head_eq
    subst hb₀_eq
    have hnodup : (ctx.fst r :: rest).Nodup := hbs ▸ hpath.nodup
    have hall : ∀ x ∈ ctx.fst r :: rest, s.rsrtbl x = some r ∧ x ∈ s.occ := by
      intro x hx
      have hxr : (x, r) ∈ ctx.rtbl := (hpath.mem_iff x).mp (hbs ▸ hx)
      exact ⟨hall_res x hxr, hall_occ x hxr⟩
    have honly : ∀ x, s.rsrtbl x = some r → x ∈ ctx.fst r :: rest := by
      intro x hmap
      exact hbs ▸ (hpath.mem_iff x).mpr (hinv.toTrain0_inv.inv1_5 x r hmap)
    have hrest_nlbt : ∀ x ∈ rest, x ∉ s.lbt := by
      intro x hx
      have hxr : (x, r) ∈ ctx.rtbl := (hpath.mem_iff x).mp (hbs ▸ List.mem_cons_of_mem _ hx)
      have hxne : x ≠ ctx.fst r := fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hx)
      exact hother_nlbt x hxr hxne
    have hno_pred : ∀ a ∈ ctx.fst r :: rest, ctx.nxt r a ≠ some (ctx.fst r) := by
      intro a _ hnxt
      exact (ctx.axm9_ran r a (ctx.fst r) hnxt).2 rfl
    have hchain : ∀ i (hi : i + 1 < (ctx.fst r :: rest).length),
        s.trk (ctx.fst r :: rest)[i] = some (ctx.fst r :: rest)[i + 1] ∧
        ctx.nxt r (ctx.fst r :: rest)[i] = some (ctx.fst r :: rest)[i + 1] := by
      intro i hi
      have hmem : (ctx.fst r :: rest)[i] ∈ ctx.fst r :: rest :=
        List.getElem_mem (Nat.lt_of_succ_lt hi)
      have hnxt : ctx.nxt r (ctx.fst r :: rest)[i] = some (ctx.fst r :: rest)[i + 1] := by
        simpa [hbs] using hpath.step_nxt i (hbs ▸ hi)
      have htrk : s.trk (ctx.fst r :: rest)[i] = ctx.nxt r (ctx.fst r :: rest)[i] :=
        hinv.inv2_5 r hfrm_r _ (hall _ hmem).1
      exact ⟨htrk.trans hnxt, hnxt⟩
    have hlast_trk : ∀ z, (ctx.fst r :: rest).getLast? = some z → s.trk z = none := by
      intro z hz
      have hz_lst : z = ctx.lst r := Option.some.inj (hz.symm.trans (hbs ▸ hpath.last_eq))
      subst hz_lst
      have htrk : s.trk (ctx.lst r) = ctx.nxt r (ctx.lst r) :=
        hinv.inv2_5 r hfrm_r (ctx.lst r) (hall_res (ctx.lst r) (ctx.axm8 r))
      exact htrk.trans (ctx.nxt_lst_eq_none r)
    obtain ⟨s₁, hmtr₁, hresrt₁, hresbl₁, hrs_none, hrs_other, hocc₁, htrk₁, hfrm₁, hlbt₁⟩ :=
      train1_backRetract hnodup hall honly hfst_lbt hrest_nlbt hno_pred hchain hlast_trk
    have hfree : ∀ b, s₁.rsrtbl b ≠ some r := by
      intro b hmap
      by_cases hmem : b ∈ ctx.fst r :: rest
      · rw [hrs_none b hmem] at hmap; cases hmap
      · rw [hrs_other b hmem] at hmap
        exact hmem (honly b hmap)
    let s₂ : Train1State ROUTES BLOCKS := {
      s₁ with
      resrt := s₁.resrt \ {r}
      frm := s₁.frm \ {r}
    }
    have hstep_free : Train1Tr ctx s₁ (.routeFreeing r) s₂ :=
      Train1Tr.routeFreeing (hresrt₁.symm ▸ hinv.inv2_2 hfrm_r) hfree rfl rfl rfl rfl rfl rfl rfl
    have hmtr_all : (train1Machine ctx).lts.MTr s (vacateRouteTrace r (ctx.fst r :: rest)) s₂ :=
      LTS.MTr.stepR (train1Machine ctx).lts hmtr₁ ((train1Machine_tr ctx s₁ s₂ _).mpr hstep_free)
    have hset_eq : {x | x ∈ ctx.fst r :: rest} = ctx.routeBlocks r := by
      ext x
      simp only [Set.mem_ofPred_eq, TrainCtx0.mem_routeBlocks]
      exact hbs ▸ hpath.mem_iff x
    refine ⟨s₂, hmtr_all, ?_, ?_, ?_, ?_, ?_, htrk₁, ?_, hlbt₁⟩
    · simp [s₂, hresrt₁]
    · exact hresbl₁.trans (congrArg (s.resbl \ ·) hset_eq)
    · intro b hbr; exact hrs_none b (hbs ▸ (hpath.mem_iff b).mpr hbr)
    · intro b hnbr; exact hrs_other b (fun h ↦ hnbr ((hpath.mem_iff b).mp (hbs ▸ h)))
    · exact hocc₁.trans (congrArg (s.occ \ ·) hset_eq)
    · simp [s₂, hfrm₁]

/-- **REQ1 / VO1 → VO1.1 Trace Refinement Theorem** (`main.tex:472-515`):
For any route `r` with a finite linear path `bs` in any interlocking context `ctx`,
`req1Train1Trace` satisfies VO1.1 on `train_1` (reserving `r`, positioning points and forming `r`,
traversing all blocks of `r`, and freeing `r`), and its event projection `req1Train0Trace`
satisfies VO1 on `train_0`. -/
theorem train1_req1_vo11_and_vo1 {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) {r : ROUTES} {bs : List BLOCKS}
    (hpath : ctx.IsRoutePath r bs) :
    TraceRefinement train1ToTrain0Event (req1Train0Trace r bs) (req1Train1Trace r bs) ∧
      traceReplayTask (req1Train1Trace r bs) (fun s ↦ r ∉ s.resrt) (train1Machine ctx) ∧
      traceReplayTask (req1Train0Trace r bs) (fun s ↦ r ∉ s.resrt) (train0Machine ctx) := by
  let s₀ := train1InitState ROUTES BLOCKS
  have hinit₀ : s₀ ∈ (train1Machine ctx).init := (train1Machine_init ctx s₀).mpr rfl
  have hinv₀_m : s₀ ∈ (train1Machine ctx).inv := (train1Machine ctx).init_inv s₀ hinit₀
  have hinv₀ : Train1Inv ctx s₀ := (train1Machine_inv ctx s₀).mp hinv₀_m
  obtain ⟨s₁, hmtr₁, _, _, hrs_on₁, _, hocc₁, hfrm₁, hlbt₁, _⟩ :=
    train1_exec_occupyRoute hinv₀ hpath (by simp [s₀])
      (fun _ _ ↦ by simp [s₀])
  have hinv₁ : Train1Inv ctx s₁ :=
    (train1Machine_inv ctx s₁).mp
      (LTS.mtrInv_of_trInv (train1Machine ctx).tr_inv s₀ (occupyRouteTrace r bs) s₁ hmtr₁ hinv₀_m)
  have hfrm_r : r ∈ s₁.frm := hfrm₁ ▸ Or.inr rfl
  have hall_occ : ∀ b, (b, r) ∈ ctx.rtbl → b ∈ s₁.occ := fun b hbr ↦ hocc₁ ▸ Or.inr hbr
  have hfst_lbt : ctx.fst r ∈ s₁.lbt := hlbt₁ ▸ Or.inr rfl
  have hother_nlbt : ∀ b, (b, r) ∈ ctx.rtbl → b ≠ ctx.fst r → b ∉ s₁.lbt := by
    intro b _ hne hmem
    rw [hlbt₁] at hmem
    rcases hmem with hmem | rfl
    · exact hmem
    · exact hne rfl
  obtain ⟨s₂, hmtr₂, hresrt₂, _, _, _, _, _, _, _⟩ :=
    train1_exec_vacateRoute hinv₁ hpath hfrm_r hrs_on₁ hall_occ hfst_lbt hother_nlbt
  have htrace_eq : occupyRouteTrace r bs ++ vacateRouteTrace r bs = req1Train1Trace r bs := by
    simp [occupyRouteTrace, vacateRouteTrace, req1Train1Trace, List.append_assoc]
  have hmtr_full : (train1Machine ctx).lts.MTr s₀ (req1Train1Trace r bs) s₂ :=
    htrace_eq ▸ LTS.MTr.comp (train1Machine ctx).lts hmtr₁ hmtr₂
  have htrRef : TraceRefinement train1ToTrain0Event (req1Train0Trace r bs) (req1Train1Trace r bs) :=
    (traceRefinement_iff _ _ _).mpr rfl
  have hvo11 : traceReplayTask (req1Train1Trace r bs) (fun s ↦ r ∉ s.resrt) (train1Machine ctx) :=
    (traceReplayTask_iff _ _ _).mpr ⟨s₀, s₂, hinit₀, hmtr_full, by rw [hresrt₂]; simp⟩
  have hvo1 : traceReplayTask (req1Train0Trace r bs) (fun s ↦ r ∉ s.resrt) (train0Machine ctx) :=
    vo_trace_refinement_sound (train1_refines_train0 ctx) htrRef
      (fun c a hEq hc ↦ hEq ▸ hc) hvo11
  exact ⟨htrRef, hvo11, hvo1⟩

/-- Concrete VO1 / VO1.1 witness on `train_1_beebook` and `train_0_beebook` for Route 1. -/
theorem vo1_beebook_R1 :
    traceReplayTask (req1Train1Trace .R1 (beebookPath .R1))
      (fun s ↦ .R1 ∉ s.resrt) train1BeebookMachine ∧
    traceReplayTask (req1Train0Trace .R1 (beebookPath .R1))
      (fun s ↦ .R1 ∉ s.resrt) train0BeebookMachine :=
  ⟨(train1_req1_vo11_and_vo1 beebookCtx (beebook_isRoutePath .R1)).2.1,
   (train1_req1_vo11_and_vo1 beebookCtx (beebook_isRoutePath .R1)).2.2⟩

/-- Concrete VO1 / VO1.1 witness on `train_1_beebook` and `train_0_beebook` for Route 8. -/
theorem vo1_beebook_R8 :
    traceReplayTask (req1Train1Trace .R8 (beebookPath .R8))
      (fun s ↦ .R8 ∉ s.resrt) train1BeebookMachine ∧
    traceReplayTask (req1Train0Trace .R8 (beebookPath .R8))
      (fun s ↦ .R8 ∉ s.resrt) train0BeebookMachine :=
  ⟨(train1_req1_vo11_and_vo1 beebookCtx (beebook_isRoutePath .R8)).2.1,
   (train1_req1_vo11_and_vo1 beebookCtx (beebook_isRoutePath .R8)).2.2⟩

/-- **REQ2 / VO2 Concurrent Non-Conflicting Route Traversal Theorem** (`main.tex:646-686`):
For any two non-conflicting routes `r₁, r₂` with finite paths `bs₁, bs₂`, `train_1` has an
execution (`occupyRouteTrace r₁ bs₁ ++ occupyRouteTrace r₂ bs₂`) reaching a state where both routes
are simultaneously formed and every block of both routes is simultaneously occupied
(`routeBlocks r₁ ∪ routeBlocks r₂ ⊆ occ`, matching the VO2 postcondition of Fig. 10–11,
`main.tex:677-686`), followed by vacating and freeing both routes cleanly. -/
theorem train1_vo2_concurrent_nonConflicting {ROUTES : Type u} {BLOCKS : Type v}
    (ctx : TrainCtx0 ROUTES BLOCKS) {r₁ r₂ : ROUTES} {bs₁ bs₂ : List BLOCKS}
    (hnc : ctx.NonConflicting r₁ r₂)
    (hpath₁ : ctx.IsRoutePath r₁ bs₁) (hpath₂ : ctx.IsRoutePath r₂ bs₂) :
    traceReplayTask (occupyRouteTrace r₁ bs₁ ++ occupyRouteTrace r₂ bs₂)
      (fun s ↦ r₁ ∈ s.frm ∧ r₂ ∈ s.frm ∧
        ctx.routeBlocks r₁ ∪ ctx.routeBlocks r₂ ⊆ s.occ)
      (train1Machine ctx) ∧
    traceReplayTask
      (occupyRouteTrace r₁ bs₁ ++ occupyRouteTrace r₂ bs₂ ++
        vacateRouteTrace r₁ bs₁ ++ vacateRouteTrace r₂ bs₂)
      (fun s ↦ r₁ ∉ s.resrt ∧ r₂ ∉ s.resrt ∧ s.occ = ∅)
      (train1Machine ctx) := by
  have hne : r₁ ≠ r₂ := ctx.nonConflicting_ne hnc
  have hdisj₁₂ : ∀ b, (b, r₂) ∈ ctx.rtbl → (b, r₁) ∉ ctx.rtbl := fun b hb₂ hb₁ ↦
    (ctx.nonConflicting_iff r₁ r₂).mp hnc b ⟨hb₁, hb₂⟩
  let s₀ := train1InitState ROUTES BLOCKS
  have hinit₀ : s₀ ∈ (train1Machine ctx).init := (train1Machine_init ctx s₀).mpr rfl
  have hinv₀_m : s₀ ∈ (train1Machine ctx).inv := (train1Machine ctx).init_inv s₀ hinit₀
  have hinv₀ : Train1Inv ctx s₀ := (train1Machine_inv ctx s₀).mp hinv₀_m
  -- Occupy route r₁
  obtain ⟨s₁, hmtr₁, hresrt₁, hresbl₁, hrs_on₁, _, hocc₁, hfrm₁, hlbt₁, _⟩ :=
    train1_exec_occupyRoute hinv₀ hpath₁ (by simp [s₀])
      (fun _ _ ↦ by simp [s₀])
  have hinv₁ : Train1Inv ctx s₁ :=
    (train1Machine_inv ctx s₁).mp
      (LTS.mtrInv_of_trInv (train1Machine ctx).tr_inv s₀ (occupyRouteTrace r₁ bs₁) s₁ hmtr₁ hinv₀_m)
  -- Occupy route r₂ concurrently
  have hnres₂ : r₂ ∉ s₁.resrt := by
    rw [hresrt₁]
    rintro (h | h)
    · exact h
    · exact hne h.symm
  have hdisj₂ : ∀ b, (b, r₂) ∈ ctx.rtbl → b ∉ s₁.resbl := by
    intro b hb₂ hres
    rw [hresbl₁] at hres
    rcases hres with h | h
    · exact h
    · exact hdisj₁₂ b hb₂ h
  obtain ⟨s₂, hmtr₂, _, _, hrs_on₂, hrs_off₂, hocc₂, hfrm₂, hlbt₂, _⟩ :=
    train1_exec_occupyRoute hinv₁ hpath₂ hnres₂ hdisj₂
  have hmtr₁₂ : (train1Machine ctx).lts.MTr s₀
      (occupyRouteTrace r₁ bs₁ ++ occupyRouteTrace r₂ bs₂) s₂ :=
    LTS.MTr.comp (train1Machine ctx).lts hmtr₁ hmtr₂
  have hinv₂ : Train1Inv ctx s₂ :=
    (train1Machine_inv ctx s₂).mp
      (LTS.mtrInv_of_trInv (train1Machine ctx).tr_inv s₀ _ s₂ hmtr₁₂ hinv₀_m)
  have hocc₂_sub : ctx.routeBlocks r₁ ∪ ctx.routeBlocks r₂ ⊆ s₂.occ := by
    intro b hb
    rw [hocc₂, hocc₁]
    rcases hb with h₁ | h₂
    · exact Or.inl (Or.inr h₁)
    · exact Or.inr h₂
  have hpost₁₂ : r₁ ∈ s₂.frm ∧ r₂ ∈ s₂.frm ∧
      ctx.routeBlocks r₁ ∪ ctx.routeBlocks r₂ ⊆ s₂.occ :=
    ⟨hfrm₂ ▸ Or.inl (hfrm₁ ▸ Or.inr rfl), hfrm₂ ▸ Or.inr rfl, hocc₂_sub⟩
  -- Vacate route r₁
  have hrs_r₁_at_s₂ : ∀ b, (b, r₁) ∈ ctx.rtbl → s₂.rsrtbl b = some r₁ := by
    intro b hb₁
    have hnb₂ : (b, r₂) ∉ ctx.rtbl := fun hb₂ ↦ hdisj₁₂ b hb₂ hb₁
    rw [hrs_off₂ b hnb₂, hrs_on₁ b hb₁]
  have hfst₁_ne_fst₂ : ctx.fst r₁ ≠ ctx.fst r₂ :=
    fun heq ↦ hdisj₁₂ (ctx.fst r₂) (ctx.axm7 r₂) (heq ▸ ctx.axm7 r₁)
  have hother_nlbt₁ : ∀ b, (b, r₁) ∈ ctx.rtbl → b ≠ ctx.fst r₁ → b ∉ s₂.lbt := by
    intro b hb₁ hne₁ hmem
    rw [hlbt₂, hlbt₁] at hmem
    rcases hmem with (h | rfl) | rfl
    · exact h
    · exact hne₁ rfl
    · exact hdisj₁₂ (ctx.fst r₂) (ctx.axm7 r₂) hb₁
  obtain ⟨s₃, hmtr₃, hresrt₃, _, _, hrs_other₃, hocc₃, _, hfrm₃, hlbt₃⟩ :=
    train1_exec_vacateRoute hinv₂ hpath₁ hpost₁₂.1 hrs_r₁_at_s₂
      (fun b hb₁ ↦ hocc₂_sub (Or.inl hb₁))
      (hlbt₂ ▸ Or.inl (hlbt₁ ▸ Or.inr rfl)) hother_nlbt₁
  have hmtr₁₂₃ : (train1Machine ctx).lts.MTr s₀
      (occupyRouteTrace r₁ bs₁ ++ occupyRouteTrace r₂ bs₂ ++ vacateRouteTrace r₁ bs₁) s₃ :=
    LTS.MTr.comp (train1Machine ctx).lts hmtr₁₂ hmtr₃
  have hinv₃ : Train1Inv ctx s₃ :=
    (train1Machine_inv ctx s₃).mp
      (LTS.mtrInv_of_trInv (train1Machine ctx).tr_inv s₀ _ s₃ hmtr₁₂₃ hinv₀_m)
  -- Vacate route r₂
  have hfrm₂_s₃ : r₂ ∈ s₃.frm := hfrm₃ ▸ ⟨hpost₁₂.2.1, hne.symm⟩
  have hrs_r₂_at_s₃ : ∀ b, (b, r₂) ∈ ctx.rtbl → s₃.rsrtbl b = some r₂ := by
    intro b hb₂
    rw [hrs_other₃ b (hdisj₁₂ b hb₂), hrs_on₂ b hb₂]
  have hocc_r₂_at_s₃ : ∀ b, (b, r₂) ∈ ctx.rtbl → b ∈ s₃.occ := by
    intro b hb₂
    rw [hocc₃]
    exact ⟨hocc₂_sub (Or.inr hb₂), hdisj₁₂ b hb₂⟩
  have hfst₂_lbt : ctx.fst r₂ ∈ s₃.lbt :=
    hlbt₃ ▸ ⟨hlbt₂ ▸ Or.inr rfl, hfst₁_ne_fst₂.symm⟩
  have hother_nlbt₂ : ∀ b, (b, r₂) ∈ ctx.rtbl → b ≠ ctx.fst r₂ → b ∉ s₃.lbt := by
    intro b _ hne₂ hmem
    rw [hlbt₃, hlbt₂, hlbt₁] at hmem
    rcases hmem with ⟨(h | rfl) | rfl, hnb₁⟩
    · exact h
    · exact hnb₁ rfl
    · exact hne₂ rfl
  obtain ⟨s₄, hmtr₄, hresrt₄, _, _, _, hocc₄, _, _, _⟩ :=
    train1_exec_vacateRoute hinv₃ hpath₂ hfrm₂_s₃ hrs_r₂_at_s₃ hocc_r₂_at_s₃
      hfst₂_lbt hother_nlbt₂
  have hmtr₁₂₃₄ := LTS.MTr.comp (train1Machine ctx).lts hmtr₁₂₃ hmtr₄
  have hocc₄_empty : s₄.occ = ∅ := by
    rw [hocc₄, hocc₃, hocc₂, hocc₁]
    ext x
    simp only [s₀, train1InitState_occ, Set.mem_sdiff, Set.mem_union, Set.mem_empty_iff_false,
      false_or, iff_false]
    tauto
  refine ⟨(traceReplayTask_iff _ _ _).mpr ⟨s₀, s₂, hinit₀, hmtr₁₂, hpost₁₂⟩,
    (traceReplayTask_iff _ _ _).mpr ⟨s₀, s₄, hinit₀, hmtr₁₂₃₄, ?_, ?_, hocc₄_empty⟩⟩
  · rw [hresrt₄, hresrt₃]; simp
  · rw [hresrt₄]; simp

/-- Concrete VO2 witness on `train_1_beebook` for Route 2 and Route 5 (Fig. 10–11,
`main.tex:651, 677-686`): simultaneously occupies all 7 blocks of `R2` and all 5 blocks of `R5`,
then cleanly vacates and frees both routes. -/
theorem vo2_beebook_R2_R5 :
    traceReplayTask
      (occupyRouteTrace .R2 (beebookPath .R2) ++ occupyRouteTrace .R5 (beebookPath .R5))
      (fun s ↦ .R2 ∈ s.frm ∧ .R5 ∈ s.frm ∧
        beebookCtx.routeBlocks .R2 ∪ beebookCtx.routeBlocks .R5 ⊆ s.occ)
      train1BeebookMachine ∧
    traceReplayTask
      (occupyRouteTrace .R2 (beebookPath .R2) ++ occupyRouteTrace .R5 (beebookPath .R5) ++
        vacateRouteTrace .R2 (beebookPath .R2) ++ vacateRouteTrace .R5 (beebookPath .R5))
      (fun s ↦ .R2 ∉ s.resrt ∧ .R5 ∉ s.resrt ∧ s.occ = ∅)
      train1BeebookMachine :=
  train1_vo2_concurrent_nonConflicting beebookCtx beebook_nonConflicting_R2_R5
    (beebook_isRoutePath .R2) (beebook_isRoutePath .R5)

/-- Concrete VO2 witness on `train_1_beebook` for Route 1 and Route 10 (`main.tex:651`). -/
theorem vo2_beebook_R1_R10 :
    traceReplayTask
      (occupyRouteTrace .R1 (beebookPath .R1) ++ occupyRouteTrace .R10 (beebookPath .R10))
      (fun s ↦ .R1 ∈ s.frm ∧ .R10 ∈ s.frm ∧
        beebookCtx.routeBlocks .R1 ∪ beebookCtx.routeBlocks .R10 ⊆ s.occ)
      train1BeebookMachine :=
  (train1_vo2_concurrent_nonConflicting beebookCtx beebook_nonConflicting_R1_R10
    (beebook_isRoutePath .R1) (beebook_isRoutePath .R10)).1

end Papers.arxiv_2205_08988
