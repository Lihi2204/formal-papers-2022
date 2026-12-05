module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.MirrorMazePolyTimeDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Multi-Tape Turing Machine Polynomial-Time Computability for Mirror Mazes (Lemma 6 & Theorem 7)

This module completes the formal multi-tape Turing-machine polynomial-time computability proofs
(`Turing.MultiTapeTM.ComputableInPolyTime`) under canonical binary encodings for:

* `mazeToPartialIET` (**Lemma 6**, `lem:equiv-partial`): constructing the equivalent partial
  integer IET on `[0, M)` with `O(n)` bands from an octagonal mirror maze in time polynomial in
  the binary input length.
* `solveMirrorMaze` (**Theorem 7**, Main Result): determining the exact eventual fate of a light
  ray in an octagonal mirror maze in time polynomial in the binary input length (composing
  `mazeToPartialIET_polyTime`, `solvePartialIET_polyTime`, and `decodeMazeExit_polyTime`).

## Main results

* `Papers.arxiv_2206_11413.mazeToPartialIET_polyTime`: multi-tape TM polynomial-time
  computability of `mazeToPartialIET` (**Lemma 6**).
* `Papers.arxiv_2206_11413.solveMirrorMaze_polyTime`: multi-tape TM polynomial-time
  computability of `solveMirrorMaze` (**Theorem 7**).
-/

namespace Papers.arxiv_2206_11413

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

/-! ### Critical Points, Band Builders, and Lemma 6 Polynomial-Time Construction -/

private theorem critPoints_polyTime :
    ComputableInPolyTime
      (fun p : (List OctSegment × (ℤ × ℤ)) × Bool => critPoints p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encOctSegment) encIntPair) encBool) (encList encIntPair) := by
  let encIn := encPair (encPair (encList encOctSegment) encIntPair) encBool
  have hsegs := (fst (encList encOctSegment) encIntPair).comp
    (fst (encPair (encList encOctSegment) encIntPair) encBool)
  have hst := (snd (encList encOctSegment) encIntPair).comp
    (fst (encPair (encList encOctSegment) encIntPair) encBool)
  have hcs := snd (encPair (encList encOctSegment) encIntPair) encBool
  have heps : ComputableInPolyTime
      (fun s : OctSegment => [s.startPt, s.endPt]) encOctSegment (encList encIntPair) :=
    listCons_polyTime encOctSegment_startPt
      (listCons_polyTime octSegment_endPt_polyTime
        (const (encIn := encOctSegment) (encOut := encList encIntPair) []))
  have hpart1 : ComputableInPolyTime
      (fun p : (List OctSegment × (ℤ × ℤ)) × Bool =>
        p.1.1.flatMap fun s => [s.startPt, s.endPt])
      encIn (encList encIntPair) := by
    have hf := heps.comp (snd encIn encOctSegment)
    dsimp only [Function.comp_def] at hf
    exact flatMapWithInput (encIn := encIn) (f := fun _ s => [s.startPt, s.endPt]) hsegs hf
  have hpart2 := ite hcs
    (listCons_polyTime hst (const (encIn := encIn) (encOut := encList encIntPair) []))
    (const (encIn := encIn) (encOut := encList encIntPair) [])
  exact listAppend_polyTime hpart1 hpart2

private theorem list_filterMap_eq_flatMap {α β : Type*} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => Option.elim (f a) [] fun b => [b] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.flatMap_cons]
    cases f a <;> simp [ih]

private theorem dirSplitPairs_polyTime :
    ComputableInPolyTime
      (fun p : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4 =>
        dirSplitPairs p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
      (encList (encPair encNat encIntBin)) := by
  let encIn := encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4
  have hp1 := fst (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4
  have hg := snd (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4
  have hp11 := (fst (encPair encIntPair (encList encOctSegment)) encIntPair).comp hp1
  have hv0 := (fst encIntPair (encList encOctSegment)).comp hp11
  have hsegs := (snd encIntPair (encList encOctSegment)).comp hp11
  have hst := (snd (encPair encIntPair (encList encOctSegment)) encIntPair).comp hp1
  have hv := d4_act_polyTime.comp (hg.prod hv0)
  have hcs := decide_eq' hv hv0
  have hcrits := critPoints_polyTime.comp ((hsegs.prod hst).prod hcs)
  dsimp only [Function.comp_def] at hcrits
  have hbody : ComputableInPolyTime
      (fun q : ((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℤ × ℤ) =>
        let v := q.1.2.act q.1.1.1.1
        let cs := decide (v = q.1.1.1.1)
        Option.elim
          (shootRayExact q.1.1.1.2 q.1.1.2 cs (RatPt.ofInt q.2) (-v.1, -v.2))
          []
          (fun hc =>
            if (hitKindToTuple hc.kind).1.1 = false ∧ (hitKindToTuple hc.kind).1.2 = false then
              [((hitKindToTuple hc.kind).2.1, kappaInt q.1.1.1.1 q.1.2 q.2)]
            else []))
      (encPair encIn encIntPair) (encList (encPair encNat encIntBin)) := by
    let encB := encPair encIn encIntPair
    have qp := fst encIn encIntPair
    have qe := snd encIn encIntPair
    have qv0 := hv0.comp qp
    have qsegs := hsegs.comp qp
    have qst := hst.comp qp
    have qg := hg.comp qp
    have qv := d4_act_polyTime.comp (qg.prod qv0)
    have qcs := decide_eq' qv qv0
    have qnv := (intBin_neg.comp ((fst encIntBin encIntBin).comp qv)).prod
      (intBin_neg.comp ((snd encIntBin encIntBin).comp qv))
    have hsh := shootRayExact_polyTime.comp
      (((qsegs.prod qst).prod qcs).prod ((ratPt_ofInt_polyTime.comp qe).prod qnv))
    have hoptBody : ComputableInPolyTime
        (fun r : (((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℤ × ℤ)) × HitCandidate =>
          if (hitKindToTuple r.2.kind).1.1 = false ∧ (hitKindToTuple r.2.kind).1.2 = false then
            [((hitKindToTuple r.2.kind).2.1, kappaInt r.1.1.1.1.1 r.1.1.2 r.1.2)]
          else [])
        (encPair encB encHitCandidate) (encList (encPair encNat encIntBin)) := by
      let encC := encPair encB encHitCandidate
      have r1 := fst encB encHitCandidate
      have rhc := snd encB encHitCandidate
      have rtup := encHitKind_unpack.comp (encHitCandidate_kind.comp rhc)
      have rtag := (fst (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup
      have ridx := (fst encNat encIntPair).comp
        ((snd (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup)
      have hisSeg := decide_and
        (decide_eq' ((fst encBool encBool).comp rtag)
          (const (encIn := encC) (encOut := encBool) false))
        (decide_eq' ((snd encBool encBool).comp rtag)
          (const (encIn := encC) (encOut := encBool) false))
      have rkap := kappaInt_polyTime.comp (((qv0.comp r1).prod (qg.comp r1)).prod (qe.comp r1))
      exact ite_decide hisSeg
        (listCons_polyTime (ridx.prod rkap)
          (const (encIn := encC) (encOut := encList (encPair encNat encIntBin)) []))
        (const (encIn := encC) (encOut := encList (encPair encNat encIntBin)) [])
    exact optionElimWithInput
      (body := fun (q : ((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℤ × ℤ))
          (hc : HitCandidate) =>
        if (hitKindToTuple hc.kind).1.1 = false ∧ (hitKindToTuple hc.kind).1.2 = false then
          [((hitKindToTuple hc.kind).2.1, kappaInt q.1.1.1.1 q.1.2 q.2)]
        else [])
      hsh (const (encIn := encB) (encOut := encList (encPair encNat encIntBin)) []) hoptBody
  have hres := flatMapWithInput (encIn := encIn)
    (f := fun (p : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) (e : ℤ × ℤ) =>
      let v := p.2.act p.1.1.1
      let cs := decide (v = p.1.1.1)
      Option.elim (shootRayExact p.1.1.2 p.1.2 cs (RatPt.ofInt e) (-v.1, -v.2)) [] fun hc =>
        if (hitKindToTuple hc.kind).1.1 = false ∧ (hitKindToTuple hc.kind).1.2 = false then
          [((hitKindToTuple hc.kind).2.1, kappaInt p.1.1.1 p.2 e)]
        else [])
    hcrits hbody
  have heq : (fun p : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4 =>
      (critPoints p.1.1.2 p.1.2 (decide (p.2.act p.1.1.1 = p.1.1.1))).flatMap fun e =>
        let v := p.2.act p.1.1.1
        let cs := decide (v = p.1.1.1)
        Option.elim (shootRayExact p.1.1.2 p.1.2 cs (RatPt.ofInt e) (-v.1, -v.2)) [] fun hc =>
          if (hitKindToTuple hc.kind).1.1 = false ∧ (hitKindToTuple hc.kind).1.2 = false then
            [((hitKindToTuple hc.kind).2.1, kappaInt p.1.1.1 p.2 e)]
          else []) =
      fun p => dirSplitPairs p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    funext ⟨⟨⟨v₀, segs⟩, st⟩, g⟩
    rw [dirSplitPairs_eq]
    dsimp only
    rw [list_filterMap_eq_flatMap]
    congr 1; funext e
    rcases hsh_e : shootRayExact segs st (decide (g.act v₀ = v₀)) (RatPt.ofInt e)
      (-(g.act v₀).1, -(g.act v₀).2) with _ | ⟨tn, td, tk⟩
    · rfl
    · cases tk <;>
        simp [hitKindToTuple_segInterior, hitKindToTuple_endpoint, hitKindToTuple_startPt]
  rwa [heq] at hres

private theorem bandForGap_polyTime :
    ComputableInPolyTime
      (fun p : (((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℕ × OctSegment)) × (ℤ × ℤ) =>
        bandForGap p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.2.1 p.1.2.2 p.1.1.2 p.2)
      (encPair
        (encPair
          (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
          (encPair encNat encOctSegment))
        encIntPair)
      (encList encBand) := by
  let encCtx := encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4
  let encP1 := encPair encCtx (encPair encNat encOctSegment)
  let encIn := encPair encP1 encIntPair
  have hp1 := fst encP1 encIntPair
  have hgap := snd encP1 encIntPair
  have hctx := (fst encCtx (encPair encNat encOctSegment)).comp hp1
  have his := (snd encCtx (encPair encNat encOctSegment)).comp hp1
  have hi := (fst encNat encOctSegment).comp his
  have hs := (snd encNat encOctSegment).comp his
  have hctx1 := (fst (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4).comp
    hctx
  have hg := (snd (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4).comp hctx
  have hctx11 := (fst (encPair encIntPair (encList encOctSegment)) encIntPair).comp hctx1
  have hv0 := (fst encIntPair (encList encOctSegment)).comp hctx11
  have hsegs := (snd encIntPair (encList encOctSegment)).comp hctx11
  have hst := (snd (encPair encIntPair (encList encOctSegment)) encIntPair).comp hctx1
  have ha := (fst encIntBin encIntBin).comp hgap
  have hb := (snd encIntBin encIntBin).comp hgap
  have hκs := intBin_add' ha (const (encIn := encIn) (encOut := encIntBin) 1)
  have hv := d4_act_polyTime.comp (hg.prod hv0)
  have hcs := decide_eq' hv hv0
  have hq := segPtOfKappa_polyTime.comp (((hv0.prod hs).prod hg).prod hκs)
  have hsh := shootRayExact_polyTime.comp (((hsegs.prod hst).prod hcs).prod (hq.prod hv))
  have hoptBody : ComputableInPolyTime
      (fun r : ((((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℕ × OctSegment)) ×
          (ℤ × ℤ)) × HitCandidate =>
        let ctx := r.1.1.1
        let v₀ := ctx.1.1.1
        let segs := ctx.1.1.2
        let g := ctx.2
        let i := r.1.1.2.1
        let s := r.1.1.2.2
        let a := r.1.2.1
        let b := r.1.2.2
        let v := g.act v₀
        let tup := hitKindToTuple r.2.kind
        if tup.1.1 = false ∧ tup.1.2 = false then
          let j := tup.2.1
          if j < segs.length then
            let s₂ := segs.getD (min segs.length j) defaultOctSegment
            if s₂.isReflectiveFor v then
              let g' := s₂.kind.toD4.mul g
              let shift := kappaReflectShift v₀ s₂.mirror g
              let κ₂ := a + 1 + shift
              let srcStart := blockBase v₀ segs i g + (a - segKappaLo v₀ s g).toNat
              let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
              let len := (b - a - 1).toNat
              [Band.mk srcStart tgtStart len]
            else []
          else []
        else [])
      (encPair encIn encHitCandidate) (encList encBand) := by
    let encR := encPair encIn encHitCandidate
    have r1 := fst encIn encHitCandidate
    have rhc := snd encIn encHitCandidate
    have rv0 := hv0.comp r1
    have rsegs := hsegs.comp r1
    have rg := hg.comp r1
    have ri := hi.comp r1
    have rs := hs.comp r1
    have ra := ha.comp r1
    have rb := hb.comp r1
    have rv := d4_act_polyTime.comp (rg.prod rv0)
    have rtup := encHitKind_unpack.comp (encHitCandidate_kind.comp rhc)
    have rtag := (fst (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup
    have rj := (fst encNat encIntPair).comp
      ((snd (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup)
    have hisSeg := decide_and
      (decide_eq' ((fst encBool encBool).comp rtag)
        (const (encIn := encR) (encOut := encBool) false))
      (decide_eq' ((snd encBool encBool).comp rtag)
        (const (encIn := encR) (encOut := encBool) false))
    have rlenU := (length_list encOctSegment).comp rsegs
    have rlenB := unary_to_binary.comp rlenU
    have rjU := binary_min_unary' rlenU rj
    have rs2 := listGetDWithInput rsegs rjU defaultOctSegment
    have rg' := d4_mul_polyTime.comp
      ((mirrorKind_toD4_polyTime.comp (encOctSegment_kind.comp rs2)).prod rg)
    have rshift := kappaReflectShift_polyTime.comp ((rv0.prod rs2).prod rg)
    have rκ2 := intBin_add' (intBin_add' ra (const (encIn := encR) (encOut := encIntBin) 1)) rshift
    have rsrc := binary_add'
      (blockBase_polyTime.comp (((rv0.prod rsegs).prod ri).prod rg))
      (intBin_toNat.comp (intBin_sub' ra (segKappaLo_polyTime.comp ((rv0.prod rs).prod rg))))
    have rtgt := binary_add'
      (blockBase_polyTime.comp (((rv0.prod rsegs).prod rj).prod rg'))
      (intBin_toNat.comp (intBin_sub'
        (intBin_sub' rκ2 (segKappaLo_polyTime.comp ((rv0.prod rs2).prod rg')))
        (const (encIn := encR) (encOut := encIntBin) 1)))
    have rlen := intBin_toNat.comp
      (intBin_sub' (intBin_sub' rb ra) (const (encIn := encR) (encOut := encIntBin) 1))
    have hnil : ComputableInPolyTime
        (fun _ : ((((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℕ × OctSegment)) ×
            (ℤ × ℤ)) × HitCandidate => ([] : List Band))
        encR (encList encBand) := const []
    have hout := ite_decide hisSeg
      (ite_decide (binary_lt' rj rlenB)
        (ite (octSegment_isReflectiveFor_polyTime.comp (rs2.prod rv))
          (listCons_polyTime (encBand_mk rsrc rtgt rlen) hnil) hnil)
        hnil)
      hnil
    dsimp only [Function.comp_def] at hout
    exact hout
  have helim := optionElimWithInput
    (body := fun (p : (((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℕ × OctSegment)) ×
        (ℤ × ℤ)) (hc : HitCandidate) =>
      let ctx := p.1.1
      let v₀ := ctx.1.1.1
      let segs := ctx.1.1.2
      let g := ctx.2
      let i := p.1.2.1
      let s := p.1.2.2
      let a := p.2.1
      let b := p.2.2
      let v := g.act v₀
      let tup := hitKindToTuple hc.kind
      if tup.1.1 = false ∧ tup.1.2 = false then
        let j := tup.2.1
        if j < segs.length then
          let s₂ := segs.getD (min segs.length j) defaultOctSegment
          if s₂.isReflectiveFor v then
            let g' := s₂.kind.toD4.mul g
            let shift := kappaReflectShift v₀ s₂.mirror g
            let κ₂ := a + 1 + shift
            let srcStart := blockBase v₀ segs i g + (a - segKappaLo v₀ s g).toNat
            let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
            let len := (b - a - 1).toNat
            [Band.mk srcStart tgtStart len]
          else []
        else []
      else [])
    hsh (const (encIn := encIn) (encOut := encList encBand) []) hoptBody
  have hres := ite_decide (intBin_lt' hκs hb) helim
    (const (encIn := encIn) (encOut := encList encBand) [])
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : (((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × (ℕ × OctSegment)) ×
        (ℤ × ℤ) =>
      if p.2.1 + 1 < p.2.2 then
        Option.elim
          (shootRayExact p.1.1.1.1.2 p.1.1.1.2 (decide (p.1.1.2.act p.1.1.1.1.1 = p.1.1.1.1.1))
            (segPtOfKappa p.1.1.1.1.1 p.1.2.2 p.1.1.2 (p.2.1 + 1)) (p.1.1.2.act p.1.1.1.1.1))
          []
          (fun hc =>
            let tup := hitKindToTuple hc.kind
            if tup.1.1 = false ∧ tup.1.2 = false then
              let j := tup.2.1
              if j < p.1.1.1.1.2.length then
                let s₂ := p.1.1.1.1.2.getD (min p.1.1.1.1.2.length j) defaultOctSegment
                if s₂.isReflectiveFor (p.1.1.2.act p.1.1.1.1.1) then
                  let g' := s₂.kind.toD4.mul p.1.1.2
                  let shift := kappaReflectShift p.1.1.1.1.1 s₂.mirror p.1.1.2
                  let κ₂ := p.2.1 + 1 + shift
                  let srcStart :=
                    blockBase p.1.1.1.1.1 p.1.1.1.1.2 p.1.2.1 p.1.1.2 +
                      (p.2.1 - segKappaLo p.1.1.1.1.1 p.1.2.2 p.1.1.2).toNat
                  let tgtStart :=
                    blockBase p.1.1.1.1.1 p.1.1.1.1.2 j g' +
                      (κ₂ - segKappaLo p.1.1.1.1.1 s₂ g' - 1).toNat
                  let len := (p.2.2 - p.2.1 - 1).toNat
                  [Band.mk srcStart tgtStart len]
                else []
              else []
            else [])
      else []) =
      fun p => bandForGap p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.2.1 p.1.2.2 p.1.1.2 p.2 := by
    funext ⟨⟨⟨⟨⟨v₀, segs⟩, st⟩, g⟩, ⟨i, s⟩⟩, ⟨a, b⟩⟩
    rw [bandForGap_eq]
    by_cases hlt : a + 1 < b
    · simp only [hlt, ↓reduceIte]
      generalize hsh_g : shootRayExact segs st (decide (g.act v₀ = v₀))
        (segPtOfKappa v₀ s g (a + 1)) (g.act v₀) = opt
      cases opt with
      | none => rfl
      | some hc =>
        rcases hc with ⟨tn, td, tk⟩
        cases tk with
        | segInterior j =>
          simp only [Option.elim, hitKindToTuple_segInterior, and_self, ↓reduceIte,
            list_getElem?_eq_if_getD segs j defaultOctSegment]
          by_cases hj : j < segs.length <;> simp only [hj, ↓reduceIte]; rfl
        | endpoint _ => simp [hitKindToTuple_endpoint]
        | startPt => simp [hitKindToTuple_startPt]
    · simp only [hlt, ↓reduceIte]
  rwa [heq] at hres

private theorem bandsForSegDir_polyTime :
    ComputableInPolyTime
      (fun p : (((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × List (ℕ × ℤ)) ×
          (ℕ × OctSegment) =>
        bandsForSegDir p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair
        (encPair
          (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
          (encList (encPair encNat encIntBin)))
        (encPair encNat encOctSegment))
      (encList encBand) := by
  let encCtx := encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4
  let encP1 := encPair encCtx (encList (encPair encNat encIntBin))
  let encIn := encPair encP1 (encPair encNat encOctSegment)
  have hp1 := fst encP1 (encPair encNat encOctSegment)
  have his := snd encP1 (encPair encNat encOctSegment)
  have hctx := (fst encCtx (encList (encPair encNat encIntBin))).comp hp1
  have hpairs := (snd encCtx (encList (encPair encNat encIntBin))).comp hp1
  have hi := (fst encNat encOctSegment).comp his
  have hs := (snd encNat encOctSegment).comp his
  have hctx1 := (fst (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4).comp
    hctx
  have hg := (snd (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4).comp hctx
  have hctx11 := (fst (encPair encIntPair (encList encOctSegment)) encIntPair).comp hctx1
  have hv0 := (fst encIntPair (encList encOctSegment)).comp hctx11
  have hst := segStep_polyTime.comp ((hv0.prod hs).prod hg)
  have hlo := segKappaLo_polyTime.comp ((hv0.prod hs).prod hg)
  have hhi := segKappaHi_polyTime.comp ((hv0.prod hs).prod hg)
  dsimp only [Function.comp_def] at hpairs hi hs hctx hg hv0 hst hlo hhi
  have hfTest := decide_eq'
    ((fst encNat encIntBin).comp (snd encIn (encPair encNat encIntBin)))
    (hi.comp (fst encIn (encPair encNat encIntBin)))
  dsimp only [Function.comp_def] at hfTest
  have hfilt := filterWithInput (encIn := encIn) (test := fun p x => decide (x.1 = p.2.1))
    hpairs hfTest
  have hraw := mapWith
    ((snd encNat encIntBin).comp (snd encIn (encPair encNat encIntBin)))
    (id' (encIn := encIn)) hfilt
  dsimp only [Function.comp_def] at hraw
  have hsorted := sortDedupInt_polyTime.comp hraw
  dsimp only [Function.comp_def] at hsorted
  have hsTest := decide_and
    (intBin_lt' (hlo.comp (fst encIn encIntBin)) (snd encIn encIntBin))
    (intBin_lt' (snd encIn encIntBin) (hhi.comp (fst encIn encIntBin)))
  dsimp only [Function.comp_def] at hsTest
  have hsplits := filterWithInput (encIn := encIn)
    (test := fun p κ =>
      decide (segKappaLo p.1.1.1.1.1 p.2.2 p.1.1.2 < κ ∧ κ < segKappaHi p.1.1.1.1.1 p.2.2 p.1.1.2))
    hsorted hsTest
  have hgaps := gapIntervals_polyTime.comp ((hlo.prod hhi).prod hsplits)
  dsimp only [Function.comp_def] at hgaps
  have hfb := bandForGap_polyTime.comp
    (((hctx.prod his).comp (fst encIn encIntPair)).prod (snd encIn encIntPair))
  dsimp only [Function.comp_def] at hfb
  have hbands := flatMapWithInput (encIn := encIn)
    (f := fun p g => bandForGap p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.2.1 p.2.2 p.1.1.2 g)
    hgaps hfb
  exact ite_decide (decide_eq' hst (const (encIn := encIn) (encOut := encNat) 0))
    (const (encIn := encIn) (encOut := encList encBand) [])
    hbands

private theorem bandsForDirAux_eq_flatMap (v₀ : ℤ × ℤ) (segs : List OctSegment) (st : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) :
    ∀ (l : List OctSegment) (base : ℕ),
      bandsForDirAux v₀ segs st g pairs base l =
        (l.zipIdx base).flatMap fun q => bandsForSegDir v₀ segs st g pairs q.2 q.1 := by
  intro l
  induction l with
  | nil => intro base; rfl
  | cons s rest ih =>
    intro base
    simp only [bandsForDirAux_cons, List.zipIdx_cons, List.flatMap_cons]
    rw [ih (base + 1)]

private theorem bandsForDirZip_polyTime :
    ComputableInPolyTime
      (fun p : ((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × List (ℕ × ℤ) =>
        p.1.1.1.2.zipIdx)
      (encPair
        (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
        (encList (encPair encNat encIntBin)))
      (encList (encPair encOctSegment encUnary)) := by
  have hctx := fst
    (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
    (encList (encPair encNat encIntBin))
  have hsegs := (snd encIntPair (encList encOctSegment)).comp
    ((fst (encPair encIntPair (encList encOctSegment)) encIntPair).comp
      ((fst (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4).comp hctx))
  dsimp only [Function.comp_def] at hsegs
  have h := (zipIdx encOctSegment).comp hsegs
  dsimp only [Function.comp_def] at h
  exact h

private theorem bandsForDirBody_polyTime :
    ComputableInPolyTime
      (fun q : (((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × List (ℕ × ℤ)) ×
          (OctSegment × ℕ) =>
        bandsForSegDir q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2.2 q.2.1)
      (encPair
        (encPair
          (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
          (encList (encPair encNat encIntBin)))
        (encPair encOctSegment encUnary))
      (encList encBand) := by
  have q1 := fst
    (encPair
      (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
      (encList (encPair encNat encIntBin)))
    (encPair encOctSegment encUnary)
  have q2 := snd
    (encPair
      (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
      (encList (encPair encNat encIntBin)))
    (encPair encOctSegment encUnary)
  have qs := (fst encOctSegment encUnary).comp q2
  have qi := unary_to_binary.comp ((snd encOctSegment encUnary).comp q2)
  dsimp only [Function.comp_def] at qs qi
  have hout := bandsForSegDir_polyTime.comp (q1.prod (qi.prod qs))
  dsimp only [Function.comp_def] at hout
  exact hout

private theorem bandsForDirFlat_polyTime :
    ComputableInPolyTime
      (fun p : ((((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4) × List (ℕ × ℤ) =>
        p.1.1.1.2.zipIdx.flatMap fun q =>
          bandsForSegDir p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 q.2 q.1)
      (encPair
        (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
        (encList (encPair encNat encIntBin)))
      (encList encBand) := by
  have h := flatMapWith bandsForDirBody_polyTime
    (id' (encIn := encPair
      (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
      (encList (encPair encNat encIntBin))))
    bandsForDirZip_polyTime
  dsimp only at h
  exact h

private theorem bandsForDir_polyTime :
    ComputableInPolyTime
      (fun p : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4 =>
        bandsForDir p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) encD4)
      (encList encBand) := by
  have hres := bandsForDirFlat_polyTime.comp (id'.prod dirSplitPairs_polyTime)
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × D4 =>
      p.1.1.2.zipIdx.flatMap fun q =>
        bandsForSegDir p.1.1.1 p.1.1.2 p.1.2 p.2
          (dirSplitPairs p.1.1.1 p.1.1.2 p.1.2 p.2) q.2 q.1) =
      fun p => bandsForDir p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    funext ⟨⟨⟨v₀, segs⟩, st⟩, g⟩
    rw [bandsForDir_eq]
    exact (bandsForDirAux_eq_flatMap v₀ segs st g (dirSplitPairs v₀ segs st g) segs 0).symm
  rwa [heq] at hres

private theorem startBand_polyTime :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ) => startBand p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) (encList encBand) := by
  let encIn := encPair (encPair encIntPair (encList encOctSegment)) encIntPair
  have hp1 := fst (encPair encIntPair (encList encOctSegment)) encIntPair
  have hv0 := (fst encIntPair (encList encOctSegment)).comp hp1
  have hsegs := (snd encIntPair (encList encOctSegment)).comp hp1
  have hst := snd (encPair encIntPair (encList encOctSegment)) encIntPair
  have hsh := shootRayExact_polyTime.comp
    (((hsegs.prod hst).prod (const (encIn := encIn) (encOut := encBool) true)).prod
      ((ratPt_ofInt_polyTime.comp hst).prod hv0))
  have hbody : ComputableInPolyTime
      (fun r : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × HitCandidate =>
        let v₀ := r.1.1.1
        let segs := r.1.1.2
        let st := r.1.2
        let tup := hitKindToTuple r.2.kind
        if tup.1.1 = false ∧ tup.1.2 = false then
          let j := tup.2.1
          if j < segs.length then
            let s₂ := segs.getD (min segs.length j) defaultOctSegment
            if s₂.isReflectiveFor v₀ then
              let g' := s₂.kind.toD4.mul D4.id
              let κ₂ := kappaInt v₀ D4.id st + kappaReflectShift v₀ s₂.mirror D4.id
              let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
              [Band.mk 0 tgtStart 1]
            else []
          else []
        else [])
      (encPair encIn encHitCandidate) (encList encBand) := by
    let encR := encPair encIn encHitCandidate
    have r1 := fst encIn encHitCandidate
    have rhc := snd encIn encHitCandidate
    have rv0 := hv0.comp r1
    have rsegs := hsegs.comp r1
    have rst := hst.comp r1
    have rtup := encHitKind_unpack.comp (encHitCandidate_kind.comp rhc)
    have rtag := (fst (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup
    have rj := (fst encNat encIntPair).comp
      ((snd (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup)
    have hisSeg := decide_and
      (decide_eq' ((fst encBool encBool).comp rtag)
        (const (encIn := encR) (encOut := encBool) false))
      (decide_eq' ((snd encBool encBool).comp rtag)
        (const (encIn := encR) (encOut := encBool) false))
    have rlenU := (length_list encOctSegment).comp rsegs
    have rlenB := unary_to_binary.comp rlenU
    have rjU := binary_min_unary' rlenU rj
    have rs2 := listGetDWithInput rsegs rjU defaultOctSegment
    have hid := const (encIn := encR) (encOut := encD4) D4.id
    have rg' := d4_mul_polyTime.comp
      ((mirrorKind_toD4_polyTime.comp (encOctSegment_kind.comp rs2)).prod hid)
    have rκ2 := intBin_add'
      (kappaInt_polyTime.comp ((rv0.prod hid).prod rst))
      (kappaReflectShift_polyTime.comp ((rv0.prod rs2).prod hid))
    have rtgt := binary_add'
      (blockBase_polyTime.comp (((rv0.prod rsegs).prod rj).prod rg'))
      (intBin_toNat.comp (intBin_sub'
        (intBin_sub' rκ2 (segKappaLo_polyTime.comp ((rv0.prod rs2).prod rg')))
        (const (encIn := encR) (encOut := encIntBin) 1)))
    have hnil : ComputableInPolyTime
        (fun _ : (((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) × HitCandidate => ([] : List Band))
        encR (encList encBand) := const []
    have hout := ite_decide hisSeg
      (ite_decide (binary_lt' rj rlenB)
        (ite (octSegment_isReflectiveFor_polyTime.comp (rs2.prod rv0))
          (listCons_polyTime (encBand_mk (const (encIn := encR) (encOut := encNat) 0) rtgt
            (const (encIn := encR) (encOut := encNat) 1)) hnil) hnil)
        hnil)
      hnil
    dsimp only [Function.comp_def] at hout
    exact hout
  have hres := optionElimWithInput
    (body := fun (p : ((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ)) (hc : HitCandidate) =>
      let v₀ := p.1.1
      let segs := p.1.2
      let st := p.2
      let tup := hitKindToTuple hc.kind
      if tup.1.1 = false ∧ tup.1.2 = false then
        let j := tup.2.1
        if j < segs.length then
          let s₂ := segs.getD (min segs.length j) defaultOctSegment
          if s₂.isReflectiveFor v₀ then
            let g' := s₂.kind.toD4.mul D4.id
            let κ₂ := kappaInt v₀ D4.id st + kappaReflectShift v₀ s₂.mirror D4.id
            let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
            [Band.mk 0 tgtStart 1]
          else []
        else []
      else [])
    hsh (const (encIn := encIn) (encOut := encList encBand) []) hbody
  dsimp only [Function.comp_def] at hres
  have heq : (fun p : ((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ) =>
      Option.elim (shootRayExact p.1.2 p.2 true (RatPt.ofInt p.2) p.1.1) [] fun hc =>
        let tup := hitKindToTuple hc.kind
        if tup.1.1 = false ∧ tup.1.2 = false then
          let j := tup.2.1
          if j < p.1.2.length then
            let s₂ := p.1.2.getD (min p.1.2.length j) defaultOctSegment
            if s₂.isReflectiveFor p.1.1 then
              let g' := s₂.kind.toD4.mul D4.id
              let κ₂ := kappaInt p.1.1 D4.id p.2 + kappaReflectShift p.1.1 s₂.mirror D4.id
              let tgtStart :=
                blockBase p.1.1 p.1.2 j g' + (κ₂ - segKappaLo p.1.1 s₂ g' - 1).toNat
              [Band.mk 0 tgtStart 1]
            else []
          else []
        else []) =
      fun p => startBand p.1.1 p.1.2 p.2 := by
    funext ⟨⟨v₀, segs⟩, st⟩
    rw [startBand_eq]
    generalize hsh_s : shootRayExact segs st true (RatPt.ofInt st) v₀ = opt
    cases opt with
    | none => rfl
    | some hc =>
      rcases hc with ⟨tn, td, tk⟩
      cases tk with
      | segInterior j =>
        simp only [Option.elim, hitKindToTuple_segInterior, and_self, ↓reduceIte,
          list_getElem?_eq_if_getD segs j defaultOctSegment]
        by_cases hj : j < segs.length <;> simp only [hj, ↓reduceIte]; rfl
      | endpoint _ => simp [hitKindToTuple_endpoint]
      | startPt => simp [hitKindToTuple_startPt]
  rwa [heq] at hres

private theorem mazeToPartialIETBands_polyTime :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ) => mazeToPartialIETBands p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPair (encList encOctSegment)) encIntPair) (encList encBand) := by
  let encIn := encPair (encPair encIntPair (encList encOctSegment)) encIntPair
  have hd4 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × List OctSegment) × (ℤ × ℤ) =>
        D4.all.flatMap (bandsForDir p.1.1 p.1.2 p.2))
      encIn (encList encBand) := by
    refine flatMapConst D4.all fun g _ => ?_
    have hg := bandsForDir_polyTime.comp (id'.prod (const (encIn := encIn) (encOut := encD4) g))
    dsimp only [Function.comp_def] at hg
    exact hg
  exact listAppend_polyTime startBand_polyTime hd4

/-- **Lemma 6 (`lem:equiv-partial`) — Multi-Tape TM Polynomial-Time Computability**:
constructing the equivalent partial integer IET `mazeToPartialIET maze` from an octagonal mirror
maze `maze` is computable in polynomial time in the binary representation size of `maze`. -/
theorem mazeToPartialIET_polyTime :
    ComputableInPolyTime mazeToPartialIET encMirrorMaze encPartialIET := by
  have hv0 := primitiveDir_polyTime.comp encMirrorMaze_startDir
  have hsegs := encMirrorMaze_segments
  have hst := encMirrorMaze_startPt
  have hrange := mazeTotalRange_polyTime.comp (hv0.prod hsegs)
  have hbands := mazeToPartialIETBands_polyTime.comp ((hv0.prod hsegs).prod hst)
  refine of_enc_eq (hrange.prod hbands) fun m => ?_
  rw [encPartialIET_apply, mazeToPartialIET_rangeLen, mazeToPartialIET_bands]
  rfl

/-! ### Exit Decoding & Theorem 7 Multi-Tape TM Polynomial-Time Computability -/

private theorem decodeMazeExit_polyTime :
    ComputableInPolyTime (fun p : MirrorMaze × (ℕ × ℕ) => decodeMazeExit p.1 p.2.1 p.2.2)
      (encPair encMirrorMaze (encPair encNat encNat)) encRayFate := by
  let encIn := encPair encMirrorMaze (encPair encNat encNat)
  let encFateTup :=
    encPair (encPair encBool encBool)
      (encPair (encPair encNat encRatPt)
        (encPair encIntPair (encPair encIntPair encNat)))
  have hm := fst encMirrorMaze (encPair encNat encNat)
  have hyk := snd encMirrorMaze (encPair encNat encNat)
  have hy := (fst encNat encNat).comp hyk
  have hk := (snd encNat encNat).comp hyk
  have hv0 := primitiveDir_polyTime.comp (encMirrorMaze_startDir.comp hm)
  have hsegs := encMirrorMaze_segments.comp hm
  have hst := encMirrorMaze_startPt.comp hm
  have ho := slotOrigin_polyTime.comp (hm.prod hy)
  have hg := slotDir_polyTime.comp (hm.prod hy)
  have hv := d4_act_polyTime.comp (hg.prod hv0)
  have hcs := decide_eq' hv hv0
  have hsh := shootRayExact_polyTime.comp (((hsegs.prod hst).prod hcs).prod (ho.prod hv))
  have hesc :=
    ((const (encIn := encIn) (encOut := encPair encBool encBool) (true, true)).prod
      (((const (encIn := encIn) (encOut := encNat) 0).prod ho).prod
        ((const (encIn := encIn) (encOut := encIntPair) (0, 0)).prod (hv.prod hk))))
  have hbody : ComputableInPolyTime
      (fun r : (MirrorMaze × (ℕ × ℕ)) × HitCandidate =>
        let m := r.1.1
        let y := r.1.2.1
        let k := r.1.2.2
        let v₀ := primitiveDir m.startDir
        let o := slotOrigin m y
        let v := (slotDir m y).act v₀
        let tup := hitKindToTuple r.2.kind
        if tup.1.1 = false then
          if tup.1.2 = false then
            if htd : 0 < r.2.tDen then
              rayFateToTuple (.absorbedAtSegment tup.2.1 (advanceRatPt o v r.2.tNum r.2.tDen htd)
                v k)
            else rayFateToTuple (.escaped o v k)
          else rayFateToTuple (.absorbedAtEndpoint tup.2.2 v k)
        else rayFateToTuple (.returnedToStart k))
      (encPair encIn encHitCandidate) encFateTup := by
    let encR := encPair encIn encHitCandidate
    have r1 := fst encIn encHitCandidate
    have rhc := snd encIn encHitCandidate
    have ro := ho.comp r1
    have rv := hv.comp r1
    have rk := hk.comp r1
    have rtNum := encHitCandidate_tNum.comp rhc
    have rtDen := encHitCandidate_tDen.comp rhc
    have rtDenZ := intBin_natCast.comp rtDen
    have rox := encRatPt_numX.comp ro
    have roy := encRatPt_numY.comp ro
    have rod := encRatPt_den.comp ro
    have rodZ := intBin_natCast.comp rod
    have rvx := (fst encIntBin encIntBin).comp rv
    have rvy := (snd encIntBin encIntBin).comp rv
    have radvX := intBin_add' (intBin_mul' rox rtDenZ) (intBin_mul' (intBin_mul' rtNum rvx) rodZ)
    have radvY := intBin_add' (intBin_mul' roy rtDenZ) (intBin_mul' (intBin_mul' rtNum rvy) rodZ)
    have radvD := binary_mul' rod rtDen
    have rtup := encHitKind_unpack.comp (encHitCandidate_kind.comp rhc)
    have rtag := (fst (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup
    have rpay := (snd (encPair encBool encBool) (encPair encNat encIntPair)).comp rtup
    have rtag1 := (fst encBool encBool).comp rtag
    have rtag2 := (snd encBool encBool).comp rtag
    have rj := (fst encNat encIntPair).comp rpay
    have rep := (snd encNat encIntPair).comp rpay
    have rzeroPt := const (encIn := encR) (encOut := encIntPair) (0, 0)
    have rzeroRat := const (encIn := encR) (encOut := encRatPt) (RatPt.ofInt (0, 0))
    have rzeroN := const (encIn := encR) (encOut := encNat) 0
    have radvPt : ComputableInPolyTime
        (fun r : (MirrorMaze × (ℕ × ℕ)) × HitCandidate =>
          let o := slotOrigin r.1.1 r.1.2.1
          let v := (slotDir r.1.1 r.1.2.1).act (primitiveDir r.1.1.startDir)
          if htd : 0 < r.2.tDen then advanceRatPt o v r.2.tNum r.2.tDen htd else o)
        encR encRatPt := by
      have hraw := ite_decide (binary_lt' rzeroN rtDen)
        ((radvX.prod radvY).prod radvD) ((rox.prod roy).prod rod)
      dsimp only [Function.comp_def] at hraw
      refine of_enc_eq hraw fun r => ?_
      rw [encRatPt_apply]
      by_cases htd : 0 < r.2.tDen <;> simp only [htd, ↓reduceDIte, ↓reduceIte, advanceRatPt_eq]
    have rabsSegRaw : ComputableInPolyTime
        (fun r : (MirrorMaze × (ℕ × ℕ)) × HitCandidate =>
          let o := slotOrigin r.1.1 r.1.2.1
          let v := (slotDir r.1.1 r.1.2.1).act (primitiveDir r.1.1.startDir)
          let j := (hitKindToTuple r.2.kind).2.1
          if htd : 0 < r.2.tDen then
            rayFateToTuple (.absorbedAtSegment j (advanceRatPt o v r.2.tNum r.2.tDen htd) v r.1.2.2)
          else rayFateToTuple (.escaped o v r.1.2.2))
        encR encFateTup := by
      have hite := ite_decide (binary_lt' rzeroN rtDen)
        ((const (encIn := encR) (encOut := encPair encBool encBool) (false, false)).prod
          ((rj.prod radvPt).prod (rzeroPt.prod (rv.prod rk))))
        ((const (encIn := encR) (encOut := encPair encBool encBool) (true, true)).prod
          ((rzeroN.prod ro).prod (rzeroPt.prod (rv.prod rk))))
      dsimp only [Function.comp_def] at hite
      have heq : (fun r : (MirrorMaze × (ℕ × ℕ)) × HitCandidate =>
          if 0 < r.2.tDen then
            ((false, false), (((hitKindToTuple r.2.kind).2.1,
              if htd : 0 < r.2.tDen then
                advanceRatPt (slotOrigin r.1.1 r.1.2.1)
                  ((slotDir r.1.1 r.1.2.1).act (primitiveDir r.1.1.startDir)) r.2.tNum r.2.tDen htd
              else slotOrigin r.1.1 r.1.2.1),
              ((0, 0), ((slotDir r.1.1 r.1.2.1).act (primitiveDir r.1.1.startDir), r.1.2.2))))
          else
            ((true, true), ((0, slotOrigin r.1.1 r.1.2.1),
              ((0, 0), ((slotDir r.1.1 r.1.2.1).act (primitiveDir r.1.1.startDir), r.1.2.2))))) =
          fun r =>
            let o := slotOrigin r.1.1 r.1.2.1
            let v := (slotDir r.1.1 r.1.2.1).act (primitiveDir r.1.1.startDir)
            let j := (hitKindToTuple r.2.kind).2.1
            if htd : 0 < r.2.tDen then
              rayFateToTuple (.absorbedAtSegment j (advanceRatPt o v r.2.tNum r.2.tDen htd)
                v r.1.2.2)
            else rayFateToTuple (.escaped o v r.1.2.2) := by
        funext r
        by_cases htd : 0 < r.2.tDen <;>
          simp only [htd, ↓reduceDIte, ↓reduceIte, rayFateToTuple_absorbedAtSegment,
            rayFateToTuple_escaped]
      rwa [heq] at hite
    have rabsEp :=
      (const (encIn := encR) (encOut := encPair encBool encBool) (false, true)).prod
        ((rzeroN.prod rzeroRat).prod (rep.prod (rv.prod rk)))
    have rret :=
      (const (encIn := encR) (encOut := encPair encBool encBool) (true, false)).prod
        ((rzeroN.prod rzeroRat).prod (rzeroPt.prod (rzeroPt.prod rk)))
    have hcomb := ite_decide
      (decide_eq' rtag1 (const (encIn := encR) (encOut := encBool) false))
      (ite_decide (decide_eq' rtag2 (const (encIn := encR) (encOut := encBool) false))
        rabsSegRaw rabsEp)
      rret
    dsimp only [Function.comp_def] at hcomb
    exact hcomb
  have helim := optionElimWithInput
    (body := fun (p : MirrorMaze × (ℕ × ℕ)) (hc : HitCandidate) =>
      let v₀ := primitiveDir p.1.startDir
      let o := slotOrigin p.1 p.2.1
      let v := (slotDir p.1 p.2.1).act v₀
      let tup := hitKindToTuple hc.kind
      if tup.1.1 = false then
        if tup.1.2 = false then
          if htd : 0 < hc.tDen then
            rayFateToTuple (.absorbedAtSegment tup.2.1 (advanceRatPt o v hc.tNum hc.tDen htd)
              v p.2.2)
          else rayFateToTuple (.escaped o v p.2.2)
        else rayFateToTuple (.absorbedAtEndpoint tup.2.2 v p.2.2)
      else rayFateToTuple (.returnedToStart p.2.2))
    hsh hesc hbody
  dsimp only [Function.comp_def] at helim
  refine of_enc_eq helim fun p => ?_
  rw [encRayFate_apply]
  congr 1
  rw [decodeMazeExit_eq]
  dsimp only
  generalize hsh_eq : shootRayExact p.1.segments p.1.startPt
      (decide ((slotDir p.1 p.2.1).act (primitiveDir p.1.startDir) = primitiveDir p.1.startDir))
      (slotOrigin p.1 p.2.1) ((slotDir p.1 p.2.1).act (primitiveDir p.1.startDir)) = opt
  cases opt with
  | none => rfl
  | some hc =>
    rcases hc with ⟨tn, td, tk⟩
    cases tk with
    | segInterior j =>
      simp only [Option.elim, hitKindToTuple_segInterior, ite_true]
      by_cases htd : 0 < td <;> simp only [htd, ↓reduceDIte]
    | endpoint e => simp [hitKindToTuple_endpoint]
    | startPt => simp [hitKindToTuple_startPt]

/-- **Theorem 7 (Main Result) — Multi-Tape TM Polynomial-Time Computability**:
computing the exact eventual ray fate `solveMirrorMaze maze` (absorption location and incoming
direction, return to start, or escape direction and bounce count) is computable in polynomial time
in the binary representation size of `maze`. -/
theorem solveMirrorMaze_polyTime :
    ComputableInPolyTime solveMirrorMaze encMirrorMaze encRayFate := by
  let mkQ : MirrorMaze → PartialIETQuery := fun m =>
    { iet := mazeToPartialIET m
      start := 0
      start_lt := by rw [mazeToPartialIET_rangeLen]; simp [mazeTotalRange_eq] }
  have hmkQ : ComputableInPolyTime mkQ encMirrorMaze encPartialIETQuery := by
    refine of_enc_eq (mazeToPartialIET_polyTime.prod
      (const (encIn := encMirrorMaze) (encOut := encNat) 0)) fun m => ?_
    rw [encPartialIETQuery_apply]
  have hsolve : ComputableInPolyTime (fun m : MirrorMaze => solvePartialIET (mazeToPartialIET m) 0)
      encMirrorMaze (encPair encNat encNat) := by
    have h1 := solvePartialIET_polyTime.comp hmkQ
    have heq : (fun q : PartialIETQuery => solvePartialIET q.iet q.start) ∘ mkQ =
        fun m => solvePartialIET (mazeToPartialIET m) 0 := by
      funext m; rfl
    rwa [heq] at h1
  have hcomp := decodeMazeExit_polyTime.comp (id'.prod hsolve)
  have heq : (fun p : MirrorMaze × (ℕ × ℕ) => decodeMazeExit p.1 p.2.1 p.2.2) ∘
      (fun m => (m, solvePartialIET (mazeToPartialIET m) 0)) = solveMirrorMaze := by
    funext m; rfl
  rwa [heq] at hcomp

end

end Papers.arxiv_2206_11413
