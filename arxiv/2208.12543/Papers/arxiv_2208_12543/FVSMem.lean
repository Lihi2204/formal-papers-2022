module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.FVSHard
public import Papers.arxiv_2208_12543.FVSMemCore
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `W[P]`-Membership and Theorem 2 for Feedback Vertex Set

This module proves polynomial-time computability of `binCSPToWCircuit` and establishes:

* `lem_fvs_membership` (Appendix A.2 Lemma `lem:fvsmem`): `BinCSP` parameterized by the feedback
  vertex number belongs to `W[P]`.
* `thm_fvs` (Theorem 2 / `thm:fvs`): `BinCSP` parameterized by the feedback vertex number is
  `W[SAT]`-hard and in `W[P]`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

section PolyFVSMem

private abbrev encGateU : (Unbounded.Op × List ℕ) ↪ List Bool :=
  Circuit.encGate Unbounded.encOp

private abbrev FVSState : Type :=
  (BinCSPInstance × List ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))

private abbrev encFVSState : FVSState ↪ List Bool :=
  encPair (encPair encBinCSP (encList encNat))
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))

private theorem poly_singleton {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun x : α => [x]) enc (encList enc) :=
  ComputableInPolyTime.cons' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encList enc) [])

private theorem poly_yWire {α : Type} {enc : α ↪ List Bool}
    {hbase3 hN hD ht hd : α → ℕ}
    (hb : ComputableInPolyTime hbase3 enc encNat)
    (hNc : ComputableInPolyTime hN enc encNat)
    (hDc : ComputableInPolyTime hD enc encNat)
    (htc : ComputableInPolyTime ht enc encNat)
    (hdc : ComputableInPolyTime hd enc encNat) :
    ComputableInPolyTime (fun x => fvsYWire (hbase3 x) (hN x) (hD x) (ht x) (hd x)) enc encNat := by
  simp only [fvsYWire_eq]
  have h1 := ComputableInPolyTime.binary_add' (poly_binary_mul htc hDc) hdc
  have h2 := poly_binary_mul h1
    (ComputableInPolyTime.binary_add' hNc (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hb h2) hNc

private theorem poly_wAtEntry {γ : Type} {encγ : γ ↪ List Bool}
    {fW : γ → List ℕ} {fE : γ → List (ℕ × ℕ)} {fm : γ → ℕ}
    (hW : ComputableInPolyTime fW encγ (encList encNat))
    (hE : ComputableInPolyTime fE encγ (encList (encPair encNat encNat)))
    (hfm : ComputableInPolyTime fm encγ encUnary) :
    ComputableInPolyTime (fun x => (fW x).getD ((fE x).getD (fm x) (0, 0)).1 0) encγ encNat := by
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have he := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) hE hfm
  have hidxU := ComputableInPolyTime.binary_min_unary' hk ((ComputableInPolyTime.fst _ _).comp he)
  refine (ComputableInPolyTime.listGetDWithInput (fallback := 0) hW hidxU).of_enc_eq
    fun x => congrArg encNat <| by
      dsimp only [Function.comp_apply]
      by_cases hlt : ((fE x).getD (fm x) (0, 0)).1 < (fW x).length
      · rw [Nat.min_eq_right hlt.le]
      · have hge := Nat.le_of_not_lt hlt
        rw [Nat.min_eq_left hge, List.getD_eq_default _ _ le_rfl,
          List.getD_eq_default _ _ hge]

private theorem poly_fvsBadPairs :
    ComputableInPolyTime (fun s : FVSState => fvsBadPairs s.1.1 s.1.2 s.2.2)
      encFVSState (encList (encPair encNat encNat)) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun s : FVSState => s.1.1) encFVSState encBinCSP :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun s : FVSState => s.1.1.graph) encFVSState encGraph :=
    computableInPolyTime_binCSPGraph hI
  have hW : ComputableInPolyTime (fun s : FVSState => s.1.2) encFVSState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hE : ComputableInPolyTime (fun s : FVSState => s.2.2)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hM : ComputableInPolyTime (fun s : FVSState => s.2.2.length) encFVSState encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hrangeM : ComputableInPolyTime (fun s : FVSState => List.range s.2.2.length)
      encFVSState (encList encUnary) := ComputableInPolyTime.range.comp hM
  simp only [fvsBadPairs_eq]
  refine ComputableInPolyTime.flatMapWithInput hrangeM ?_
  let enc1 := encPair encFVSState encUnary
  have hs1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.1) enc1 encFVSState :=
    ComputableInPolyTime.fst _ _
  have hm1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.2) enc1 encUnary :=
    ComputableInPolyTime.snd _ _
  have hfilt : ComputableInPolyTime
      (fun p : FVSState × ℕ =>
        (List.range p.1.2.2.length).filter fun m₂ =>
          let e₁ := p.1.2.2.getD p.2 (0, 0)
          let e₂ := p.1.2.2.getD m₂ (0, 0)
          let w₁ := p.1.1.2.getD e₁.1 0
          let w₂ := p.1.1.2.getD e₂.1 0
          isAdjB p.1.1.1.graph w₁ w₂ && !allowsB p.1.1.1 w₁ w₂ e₁.2 e₂.2)
      enc1 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (hrangeM.comp hs1) ?_
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : (FVSState × ℕ) × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hs2 := hs1.comp hp2
    have hm12 := hm1.comp hp2
    have hm22 : ComputableInPolyTime (fun q : (FVSState × ℕ) × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    have he1 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hE.comp hs2) hm12
    have he2 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hE.comp hs2) hm22
    have hw1 := poly_wAtEntry (hW.comp hs2) (hE.comp hs2) hm12
    have hw2 := poly_wAtEntry (hW.comp hs2) (hE.comp hs2) hm22
    have hadj := computableInPolyTime_isAdjB.comp (((hG.comp hs2).prod hw1).prod hw2)
    have hall := computableInPolyTime_allowsB.comp
      ((hI.comp hs2).prod ((hw1.prod hw2).prod
        (((ComputableInPolyTime.snd _ _).comp he1).prod
          ((ComputableInPolyTime.snd _ _).comp he2))))
    exact poly_bool_and hadj (poly_bool_not hall)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact (hb.comp (hm1.comp (ComputableInPolyTime.fst _ _))).prod
    (hb.comp (ComputableInPolyTime.snd _ _))

private theorem poly_fvsBase3 :
    ComputableInPolyTime
      (fun s : FVSState =>
        2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length)
      encFVSState encNat := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hW : ComputableInPolyTime (fun s : FVSState => s.1.2) encFVSState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hE : ComputableInPolyTime (fun s : FVSState => s.2.2)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hMb := hb.comp ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE)
  have hkb := hb.comp ((ComputableInPolyTime.length_list encNat).comp hW)
  have hBb := hb.comp ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp
    poly_fvsBadPairs)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (poly_binary_mul (ComputableInPolyTime.const 2) hMb) hkb)
    hBb

private theorem poly_fvsDPGates :
    ComputableInPolyTime
      (fun s : FVSState =>
        let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
        fvsDPGates s.1.1 s.1.2 s.2.2 s.2.1 base3)
      encFVSState (encList encGateU) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun s : FVSState => s.1.1) encFVSState encBinCSP :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun s : FVSState => s.1.1.graph) encFVSState encGraph :=
    computableInPolyTime_binCSPGraph hI
  have hD : ComputableInPolyTime (fun s : FVSState => s.1.1.domains)
      encFVSState (encList (encPair encNat encNat)) := computableInPolyTime_binCSPDomains hI
  have hW : ComputableInPolyTime (fun s : FVSState => s.1.2) encFVSState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hord : ComputableInPolyTime (fun s : FVSState => s.2.1)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hE : ComputableInPolyTime (fun s : FVSState => s.2.2)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hDlen := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hD
  have hN := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hord
  have hM := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hrangeD := ComputableInPolyTime.range.comp hDlen
  have hrangeN := ComputableInPolyTime.range.comp hN
  have hrangeM := ComputableInPolyTime.range.comp hM
  have hDb := hb.comp hDlen
  have hNb := hb.comp hN
  have hMb := hb.comp hM
  have hbase3 := poly_fvsBase3
  simp only [fvsDPGates_eq]
  refine ComputableInPolyTime.flatMapWithInput hrangeN ?_
  let enc1 := encPair encFVSState encUnary
  have hs1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.1) enc1 encFVSState :=
    ComputableInPolyTime.fst _ _
  have ht1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.2) enc1 encUnary :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.flatMapWithInput (hrangeD.comp hs1) ?_
  let enc2 := encPair enc1 encUnary
  have hp2 : ComputableInPolyTime (fun q : (FVSState × ℕ) × ℕ => q.1) enc2 enc1 :=
    ComputableInPolyTime.fst _ _
  have hs2 := hs1.comp hp2
  have ht2 := ht1.comp hp2
  have hd2 : ComputableInPolyTime (fun q : (FVSState × ℕ) × ℕ => q.2) enc2 encUnary :=
    ComputableInPolyTime.snd _ _
  have hv2 := (ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hord.comp hs2) ht2)
  have hdom2 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hD.comp hs2) hd2
  have hdom2_1 := (ComputableInPolyTime.fst _ _).comp hdom2
  have hdom2_2 := (ComputableInPolyTime.snd _ _).comp hdom2
  -- `childGates`
  have hChildGates : ComputableInPolyTime
      (fun q : (FVSState × ℕ) × ℕ =>
        let s := q.1.1; let t := q.1.2; let d := q.2
        let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
        let v := (s.2.1.getD t (0, 0)).1
        let dom := s.1.1.domains.getD d (0, 0)
        (List.range s.2.1.length).map fun i =>
          let cs := s.2.1.getD i (0, 0)
          if decide (i + 1 ≤ t) && cs.2 == v && cs.1 != v then
            let ws := ((List.range s.1.1.domains.length).filter fun d' =>
              let dom' := s.1.1.domains.getD d' (0, 0)
              dom'.1 == cs.1 && allowsB s.1.1 v cs.1 dom.2 dom'.2).map fun d' =>
                fvsYWire base3 s.2.1.length s.1.1.domains.length i d'
            (Unbounded.Op.or ws.length, ws)
          else (Unbounded.Op.and 0, []))
      enc2 (encList encGateU) := by
    refine ComputableInPolyTime.mapWithInput (hrangeN.comp hs2) ?_
    let enc3 := encPair enc2 encUnary
    have hq3 : ComputableInPolyTime (fun r : ((FVSState × ℕ) × ℕ) × ℕ => r.1) enc3 enc2 :=
      ComputableInPolyTime.fst _ _
    have hi3 : ComputableInPolyTime (fun r : ((FVSState × ℕ) × ℕ) × ℕ => r.2) enc3 encUnary :=
      ComputableInPolyTime.snd _ _
    have hs3 := hs2.comp hq3
    have hv3 := hv2.comp hq3
    have hcs := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hord.comp hs3) hi3
    have hcs1 := (ComputableInPolyTime.fst _ _).comp hcs
    have hcs2 := (ComputableInPolyTime.snd _ _).comp hcs
    have hlt := poly_binary_le
      (ComputableInPolyTime.binary_add' (hb.comp hi3) (ComputableInPolyTime.const 1))
      (hb.comp (ht2.comp hq3))
    have hcond := poly_bool_and (poly_bool_and hlt (poly_binary_beq hcs2 hv3))
      (poly_bool_not (poly_binary_beq hcs1 hv3))
    have hwsFilt : ComputableInPolyTime
        (fun r : ((FVSState × ℕ) × ℕ) × ℕ =>
          let s := r.1.1.1; let t := r.1.1.2; let d := r.1.2; let i := r.2
          let cs := s.2.1.getD i (0, 0)
          let v := (s.2.1.getD t (0, 0)).1
          let dom := s.1.1.domains.getD d (0, 0)
          (List.range s.1.1.domains.length).filter fun d' =>
            let dom' := s.1.1.domains.getD d' (0, 0)
            dom'.1 == cs.1 && allowsB s.1.1 v cs.1 dom.2 dom'.2) enc3 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeD.comp hs3) ?_
      let enc4 := encPair enc3 encUnary
      have hr4 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc4 enc3 :=
        ComputableInPolyTime.fst _ _
      have hd'4 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc4 encUnary :=
        ComputableInPolyTime.snd _ _
      have hdom' := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
        ((hD.comp hs3).comp hr4) hd'4
      have hall := computableInPolyTime_allowsB.comp
        (((hI.comp hs3).comp hr4).prod
          (((hv3.comp hr4).prod (hcs1.comp hr4)).prod
            (((hdom2_2.comp hq3).comp hr4).prod ((ComputableInPolyTime.snd _ _).comp hdom'))))
      exact poly_bool_and (poly_binary_beq ((ComputableInPolyTime.fst _ _).comp hdom')
        (hcs1.comp hr4)) hall
    have hws : ComputableInPolyTime
        (fun r : ((FVSState × ℕ) × ℕ) × ℕ =>
          let s := r.1.1.1; let t := r.1.1.2; let d := r.1.2; let i := r.2
          let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
          let cs := s.2.1.getD i (0, 0)
          let v := (s.2.1.getD t (0, 0)).1
          let dom := s.1.1.domains.getD d (0, 0)
          ((List.range s.1.1.domains.length).filter fun d' =>
            let dom' := s.1.1.domains.getD d' (0, 0)
            dom'.1 == cs.1 && allowsB s.1.1 v cs.1 dom.2 dom'.2).map fun d' =>
              fvsYWire base3 s.2.1.length s.1.1.domains.length i d') enc3 (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hwsFilt ?_
      let enc4 := encPair enc3 encUnary
      have hr4 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc4 enc3 :=
        ComputableInPolyTime.fst _ _
      exact poly_yWire ((hbase3.comp hs3).comp hr4) ((hNb.comp hs3).comp hr4)
        ((hDb.comp hs3).comp hr4) (hb.comp (hi3.comp hr4))
        (hb.comp (ComputableInPolyTime.snd _ _))
    have hthen := (Unbounded.computableInPolyTime_or.comp
      ((ComputableInPolyTime.length_list encNat).comp hws)).prod hws
    exact (ComputableInPolyTime.ite' hcond hthen
      (ComputableInPolyTime.const (encOut := encGateU) (Unbounded.Op.and 0, []))).of_enc_eq
      fun _ => congrArg encGateU rfl
  -- `yGate`
  have hYGate : ComputableInPolyTime
      (fun q : (FVSState × ℕ) × ℕ =>
        let s := q.1.1; let t := q.1.2; let d := q.2
        let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
        let v := (s.2.1.getD t (0, 0)).1
        let dom := s.1.1.domains.getD d (0, 0)
        if dom.1 == v then
          let wBad := ((List.range s.2.2.length).filter fun m =>
            let e := s.2.2.getD m (0, 0)
            let w := s.1.2.getD e.1 0
            isAdjB s.1.1.graph v w && !allowsB s.1.1 v w dom.2 e.2).map fun m =>
              s.2.2.length + m
          let chWires := (List.range s.2.1.length).map fun i =>
            base3 + (t * s.1.1.domains.length + d) * (s.2.1.length + 1) + i
          let ws := wBad ++ chWires
          (Unbounded.Op.and ws.length, ws)
        else (Unbounded.Op.or 0, []))
      enc2 encGateU := by
    have hcond := poly_binary_beq hdom2_1 hv2
    have hwBadFilt : ComputableInPolyTime
        (fun q : (FVSState × ℕ) × ℕ =>
          let s := q.1.1; let t := q.1.2; let d := q.2
          let v := (s.2.1.getD t (0, 0)).1
          let dom := s.1.1.domains.getD d (0, 0)
          (List.range s.2.2.length).filter fun m =>
            let e := s.2.2.getD m (0, 0)
            let w := s.1.2.getD e.1 0
            isAdjB s.1.1.graph v w && !allowsB s.1.1 v w dom.2 e.2) enc2 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeM.comp hs2) ?_
      let enc3 := encPair enc2 encUnary
      have hq3 : ComputableInPolyTime (fun r : ((FVSState × ℕ) × ℕ) × ℕ => r.1) enc3 enc2 :=
        ComputableInPolyTime.fst _ _
      have hm3 : ComputableInPolyTime (fun r : ((FVSState × ℕ) × ℕ) × ℕ => r.2) enc3 encUnary :=
        ComputableInPolyTime.snd _ _
      have hs3 := hs2.comp hq3
      have he3 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hE.comp hs3) hm3
      have hw3 := poly_wAtEntry (hW.comp hs3) (hE.comp hs3) hm3
      have hadj := computableInPolyTime_isAdjB.comp
        (((hG.comp hs3).prod (hv2.comp hq3)).prod hw3)
      have hall := computableInPolyTime_allowsB.comp
        ((hI.comp hs3).prod (((hv2.comp hq3).prod hw3).prod
          ((hdom2_2.comp hq3).prod ((ComputableInPolyTime.snd _ _).comp he3))))
      exact poly_bool_and hadj (poly_bool_not hall)
    have hwBad : ComputableInPolyTime
        (fun q : (FVSState × ℕ) × ℕ =>
          let s := q.1.1; let t := q.1.2; let d := q.2
          let v := (s.2.1.getD t (0, 0)).1
          let dom := s.1.1.domains.getD d (0, 0)
          ((List.range s.2.2.length).filter fun m =>
            let e := s.2.2.getD m (0, 0)
            let w := s.1.2.getD e.1 0
            isAdjB s.1.1.graph v w && !allowsB s.1.1 v w dom.2 e.2).map fun m =>
              s.2.2.length + m)
        enc2 (encList encNat) :=
      ComputableInPolyTime.mapWithInput hwBadFilt
        (ComputableInPolyTime.binary_add' ((hMb.comp hs2).comp (ComputableInPolyTime.fst _ _))
          (hb.comp (ComputableInPolyTime.snd _ _)))
    have hchWires : ComputableInPolyTime
        (fun q : (FVSState × ℕ) × ℕ =>
          let s := q.1.1; let t := q.1.2; let d := q.2
          let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
          (List.range s.2.1.length).map fun i =>
            base3 + (t * s.1.1.domains.length + d) * (s.2.1.length + 1) + i)
        enc2 (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (hrangeN.comp hs2) ?_
      let enc3 := encPair enc2 encUnary
      have hq3 : ComputableInPolyTime (fun r : ((FVSState × ℕ) × ℕ) × ℕ => r.1) enc3 enc2 :=
        ComputableInPolyTime.fst _ _
      have hs3 := hs2.comp hq3
      have h1 := ComputableInPolyTime.binary_add'
        (poly_binary_mul (hb.comp (ht2.comp hq3)) (hDb.comp hs3)) (hb.comp (hd2.comp hq3))
      have h2 := poly_binary_mul h1
        (ComputableInPolyTime.binary_add' (hNb.comp hs3) (ComputableInPolyTime.const 1))
      exact ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (hbase3.comp hs3) h2)
        (hb.comp (ComputableInPolyTime.snd _ _))
    have hws := hwBad.listAppend' hchWires
    have hthen := (Unbounded.computableInPolyTime_and.comp
      ((ComputableInPolyTime.length_list encNat).comp hws)).prod hws
    exact (ComputableInPolyTime.ite' hcond hthen
      (ComputableInPolyTime.const (encOut := encGateU) (Unbounded.Op.or 0, []))).of_enc_eq
      fun _ => congrArg encGateU rfl
  exact (hChildGates.listAppend' (poly_singleton.comp hYGate)).of_enc_eq fun _ => rfl

private theorem poly_fvsCircuitCodeAux :
    ComputableInPolyTime (fun s : FVSState => fvsCircuitCodeAux s.1.1 s.1.2 s.2.1 s.2.2)
      encFVSState (Circuit.encCode Unbounded.encOp) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun s : FVSState => s.1.1) encFVSState encBinCSP :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hD : ComputableInPolyTime (fun s : FVSState => s.1.1.domains)
      encFVSState (encList (encPair encNat encNat)) := computableInPolyTime_binCSPDomains hI
  have hW : ComputableInPolyTime (fun s : FVSState => s.1.2) encFVSState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hord : ComputableInPolyTime (fun s : FVSState => s.2.1)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hE : ComputableInPolyTime (fun s : FVSState => s.2.2)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have hDlen := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hD
  have hN := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hord
  have hM := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hBadPairs := poly_fvsBadPairs
  have hB := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hBadPairs
  have hrangeK := ComputableInPolyTime.range.comp hk
  have hrangeD := ComputableInPolyTime.range.comp hDlen
  have hrangeN := ComputableInPolyTime.range.comp hN
  have hrangeM := ComputableInPolyTime.range.comp hM
  have hrangeB := ComputableInPolyTime.range.comp hB
  have hMb := hb.comp hM
  have hkb := hb.comp hk
  have hNb := hb.comp hN
  have hDb := hb.comp hDlen
  have h2Mb := poly_binary_mul (ComputableInPolyTime.const 2) hMb
  have hbase3 := poly_fvsBase3
  have hbase4 : ComputableInPolyTime
      (fun s : FVSState =>
        let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
        base3 + s.2.1.length * s.1.1.domains.length * (s.2.1.length + 1))
      encFVSState encNat :=
    ComputableInPolyTime.binary_add' hbase3
      (poly_binary_mul (poly_binary_mul hNb hDb)
        (ComputableInPolyTime.binary_add' hNb (ComputableInPolyTime.const 1)))
  -- Block 1: `fvsNotGates`
  have hNot : ComputableInPolyTime (fun s : FVSState => fvsNotGates s.2.2.length)
      encFVSState (encList encGateU) := by
    simp only [fvsNotGates_eq]
    refine ComputableInPolyTime.mapWithInput hrangeM ?_
    exact (ComputableInPolyTime.const (encOut := Unbounded.encOp) Unbounded.Op.not).prod
      (poly_singleton.comp (hb.comp (ComputableInPolyTime.snd _ _)))
  -- Block 2a: `fvsF1Gates`
  have hF1 : ComputableInPolyTime (fun s : FVSState => fvsF1Gates s.1.2 s.2.2)
      encFVSState (encList encGateU) := by
    simp only [fvsF1Gates_eq]
    refine ComputableInPolyTime.mapWithInput hrangeK ?_
    let enc1 := encPair encFVSState encUnary
    have hs1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.1) enc1 encFVSState :=
      ComputableInPolyTime.fst _ _
    have hidx1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hwsU : ComputableInPolyTime
        (fun p : FVSState × ℕ =>
          (List.range p.1.2.2.length).filter fun m => (p.1.2.2.getD m (0, 0)).1 == p.2)
        enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrangeM.comp hs1) ?_
      have he := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
        ((hE.comp hs1).comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he)
        (hb.comp (hidx1.comp (ComputableInPolyTime.fst _ _)))
    have hwsB : ComputableInPolyTime
        (fun p : FVSState × ℕ =>
          (List.range p.1.2.2.length).filter fun m => (p.1.2.2.getD m (0, 0)).1 == p.2)
        enc1 (encList encNat) :=
      (ComputableInPolyTime.mapWithInput (f := fun _ m => m) hwsU
        (hb.comp (ComputableInPolyTime.snd enc1 encUnary))).of_enc_eq
        fun _ => congrArg (encList encNat) (by simp)
    exact (Unbounded.computableInPolyTime_or.comp
      ((ComputableInPolyTime.length_list encUnary).comp hwsU)).prod hwsB
  -- Block 2b: `fvsF2Gates`
  have hF2 : ComputableInPolyTime
      (fun s : FVSState => fvsF2Gates s.2.2.length (fvsBadPairs s.1.1 s.1.2 s.2.2))
      encFVSState (encList encGateU) := by
    simp only [fvsF2Gates_eq]
    refine ComputableInPolyTime.mapWithInput hBadPairs ?_
    have hM1 := hMb.comp (ComputableInPolyTime.fst encFVSState (encPair encNat encNat))
    have hp1 := (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd encFVSState (encPair encNat encNat))
    have hp2 := (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encFVSState (encPair encNat encNat))
    exact (ComputableInPolyTime.const (encOut := Unbounded.encOp) (Unbounded.Op.or 2)).prod
      (ComputableInPolyTime.cons' (ComputableInPolyTime.binary_add' hM1 hp1)
        (poly_singleton.comp (ComputableInPolyTime.binary_add' hM1 hp2)))
  -- Block 4: `fvsRootGates`
  have hRoots : ComputableInPolyTime
      (fun s : FVSState =>
        let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
        fvsRootGates s.2.1 s.1.1.domains.length base3)
      encFVSState (encList encGateU) := by
    simp only [fvsRootGates_eq]
    refine ComputableInPolyTime.mapWithInput hrangeN ?_
    let enc1 := encPair encFVSState encUnary
    have hs1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.1) enc1 encFVSState :=
      ComputableInPolyTime.fst _ _
    have ht1 : ComputableInPolyTime (fun p : FVSState × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hp := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) (hord.comp hs1) ht1
    have hcond := poly_binary_beq ((ComputableInPolyTime.fst _ _).comp hp)
      ((ComputableInPolyTime.snd _ _).comp hp)
    have hws : ComputableInPolyTime
        (fun p : FVSState × ℕ =>
          let s := p.1; let t := p.2
          let base3 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length
          (List.range s.1.1.domains.length).map fun d =>
            fvsYWire base3 s.2.1.length s.1.1.domains.length t d) enc1 (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (hrangeD.comp hs1) ?_
      let enc2 := encPair enc1 encUnary
      have hp2 : ComputableInPolyTime (fun q : (FVSState × ℕ) × ℕ => q.1) enc2 enc1 :=
        ComputableInPolyTime.fst _ _
      have hs2 := hs1.comp hp2
      exact poly_yWire (hbase3.comp hs2) (hNb.comp hs2) (hDb.comp hs2)
        (hb.comp (ht1.comp hp2)) (hb.comp (ComputableInPolyTime.snd _ _))
    have hthen := (Unbounded.computableInPolyTime_or.comp
      ((ComputableInPolyTime.length_list encNat).comp hws)).prod hws
    exact (ComputableInPolyTime.ite' hcond hthen
      (ComputableInPolyTime.const (encOut := encGateU) (Unbounded.Op.and 0, []))).of_enc_eq
      fun _ => congrArg encGateU rfl
  -- Block 5: `fvsOutGate`
  have hOut : ComputableInPolyTime
      (fun s : FVSState =>
        let B := (fvsBadPairs s.1.1 s.1.2 s.2.2).length
        let base4 := 2 * s.2.2.length + s.1.2.length + B +
          s.2.1.length * s.1.1.domains.length * (s.2.1.length + 1)
        fvsOutGate s.2.2.length s.1.2.length B s.2.1.length base4)
      encFVSState (encList encGateU) := by
    simp only [fvsOutGate_eq]
    have hw1 : ComputableInPolyTime
        (fun s : FVSState => (List.range s.1.2.length).map fun i => 2 * s.2.2.length + i)
        encFVSState (encList encNat) :=
      ComputableInPolyTime.mapWithInput hrangeK
        (ComputableInPolyTime.binary_add' (h2Mb.comp (ComputableInPolyTime.fst _ _))
          (hb.comp (ComputableInPolyTime.snd _ _)))
    have hw2 : ComputableInPolyTime
        (fun s : FVSState =>
          (List.range (fvsBadPairs s.1.1 s.1.2 s.2.2).length).map fun j =>
            2 * s.2.2.length + s.1.2.length + j)
        encFVSState (encList encNat) :=
      ComputableInPolyTime.mapWithInput hrangeB
        (ComputableInPolyTime.binary_add'
          ((ComputableInPolyTime.binary_add' h2Mb hkb).comp (ComputableInPolyTime.fst _ _))
          (hb.comp (ComputableInPolyTime.snd _ _)))
    have hw3 : ComputableInPolyTime
        (fun s : FVSState =>
          let base4 := 2 * s.2.2.length + s.1.2.length + (fvsBadPairs s.1.1 s.1.2 s.2.2).length +
            s.2.1.length * s.1.1.domains.length * (s.2.1.length + 1)
          (List.range s.2.1.length).map fun t => base4 + t)
        encFVSState (encList encNat) :=
      ComputableInPolyTime.mapWithInput hrangeN
        (ComputableInPolyTime.binary_add' (hbase4.comp (ComputableInPolyTime.fst _ _))
          (hb.comp (ComputableInPolyTime.snd _ _)))
    have hws := (hw1.listAppend' hw2).listAppend' hw3
    exact poly_singleton.comp
      ((Unbounded.computableInPolyTime_and.comp
        ((ComputableInPolyTime.length_list encNat).comp hws)).prod hws)
  have hGates : ComputableInPolyTime
      (fun s : FVSState => fvsCircuitGatesAux s.1.1 s.1.2 s.2.1 s.2.2)
      encFVSState (encList encGateU) :=
    (((((hNot.listAppend' hF1).listAppend' hF2).listAppend' poly_fvsDPGates).listAppend'
      hRoots).listAppend' hOut).of_enc_eq fun _ => rfl
  have hOutWire := poly_singleton.comp (ComputableInPolyTime.binary_add' hbase4 hNb)
  exact (hGates.prod hOutWire).of_enc_eq fun _ => rfl

private theorem poly_fvsState :
    ComputableInPolyTime
      (fun I : BinCSPInstance =>
        let W := approxFVS I.graph
        ((I, W), (forestOrder I.graph (fvsRem I.graph W), vcEntries W I.domains)))
      encBinCSP encFVSState := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun I : BinCSPInstance => I) encBinCSP encBinCSP :=
    ComputableInPolyTime.id'
  have hG := computableInPolyTime_binCSPGraph hI
  have hD := computableInPolyTime_binCSPDomains hI
  have hW : ComputableInPolyTime (fun I : BinCSPInstance => approxFVS I.graph)
      encBinCSP (encList encNat) := computableInPolyTime_approxFVS.comp hG
  have hk := (ComputableInPolyTime.length_list encNat).comp hW
  have hrangeK := ComputableInPolyTime.range.comp hk
  have hrem : ComputableInPolyTime (fun I : BinCSPInstance => fvsRem I.graph (approxFVS I.graph))
      encBinCSP (encList encNat) := by
    simp only [fvsRem_eq]
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    let enc1 := encPair encBinCSP encNat
    have hany : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ => (approxFVS p.1.graph).any (· == p.2)) enc1 encBool :=
      ComputableInPolyTime.anyWithInput (hW.comp (ComputableInPolyTime.fst _ _))
        (poly_binary_beq (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    exact poly_bool_not hany
  have hord := computableInPolyTime_forestOrder.comp (hG.prod hrem)
  have hEntries : ComputableInPolyTime
      (fun I : BinCSPInstance => vcEntries (approxFVS I.graph) I.domains)
      encBinCSP (encList (encPair encNat encNat)) := by
    simp only [vcEntries_eq]
    refine ComputableInPolyTime.flatMapWithInput hrangeK ?_
    let enc1 := encPair encBinCSP encUnary
    have hI1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.1) enc1 encBinCSP :=
      ComputableInPolyTime.fst _ _
    have hidx1 : ComputableInPolyTime (fun p : BinCSPInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hw1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW.comp hI1) hidx1
    have hfilt : ComputableInPolyTime
        (fun p : BinCSPInstance × ℕ =>
          p.1.domains.filter fun d => d.1 == (approxFVS p.1.graph).getD p.2 0)
        enc1 (encList (encPair encNat encNat)) :=
      ComputableInPolyTime.filterWithInput (hD.comp hI1)
        (poly_binary_beq ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
          (hw1.comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.mapWithInput hfilt
      ((hb.comp (hidx1.comp (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  exact ((hI.prod hW).prod (hord.prod hEntries)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fvsCircuitCode :
    ComputableInPolyTime fvsCircuitCode encBinCSP (Circuit.encCode Unbounded.encOp) :=
  (poly_fvsCircuitCodeAux.comp poly_fvsState).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_binCSPToWCircuit :
    ComputableInPolyTime binCSPToWCircuit encBinCSP encWeightedCircuitSAT := by
  have hE : ComputableInPolyTime (fun s : FVSState => s.2.2)
      encFVSState (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hW : ComputableInPolyTime (fun s : FVSState => s.1.2) encFVSState (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime
      (fun I : BinCSPInstance => (vcEntries (approxFVS I.graph) I.domains).length)
      encBinCSP encUnary :=
    (((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE).comp
      poly_fvsState).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime (fun I : BinCSPInstance => (approxFVS I.graph).length)
      encBinCSP encNat :=
    (ComputableInPolyTime.unary_to_binary.comp
      (((ComputableInPolyTime.length_list encNat).comp hW).comp poly_fvsState)).of_enc_eq
      fun _ => rfl
  have hcirc : ComputableInPolyTime fvsToCircuit encBinCSP (Unbounded.encCircuit 1) :=
    (hM.prod computableInPolyTime_fvsCircuitCode).of_enc_eq fun I => by
      simp only [Unbounded.encCircuit, Circuit.encCircuit_apply, encPair_apply,
        code_fvsToCircuit]
      rfl
  exact encWeightedCircuitSAT_mk_polyTime hcirc hk

end PolyFVSMem

/-! ### Main theorems for feedback vertex set (`lem:fvsmem` and `thm:fvs`) -/

public section

/-- **Lemma `lem:fvsmem`** (`arXiv:2208.12543` Appendix A.2):
`BinCSP` parameterized by the feedback vertex number belongs to `W[P]`. -/
theorem lem_fvs_membership :
    BinCSP ∈ WP encBinCSP (fun I => graphFeedbackVertexNum I.graph) :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_binCSPToWCircuit
    (h := fun k => 3 * k) binCSPToWCircuit_weight_le binCSPToWCircuit_mem_iff

/-- **Theorem `thm:fvs`** (`arXiv:2208.12543` Theorem 2):
`BinCSP` parameterized by the feedback vertex number of the Gaifman graph is `W[SAT]`-hard and
belongs to `W[P]`. -/
theorem thm_fvs :
    WSATHard encBinCSP (fun I => graphFeedbackVertexNum I.graph) BinCSP ∧
      BinCSP ∈ WP encBinCSP (fun I => graphFeedbackVertexNum I.graph) :=
  ⟨lemma_fvs_hardness, lem_fvs_membership⟩

end

end Papers.arxiv_2208_12543
