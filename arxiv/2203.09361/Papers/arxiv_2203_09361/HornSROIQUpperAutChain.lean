module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUpperAutWalk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Computability for `chainEdgeCheckB`

Defines `ChainCtx` / `encChainCtx` and proves `ComputableInPolyTime` for `chainEdgeCheckB`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### `ChainCtx` and `poly_chainEdgeCheckB` -/

/-- Bundled input context for `chainEdgeCheckB`:
`(((autCtx, maxQ), ((uNFAs, dNFAs), (uDLs, dDLs))), ((idx₁, idx₂), ((uTop, dTop), (uBot, dBot))))`.
-/
abbrev ChainCtx :=
  ((AutCtx × ℕ) × ((List RoleNFA × List RoleNFA) × (List (List Bool) × List (List Bool)))) ×
  ((ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))

/-- Polynomial-time encoding of `ChainCtx`. -/
@[expose] def encChainCtx : ChainCtx ↪ List Bool :=
  encPair
    (encPair (encPair encAutCtx encUnary)
      (encPair (encPair (encList encRoleNFA) (encList encRoleNFA))
        (encPair (encList encBits) (encList encBits))))
    (encPair (encPair encUnary encUnary)
      (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) (encList encUnary))))

private theorem poly_chAut : ComputableInPolyTime (fun x : ChainCtx => x.1.1.1)
    encChainCtx encAutCtx :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))
private theorem poly_chMaxQ : ComputableInPolyTime (fun x : ChainCtx => x.1.1.2)
    encChainCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))
private theorem poly_chUNFAs : ComputableInPolyTime (fun x : ChainCtx => x.1.2.1.1)
    encChainCtx (encList encRoleNFA) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_chDNFAs : ComputableInPolyTime (fun x : ChainCtx => x.1.2.1.2)
    encChainCtx (encList encRoleNFA) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_chUDLs : ComputableInPolyTime (fun x : ChainCtx => x.1.2.2.1)
    encChainCtx (encList encBits) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_chDDLs : ComputableInPolyTime (fun x : ChainCtx => x.1.2.2.2)
    encChainCtx (encList encBits) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_chIdx1 : ComputableInPolyTime (fun x : ChainCtx => x.2.1.1)
    encChainCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))
private theorem poly_chIdx2 : ComputableInPolyTime (fun x : ChainCtx => x.2.1.2)
    encChainCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))
private theorem poly_chUTop : ComputableInPolyTime (fun x : ChainCtx => x.2.2.1.1)
    encChainCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_chDTop : ComputableInPolyTime (fun x : ChainCtx => x.2.2.1.2)
    encChainCtx (encList encUnary) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_chUBot : ComputableInPolyTime (fun x : ChainCtx => x.2.2.2.1)
    encChainCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_chDBot : ComputableInPolyTime (fun x : ChainCtx => x.2.2.2.2)
    encChainCtx (encList encUnary) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))

private theorem poly_chULen : ComputableInPolyTime (fun x : ChainCtx => x.1.2.1.1.length)
    encChainCtx encUnary := (ComputableInPolyTime.length_list encRoleNFA).comp poly_chUNFAs
private theorem poly_chDLen : ComputableInPolyTime (fun x : ChainCtx => x.1.2.1.2.length)
    encChainCtx encUnary := (ComputableInPolyTime.length_list encRoleNFA).comp poly_chDNFAs
private theorem poly_chUPow :
    ComputableInPolyTime (fun x : ChainCtx => powCapP x.1.1.1.1.2.2 x.1.1.2 x.1.2.1.1.length)
      encChainCtx encUnary :=
  poly_powCapP.comp (((poly_autP.comp poly_chAut).prod poly_chMaxQ).prod poly_chULen)
private theorem poly_chDPow :
    ComputableInPolyTime (fun x : ChainCtx => powCapP x.1.1.1.1.2.2 x.1.1.2 x.1.2.1.2.length)
      encChainCtx encUnary :=
  poly_powCapP.comp (((poly_autP.comp poly_chAut).prod poly_chMaxQ).prod poly_chDLen)
private theorem poly_chVecSpace :
    ComputableInPolyTime
      (fun x : ChainCtx =>
        min x.1.1.1.1.2.2
          (powCapP x.1.1.1.1.2.2 x.1.1.2 x.1.2.1.1.length *
            powCapP x.1.1.1.1.2.2 x.1.1.2 x.1.2.1.2.length))
      encChainCtx encUnary :=
  poly_unary_min' (poly_autP.comp poly_chAut)
    (ComputableInPolyTime.unary_mul' poly_chUPow poly_chDPow)
private theorem poly_chV :
    ComputableInPolyTime
      (fun x : ChainCtx =>
        let c := x.1.1.1
        let M := numMS c.2.2.2.length
          (satTwoM c.1.1.concepts.length c.1.2.2) (satTwoN c.1.1.roles.length c.1.2.2)
        min c.1.2.2 (M * min c.1.2.2
          (powCapP c.1.2.2 x.1.1.2 x.1.2.1.1.length * powCapP c.1.2.2 x.1.1.2 x.1.2.1.2.length)))
      encChainCtx encUnary :=
  poly_unary_min' (poly_autP.comp poly_chAut)
    (ComputableInPolyTime.unary_mul' (poly_autNumMS.comp poly_chAut) poly_chVecSpace)

theorem poly_chainEdgeCheckB :
    ComputableInPolyTime
      (fun x : ChainCtx =>
        let c := x.1.1.1
        chainEdgeCheckB c.1.1 c.1.2.1 c.1.2.2 x.1.1.2 c.2.1 c.2.2.1 c.2.2.2
          x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.1.2.2.2
          x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2)
      encChainCtx encBool := by
  let eStep := encPair encChainCtx encBits
  let eCell := encPair eStep encUnary
  have hfX : ComputableInPolyTime (fun q : (ChainCtx × List Bool) × ℕ => q.1.1)
      eCell encChainCtx := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcurC : ComputableInPolyTime (fun q : (ChainCtx × List Bool) × ℕ => q.1.2)
      eCell encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcodeC : ComputableInPolyTime (fun q : (ChainCtx × List Bool) × ℕ => q.2)
      eCell encUnary := ComputableInPolyTime.snd _ _
  have hcC := poly_chAut.comp hfX
  have hvsC := poly_chVecSpace.comp hfX
  have hdPowC := poly_chDPow.comp hfX
  have hidxC := ComputableInPolyTime.unary_div' hcodeC hvsC
  have hremC := ComputableInPolyTime.unary_mod' hcodeC hvsC
  have huVecC := ComputableInPolyTime.unary_div' hremC hdPowC
  have hdVecC := ComputableInPolyTime.unary_mod' hremC hdPowC
  have hRC := poly_msRMask (poly_autNumR.comp hcC) (poly_autTwoM.comp hcC)
    (poly_autTwoN.comp hcC) hidxC
  -- Base step: upward check
  have hbaseU : ComputableInPolyTime
      (fun q : (ChainCtx × List Bool) × ℕ =>
        let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
        let dPow := powCapP P maxQ x.1.2.1.2.length
        let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
        let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow
        let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
          (satTwoN c.1.1.roles.length P) idx
        (List.range x.1.2.1.1.length).all fun k =>
          let A := x.1.2.1.1.getD k ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.1.getD k []; let u2 := vecGet P maxQ uVec k
          let ut := x.2.2.1.1.getD k 0
          decide (u2 < qs) &&
          (List.range qs).any fun u0 =>
            dl.getD ((x.2.1.1 * qs + u0) * qs + ut) false &&
            (List.range qs).any fun q' =>
              dl.getD ((idx * qs + u2) * qs + q') false &&
              edgeUpB c.1.1 c.2.1 A R q' u0) eCell encBool := by
    let eK := encPair eCell encUnary
    let eU0 := encPair eK encUnary
    let eQ' := encPair eU0 encUnary
    have hq' : ComputableInPolyTime
        (fun z : (((((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) =>
          let q := z.1.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          let A := x.1.2.1.1.getD z.1.1.2 ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.1.getD z.1.1.2 []; let u2 := vecGet P maxQ uVec z.1.1.2
          dl.getD ((idx * qs + u2) * qs + z.2) false &&
          edgeUpB c.1.1 c.2.1 A R z.2 z.1.2) eQ' encBool := by
      have hf2 := ComputableInPolyTime.fst eU0 encUnary
      have hf1 := (ComputableInPolyTime.fst eK encUnary).comp hf2
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hx := hfX.comp hf0; have hc := hcC.comp hf0
      have hk := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hu0 := (ComputableInPolyTime.snd eK encUnary).comp hf2
      have hq'v := ComputableInPolyTime.snd eU0 encUnary
      have hA := ComputableInPolyTime.listGetDWithInput (poly_chUNFAs.comp hx) hk ⟨2, []⟩
      have hqs := poly_nfa_numStates.comp hA
      have hdl := ComputableInPolyTime.listGetDWithInput (poly_chUDLs.comp hx) hk []
      have hu2 := poly_vecGet.comp
        ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVecC.comp hf0)).prod hk)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hdl
          (poly_triIdx (hidxC.comp hf0) hqs hu2 hqs hq'v) false)
        (poly_edgeUpB' hc hA (hRC.comp hf0) hq'v hu0)
    have hu0 : ComputableInPolyTime
        (fun z : ((((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ) =>
          let q := z.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          let A := x.1.2.1.1.getD z.1.2 ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.1.getD z.1.2 []; let u2 := vecGet P maxQ uVec z.1.2
          let ut := x.2.2.1.1.getD z.1.2 0
          dl.getD ((x.2.1.1 * qs + z.2) * qs + ut) false &&
          (List.range qs).any fun q' =>
            dl.getD ((idx * qs + u2) * qs + q') false &&
            edgeUpB c.1.1 c.2.1 A R q' z.2) eU0 encBool := by
      have hf1 := ComputableInPolyTime.fst eK encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hx := hfX.comp hf0
      have hk := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hu0v := ComputableInPolyTime.snd eK encUnary
      have hA := ComputableInPolyTime.listGetDWithInput (poly_chUNFAs.comp hx) hk ⟨2, []⟩
      have hqs := poly_nfa_numStates.comp hA
      have hdl := ComputableInPolyTime.listGetDWithInput (poly_chUDLs.comp hx) hk []
      have hut := ComputableInPolyTime.listGetDWithInput (poly_chUTop.comp hx) hk 0
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hdl
          (poly_triIdx (poly_chIdx1.comp hx) hqs hu0v hqs hut) false)
        (ComputableInPolyTime.anyWith hq' ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hqs))
    have hk : ComputableInPolyTime
        (fun z : ((ChainCtx × List Bool) × ℕ) × ℕ =>
          let q := z.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          let A := x.1.2.1.1.getD z.2 ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.1.getD z.2 []; let u2 := vecGet P maxQ uVec z.2
          let ut := x.2.2.1.1.getD z.2 0
          decide (u2 < qs) &&
          (List.range qs).any fun u0 =>
            dl.getD ((x.2.1.1 * qs + u0) * qs + ut) false &&
            (List.range qs).any fun q' =>
              dl.getD ((idx * qs + u2) * qs + q') false &&
              edgeUpB c.1.1 c.2.1 A R q' u0) eK encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hx := hfX.comp hf0; have hc := hcC.comp hf0
      have hkv := ComputableInPolyTime.snd eCell encUnary
      have hA := ComputableInPolyTime.listGetDWithInput (poly_chUNFAs.comp hx) hkv ⟨2, []⟩
      have hqs := poly_nfa_numStates.comp hA
      have hu2 := poly_vecGet.comp
        ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVecC.comp hf0)).prod hkv)
      exact ComputableInPolyTime.bool_and' (poly_unary_lt' hu2 hqs)
        (ComputableInPolyTime.anyWith hu0 ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hqs))
    exact ComputableInPolyTime.allWith hk ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_chULen.comp hfX))
  -- Base step: downward check
  have hbaseD : ComputableInPolyTime
      (fun q : (ChainCtx × List Bool) × ℕ =>
        let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
        let dPow := powCapP P maxQ x.1.2.1.2.length
        let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
        let idx := q.2 / vs; let dVec := (q.2 % vs) % dPow
        let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
          (satTwoN c.1.1.roles.length P) idx
        (List.range x.1.2.1.2.length).all fun k =>
          let A := x.1.2.1.2.getD k ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.2.getD k []; let d1 := x.2.2.1.2.getD k 0
          let d2 := vecGet P maxQ dVec k
          decide (d1 < qs) && decide (d2 < qs) &&
          (List.range qs).any fun p' =>
            dl.getD ((x.2.1.1 * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2)
      eCell encBool := by
    let eK := encPair eCell encUnary
    have hp' : ComputableInPolyTime
        (fun z : (((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ =>
          let q := z.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let dVec := (q.2 % vs) % dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          let A := x.1.2.1.2.getD z.1.2 ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.2.getD z.1.2 []; let d1 := x.2.2.1.2.getD z.1.2 0
          let d2 := vecGet P maxQ dVec z.1.2
          dl.getD ((x.2.1.1 * qs + d1) * qs + z.2) false && edgeDownB c.1.1 A R z.2 d2)
        (encPair eK encUnary) encBool := by
      have hf1 := ComputableInPolyTime.fst eK encUnary
      have hf0 := (ComputableInPolyTime.fst eCell encUnary).comp hf1
      have hx := hfX.comp hf0; have hc := hcC.comp hf0
      have hk := (ComputableInPolyTime.snd eCell encUnary).comp hf1
      have hp'v := ComputableInPolyTime.snd eK encUnary
      have hA := ComputableInPolyTime.listGetDWithInput (poly_chDNFAs.comp hx) hk ⟨2, []⟩
      have hqs := poly_nfa_numStates.comp hA
      have hdl := ComputableInPolyTime.listGetDWithInput (poly_chDDLs.comp hx) hk []
      have hd1 := ComputableInPolyTime.listGetDWithInput (poly_chDTop.comp hx) hk 0
      have hd2 := poly_vecGet.comp
        ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVecC.comp hf0)).prod hk)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hdl
          (poly_triIdx (poly_chIdx1.comp hx) hqs hd1 hqs hp'v) false)
        (poly_edgeDownB' hc hA (hRC.comp hf0) hp'v hd2)
    have hk : ComputableInPolyTime
        (fun z : ((ChainCtx × List Bool) × ℕ) × ℕ =>
          let q := z.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let dVec := (q.2 % vs) % dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          let A := x.1.2.1.2.getD z.2 ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.2.getD z.2 []; let d1 := x.2.2.1.2.getD z.2 0
          let d2 := vecGet P maxQ dVec z.2
          decide (d1 < qs) && decide (d2 < qs) &&
          (List.range qs).any fun p' =>
            dl.getD ((x.2.1.1 * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2)
        eK encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hx := hfX.comp hf0; have hc := hcC.comp hf0
      have hkv := ComputableInPolyTime.snd eCell encUnary
      have hA := ComputableInPolyTime.listGetDWithInput (poly_chDNFAs.comp hx) hkv ⟨2, []⟩
      have hqs := poly_nfa_numStates.comp hA
      have hd1 := ComputableInPolyTime.listGetDWithInput (poly_chDTop.comp hx) hkv 0
      have hd2 := poly_vecGet.comp
        ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVecC.comp hf0)).prod hkv)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (poly_unary_lt' hd1 hqs) (poly_unary_lt' hd2 hqs))
        (ComputableInPolyTime.anyWith hp' ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hqs))
    exact ComputableInPolyTime.allWith hk ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_chDLen.comp hfX))
  have hbase := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (poly_mStepB' hcC (poly_chIdx1.comp hfX) hidxC) hbaseU)
    hbaseD
  -- Inductive step: `∃ code' < V`, `cur[code'] && mStep idx' idx && allU && allD`
  have hind : ComputableInPolyTime
      (fun q : (ChainCtx × List Bool) × ℕ =>
        let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length P
        let twoN := satTwoN c.1.1.roles.length P; let M := numMS numR twoM twoN
        let dPow := powCapP P maxQ x.1.2.1.2.length
        let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
        let V := min P (M * vs)
        let idx := q.2 / vs; let rem := q.2 % vs; let uVec := rem / dPow; let dVec := rem % dPow
        let R := msRMask numR twoM twoN idx
        (List.range V).any fun code' =>
          q.1.2.getD code' false &&
          let idx' := code' / vs; let rem' := code' % vs
          let uVec' := rem' / dPow; let dVec' := rem' % dPow
          mStepB c.1.1 c.1.2.1 P c.2.1 c.2.2.1 c.2.2.2 idx' idx &&
          (List.range x.1.2.1.1.length).all (fun k =>
            let A := x.1.2.1.1.getD k ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.1.getD k []
            let u1 := vecGet P maxQ uVec' k; let u2 := vecGet P maxQ uVec k
            decide (u1 < qs) && decide (u2 < qs) &&
            (List.range qs).any fun q' =>
              dl.getD ((idx * qs + u2) * qs + q') false && edgeUpB c.1.1 c.2.1 A R q' u1) &&
          (List.range x.1.2.1.2.length).all (fun k =>
            let A := x.1.2.1.2.getD k ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.2.getD k []
            let d1 := vecGet P maxQ dVec' k; let d2 := vecGet P maxQ dVec k
            decide (d1 < qs) && decide (d2 < qs) &&
            (List.range qs).any fun p' =>
              dl.getD ((idx' * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2))
      eCell encBool := by
    let eC' := encPair eCell encUnary
    have hf0 := ComputableInPolyTime.fst eCell encUnary
    have hc' := ComputableInPolyTime.snd eCell encUnary
    have hx' := hfX.comp hf0; have hcAut' := hcC.comp hf0
    have hvs' := hvsC.comp hf0; have hdPow' := hdPowC.comp hf0
    have hidx' := ComputableInPolyTime.unary_div' hc' hvs'
    have hrem' := ComputableInPolyTime.unary_mod' hc' hvs'
    have huVec' := ComputableInPolyTime.unary_div' hrem' hdPow'
    have hdVec' := ComputableInPolyTime.unary_mod' hrem' hdPow'
    have hallU : ComputableInPolyTime
        (fun w : ((ChainCtx × List Bool) × ℕ) × ℕ =>
          let q := w.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow; let uVec' := (w.2 % vs) / dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          (List.range x.1.2.1.1.length).all fun k =>
            let A := x.1.2.1.1.getD k ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.1.getD k []
            let u1 := vecGet P maxQ uVec' k; let u2 := vecGet P maxQ uVec k
            decide (u1 < qs) && decide (u2 < qs) &&
            (List.range qs).any fun q' =>
              dl.getD ((idx * qs + u2) * qs + q') false && edgeUpB c.1.1 c.2.1 A R q' u1)
        eC' encBool := by
      let eK := encPair eC' encUnary
      have hq' : ComputableInPolyTime
          (fun z : ((((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            let q := z.1.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2
            let maxQ := x.1.1.2; let dPow := powCapP P maxQ x.1.2.1.2.length
            let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
            let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow; let uVec' := (z.1.1.2 % vs) / dPow
            let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
              (satTwoN c.1.1.roles.length P) idx
            let A := x.1.2.1.1.getD z.1.2 ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.1.getD z.1.2 []
            let u1 := vecGet P maxQ uVec' z.1.2; let u2 := vecGet P maxQ uVec z.1.2
            dl.getD ((idx * qs + u2) * qs + z.2) false && edgeUpB c.1.1 c.2.1 A R z.2 u1)
          (encPair eK encUnary) encBool := by
        have hfk := ComputableInPolyTime.fst eK encUnary
        have hfc := (ComputableInPolyTime.fst eC' encUnary).comp hfk
        have hf0' := hf0.comp hfc; have hx := hx'.comp hfc; have hc := hcAut'.comp hfc
        have hk := (ComputableInPolyTime.snd eC' encUnary).comp hfk
        have hq'v := ComputableInPolyTime.snd eK encUnary
        have hA := ComputableInPolyTime.listGetDWithInput (poly_chUNFAs.comp hx) hk ⟨2, []⟩
        have hqs := poly_nfa_numStates.comp hA
        have hdl := ComputableInPolyTime.listGetDWithInput (poly_chUDLs.comp hx) hk []
        have hu1 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVec'.comp hfc)).prod hk)
        have hu2 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVecC.comp hf0')).prod hk)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bitsGetDWithInput hdl
            (poly_triIdx (hidxC.comp hf0') hqs hu2 hqs hq'v) false)
          (poly_edgeUpB' hc hA (hRC.comp hf0') hq'v hu1)
      have hk : ComputableInPolyTime
          (fun z : (((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ =>
            let q := z.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2
            let maxQ := x.1.1.2; let dPow := powCapP P maxQ x.1.2.1.2.length
            let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
            let idx := q.2 / vs; let uVec := (q.2 % vs) / dPow; let uVec' := (z.1.2 % vs) / dPow
            let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
              (satTwoN c.1.1.roles.length P) idx
            let A := x.1.2.1.1.getD z.2 ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.1.getD z.2 []
            let u1 := vecGet P maxQ uVec' z.2; let u2 := vecGet P maxQ uVec z.2
            decide (u1 < qs) && decide (u2 < qs) &&
            (List.range qs).any fun q' =>
              dl.getD ((idx * qs + u2) * qs + q') false && edgeUpB c.1.1 c.2.1 A R q' u1)
          eK encBool := by
        have hfc := ComputableInPolyTime.fst eC' encUnary
        have hf0' := hf0.comp hfc; have hx := hx'.comp hfc; have hc := hcAut'.comp hfc
        have hkv := ComputableInPolyTime.snd eC' encUnary
        have hA := ComputableInPolyTime.listGetDWithInput (poly_chUNFAs.comp hx) hkv ⟨2, []⟩
        have hqs := poly_nfa_numStates.comp hA
        have hu1 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVec'.comp hfc)).prod hkv)
        have hu2 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVecC.comp hf0')).prod hkv)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (poly_unary_lt' hu1 hqs) (poly_unary_lt' hu2 hqs))
          (ComputableInPolyTime.anyWith hq' ComputableInPolyTime.id'
            (ComputableInPolyTime.range.comp hqs))
      exact ComputableInPolyTime.allWith hk ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_chULen.comp hx'))
    have hallD : ComputableInPolyTime
        (fun w : ((ChainCtx × List Bool) × ℕ) × ℕ =>
          let q := w.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let idx := q.2 / vs; let dVec := (q.2 % vs) % dPow
          let idx' := w.2 / vs; let dVec' := (w.2 % vs) % dPow
          let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
            (satTwoN c.1.1.roles.length P) idx
          (List.range x.1.2.1.2.length).all fun k =>
            let A := x.1.2.1.2.getD k ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.2.getD k []
            let d1 := vecGet P maxQ dVec' k; let d2 := vecGet P maxQ dVec k
            decide (d1 < qs) && decide (d2 < qs) &&
            (List.range qs).any fun p' =>
              dl.getD ((idx' * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2)
        eC' encBool := by
      let eK := encPair eC' encUnary
      have hp' : ComputableInPolyTime
          (fun z : ((((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            let q := z.1.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2
            let maxQ := x.1.1.2; let dPow := powCapP P maxQ x.1.2.1.2.length
            let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
            let idx := q.2 / vs; let dVec := (q.2 % vs) % dPow
            let idx' := z.1.1.2 / vs; let dVec' := (z.1.1.2 % vs) % dPow
            let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
              (satTwoN c.1.1.roles.length P) idx
            let A := x.1.2.1.2.getD z.1.2 ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.2.getD z.1.2 []
            let d1 := vecGet P maxQ dVec' z.1.2; let d2 := vecGet P maxQ dVec z.1.2
            dl.getD ((idx' * qs + d1) * qs + z.2) false && edgeDownB c.1.1 A R z.2 d2)
          (encPair eK encUnary) encBool := by
        have hfk := ComputableInPolyTime.fst eK encUnary
        have hfc := (ComputableInPolyTime.fst eC' encUnary).comp hfk
        have hf0' := hf0.comp hfc; have hx := hx'.comp hfc; have hc := hcAut'.comp hfc
        have hk := (ComputableInPolyTime.snd eC' encUnary).comp hfk
        have hp'v := ComputableInPolyTime.snd eK encUnary
        have hA := ComputableInPolyTime.listGetDWithInput (poly_chDNFAs.comp hx) hk ⟨2, []⟩
        have hqs := poly_nfa_numStates.comp hA
        have hdl := ComputableInPolyTime.listGetDWithInput (poly_chDDLs.comp hx) hk []
        have hd1 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVec'.comp hfc)).prod hk)
        have hd2 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVecC.comp hf0')).prod hk)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bitsGetDWithInput hdl
            (poly_triIdx (hidx'.comp hfc) hqs hd1 hqs hp'v) false)
          (poly_edgeDownB' hc hA (hRC.comp hf0') hp'v hd2)
      have hk : ComputableInPolyTime
          (fun z : (((ChainCtx × List Bool) × ℕ) × ℕ) × ℕ =>
            let q := z.1.1; let x := q.1.1; let c := x.1.1.1; let P := c.1.2.2
            let maxQ := x.1.1.2; let dPow := powCapP P maxQ x.1.2.1.2.length
            let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
            let idx := q.2 / vs; let dVec := (q.2 % vs) % dPow
            let idx' := z.1.2 / vs; let dVec' := (z.1.2 % vs) % dPow
            let R := msRMask c.2.2.2.length (satTwoM c.1.1.concepts.length P)
              (satTwoN c.1.1.roles.length P) idx
            let A := x.1.2.1.2.getD z.2 ⟨2, []⟩; let qs := A.numStates
            let dl := x.1.2.2.2.getD z.2 []
            let d1 := vecGet P maxQ dVec' z.2; let d2 := vecGet P maxQ dVec z.2
            decide (d1 < qs) && decide (d2 < qs) &&
            (List.range qs).any fun p' =>
              dl.getD ((idx' * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2)
          eK encBool := by
        have hfc := ComputableInPolyTime.fst eC' encUnary
        have hf0' := hf0.comp hfc; have hx := hx'.comp hfc; have hc := hcAut'.comp hfc
        have hkv := ComputableInPolyTime.snd eC' encUnary
        have hA := ComputableInPolyTime.listGetDWithInput (poly_chDNFAs.comp hx) hkv ⟨2, []⟩
        have hqs := poly_nfa_numStates.comp hA
        have hd1 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVec'.comp hfc)).prod hkv)
        have hd2 := poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVecC.comp hf0')).prod hkv)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (poly_unary_lt' hd1 hqs) (poly_unary_lt' hd2 hqs))
          (ComputableInPolyTime.anyWith hp' ComputableInPolyTime.id'
            (ComputableInPolyTime.range.comp hqs))
      exact ComputableInPolyTime.allWith hk ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_chDLen.comp hx'))
    have hbody := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput (hcurC.comp hf0) hc' false)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (poly_mStepB' hcAut' hidx' (hidxC.comp hf0)) hallU) hallD)
    exact ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_chV.comp hfX))
  have hcell := ComputableInPolyTime.bool_or' hbase hind
  have hstep : ComputableInPolyTime
      (fun q : ChainCtx × List Bool =>
        let x := q.1; let c := x.1.1.1; let P := c.1.2.2; let maxQ := x.1.1.2
        let numR := c.2.2.2.length; let twoM := satTwoM c.1.1.concepts.length P
        let twoN := satTwoN c.1.1.roles.length P; let M := numMS numR twoM twoN
        let uLen := x.1.2.1.1.length; let dLen := x.1.2.1.2.length
        let uPow := powCapP P maxQ uLen; let dPow := powCapP P maxQ dLen
        let V := min P (M * min P (uPow * dPow)); let vecSpace := min P (uPow * dPow)
        (List.range V).map fun code =>
          let idx := code / vecSpace; let rem := code % vecSpace
          let uVec := rem / dPow; let dVec := rem % dPow
          let R := msRMask numR twoM twoN idx
          (mStepB c.1.1 c.1.2.1 P c.2.1 c.2.2.1 c.2.2.2 x.2.1.1 idx &&
            (List.range uLen).all (fun k =>
              let A := x.1.2.1.1.getD k ⟨2, []⟩; let qs := A.numStates
              let dl := x.1.2.2.1.getD k []; let u2 := vecGet P maxQ uVec k
              let ut := x.2.2.1.1.getD k 0
              decide (u2 < qs) &&
              (List.range qs).any fun u0 =>
                dl.getD ((x.2.1.1 * qs + u0) * qs + ut) false &&
                (List.range qs).any fun q' =>
                  dl.getD ((idx * qs + u2) * qs + q') false &&
                  edgeUpB c.1.1 c.2.1 A R q' u0) &&
            (List.range dLen).all (fun k =>
              let A := x.1.2.1.2.getD k ⟨2, []⟩; let qs := A.numStates
              let dl := x.1.2.2.2.getD k []; let d1 := x.2.2.1.2.getD k 0
              let d2 := vecGet P maxQ dVec k
              decide (d1 < qs) && decide (d2 < qs) &&
              (List.range qs).any fun p' =>
                dl.getD ((x.2.1.1 * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2)) ||
          (List.range V).any fun code' =>
            q.2.getD code' false &&
            let idx' := code' / vecSpace; let rem' := code' % vecSpace
            let uVec' := rem' / dPow; let dVec' := rem' % dPow
            mStepB c.1.1 c.1.2.1 P c.2.1 c.2.2.1 c.2.2.2 idx' idx &&
            (List.range uLen).all (fun k =>
              let A := x.1.2.1.1.getD k ⟨2, []⟩; let qs := A.numStates
              let dl := x.1.2.2.1.getD k []
              let u1 := vecGet P maxQ uVec' k; let u2 := vecGet P maxQ uVec k
              decide (u1 < qs) && decide (u2 < qs) &&
              (List.range qs).any fun q' =>
                dl.getD ((idx * qs + u2) * qs + q') false && edgeUpB c.1.1 c.2.1 A R q' u1) &&
            (List.range dLen).all (fun k =>
              let A := x.1.2.1.2.getD k ⟨2, []⟩; let qs := A.numStates
              let dl := x.1.2.2.2.getD k []
              let d1 := vecGet P maxQ dVec' k; let d2 := vecGet P maxQ dVec k
              decide (d1 < qs) && decide (d2 < qs) &&
              (List.range qs).any fun p' =>
                dl.getD ((idx' * qs + d1) * qs + p') false && edgeDownB c.1.1 A R p' d2))
      eStep encBits :=
    ((bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_chV.comp (ComputableInPolyTime.fst _ _))))).of_enc_eq
      fun _ => by congr 1
  have hreach := poly_boolFixpoint ComputableInPolyTime.id' poly_chV hstep
  -- Final check over `code < V`
  have hfinU : ComputableInPolyTime
      (fun q : (ChainCtx × List Bool) × ℕ =>
        let x := q.1.1; let P := x.1.1.1.1.2.2; let maxQ := x.1.1.2
        let dPow := powCapP P maxQ x.1.2.1.2.length
        let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
        let uVec := (q.2 % vs) / dPow
        (List.range x.1.2.1.1.length).all fun k => vecGet P maxQ uVec k == x.2.2.2.1.getD k 0)
      eCell encBool := by
    have hk : ComputableInPolyTime
        (fun z : ((ChainCtx × List Bool) × ℕ) × ℕ =>
          let q := z.1; let x := q.1.1; let P := x.1.1.1.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let uVec := (q.2 % vs) / dPow
          vecGet P maxQ uVec z.2 == x.2.2.2.1.getD z.2 0) (encPair eCell encUnary) encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hkv := ComputableInPolyTime.snd eCell encUnary
      have hx := hfX.comp hf0; have hc := hcC.comp hf0
      exact ComputableInPolyTime.unary_beq
        (poly_vecGet.comp
          ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (huVecC.comp hf0)).prod hkv))
        (ComputableInPolyTime.listGetDWithInput (poly_chUBot.comp hx) hkv 0)
    exact ComputableInPolyTime.allWith hk ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_chULen.comp hfX))
  have hfinD : ComputableInPolyTime
      (fun q : (ChainCtx × List Bool) × ℕ =>
        let x := q.1.1; let P := x.1.1.1.1.2.2; let maxQ := x.1.1.2
        let dPow := powCapP P maxQ x.1.2.1.2.length
        let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
        let dVec := (q.2 % vs) % dPow
        (List.range x.1.2.1.2.length).all fun k =>
          let A := x.1.2.1.2.getD k ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.2.getD k []
          dl.getD ((x.2.1.2 * qs + vecGet P maxQ dVec k) * qs + x.2.2.2.2.getD k 0) false)
      eCell encBool := by
    have hk : ComputableInPolyTime
        (fun z : ((ChainCtx × List Bool) × ℕ) × ℕ =>
          let q := z.1; let x := q.1.1; let P := x.1.1.1.1.2.2; let maxQ := x.1.1.2
          let dPow := powCapP P maxQ x.1.2.1.2.length
          let vs := min P (powCapP P maxQ x.1.2.1.1.length * dPow)
          let dVec := (q.2 % vs) % dPow
          let A := x.1.2.1.2.getD z.2 ⟨2, []⟩; let qs := A.numStates
          let dl := x.1.2.2.2.getD z.2 []
          dl.getD ((x.2.1.2 * qs + vecGet P maxQ dVec z.2) * qs + x.2.2.2.2.getD z.2 0) false)
        (encPair eCell encUnary) encBool := by
      have hf0 := ComputableInPolyTime.fst eCell encUnary
      have hkv := ComputableInPolyTime.snd eCell encUnary
      have hx := hfX.comp hf0; have hc := hcC.comp hf0
      have hA := ComputableInPolyTime.listGetDWithInput (poly_chDNFAs.comp hx) hkv ⟨2, []⟩
      have hqs := poly_nfa_numStates.comp hA
      have hdl := ComputableInPolyTime.listGetDWithInput (poly_chDDLs.comp hx) hkv []
      have hdEnd := poly_vecGet.comp
        ((((poly_autP.comp hc).prod (poly_chMaxQ.comp hx)).prod (hdVecC.comp hf0)).prod hkv)
      have hdBot := ComputableInPolyTime.listGetDWithInput (poly_chDBot.comp hx) hkv 0
      exact ComputableInPolyTime.bitsGetDWithInput hdl
        (poly_triIdx (poly_chIdx2.comp hx) hqs hdEnd hqs hdBot) false
    exact ComputableInPolyTime.allWith hk ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_chDLen.comp hfX))
  have hfinBody := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bitsGetDWithInput hcurC hcodeC false)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hidxC (poly_chIdx2.comp hfX)) hfinU) hfinD)
  exact (ComputableInPolyTime.anyWith hfinBody (ComputableInPolyTime.id'.prod hreach)
    (ComputableInPolyTime.range.comp poly_chV)).of_enc_eq fun _ => by congr 1

end Papers.arxiv_2203_09361
