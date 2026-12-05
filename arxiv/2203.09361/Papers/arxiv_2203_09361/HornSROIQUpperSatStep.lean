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

public import Papers.arxiv_2203_09361.HornSROIQUpperSatBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Computability of `satClosureB`

This module proves `ComputableInPolyTime` for the precomputed role tables (`satInvTbl`,
`satSupTbl`, `satInvMaskTbl`), the 7 saturation step functions (`satStepBot`..`satStepRls`),
`satStepB`, and `satClosureB`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Poly-Time Precomputed Role Tables -/

theorem poly_invFinN :
    ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => invFinN p.1 p.2)
      (encPair encHornALCHOIQTBox encUnary) encUnary := by
  let eIn := encPair encHornALCHOIQTBox encUnary
  have hT := ComputableInPolyTime.fst encHornALCHOIQTBox encUnary
  have hj := ComputableInPolyTime.snd encHornALCHOIQTBox encUnary
  have hroles : ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => p.1.roles)
      eIn (encList encNat) := poly_alchoiq_roles.comp hT
  have hr : ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => p.1.roles.getD p.2 0)
      eIn encNat :=
    ComputableInPolyTime.listGetDWithInput hroles hj 0
  have hinv : ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => invRole (p.1.roles.getD p.2 0))
      eIn encNat := poly_invRole.comp hr
  have hidx : ComputableInPolyTime
      (fun p : HornALCHOIQTBox × ℕ => p.1.roles.idxOf? (invRole (p.1.roles.getD p.2 0)))
      eIn (encOption encUnary) :=
    (poly_list_idxOf? encNat).comp (hroles.prod hinv)
  exact ComputableInPolyTime.optionGetDWithInput hidx hj

theorem poly_supClosureBits :
    ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => supClosureBits p.1 p.2)
      (encPair encHornALCHOIQTBox encUnary) encBits := by
  let eIn := encPair encHornALCHOIQTBox encUnary
  let ePar := encPair encHornALCHOIQTBox encUnary
  let eSt := encPair ePar encBits
  have hV : ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => p.1.roles.length) eIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (poly_alchoiq_roles.comp (ComputableInPolyTime.fst encHornALCHOIQTBox encUnary))
  have haxCheck : ComputableInPolyTime
      (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) × HornALCHOIQAxiom =>
        match q.2 with
        | .roleSub r s =>
          match q.1.1.1.roles.idxOf? r, q.1.1.1.roles.idxOf? s with
          | some jr, some js =>
            (q.1.1.2.getD jr false && (q.1.2 == js)) ||
            (q.1.1.2.getD (invFinN q.1.1.1 jr) false && (q.1.2 == invFinN q.1.1.1 js))
          | _, _ => false
        | _ => false)
      (encPair (encPair (encPair encHornALCHOIQTBox encBits) encUnary) encHornALCHOIQAxiom)
      encBool := by
    let eQ := encPair (encPair (encPair encHornALCHOIQTBox encBits) encUnary) encHornALCHOIQAxiom
    have hT : ComputableInPolyTime (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) ×
        HornALCHOIQAxiom =>
        q.1.1.1) eQ encHornALCHOIQTBox :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hst : ComputableInPolyTime (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) ×
        HornALCHOIQAxiom =>
        q.1.1.2) eQ encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hk : ComputableInPolyTime (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) ×
        HornALCHOIQAxiom =>
        q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hax : ComputableInPolyTime (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) ×
        HornALCHOIQAxiom =>
        q.2) eQ encHornALCHOIQAxiom := ComputableInPolyTime.snd _ _
    have hroles := poly_alchoiq_roles.comp hT
    have hir : ComputableInPolyTime (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) ×
        HornALCHOIQAxiom =>
        q.1.1.1.roles.idxOf? (axArg1 q.2)) eQ (encOption encUnary) :=
      (poly_list_idxOf? encNat).comp (hroles.prod (poly_axArg1.comp hax))
    have his : ComputableInPolyTime (fun q : ((HornALCHOIQTBox × List Bool) × ℕ) ×
        HornALCHOIQAxiom =>
        q.1.1.1.roles.idxOf? (axArg2 q.2)) eQ (encOption encUnary) :=
      (poly_list_idxOf? encNat).comp (hroles.prod (poly_axArg2.comp hax))
    have hjr := ComputableInPolyTime.optionGetDWithInput hir
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjs := ComputableInPolyTime.optionGetDWithInput his
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hinvJr := poly_invFinN.comp (hT.prod hjr)
    have hinvJs := poly_invFinN.comp (hT.prod hjs)
    have h1 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput hst hjr false)
      (ComputableInPolyTime.unary_beq hk hjs)
    have h2 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput hst hinvJr false)
      (ComputableInPolyTime.unary_beq hk hinvJs)
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const (encOut :=
        encUnary) 5))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.optionIsSome hir) (ComputableInPolyTime.optionIsSome his))
    exact (ComputableInPolyTime.bool_and' hcond
        (ComputableInPolyTime.bool_or' h1 h2)).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨⟨T, st⟩, k⟩, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | roleSub r s =>
        simp only [axTag_eq6, axArg1_eq6, axArg2_eq6, beq_self_eq_true, Bool.true_and]
        cases T.roles.idxOf? r <;> cases T.roles.idxOf? s <;> rfl
      | _ => rfl
  have hcell : ComputableInPolyTime
      (fun r : ((HornALCHOIQTBox × ℕ) × List Bool) × ℕ =>
        (r.2 == r.1.1.2) ||
        r.1.1.1.axioms.any fun ax => match ax with
          | .roleSub r' s' =>
            match r.1.1.1.roles.idxOf? r', r.1.1.1.roles.idxOf? s' with
            | some jr, some js =>
              (r.1.2.getD jr false && (r.2 == js)) ||
              (r.1.2.getD (invFinN r.1.1.1 jr) false && (r.2 == invFinN r.1.1.1 js))
            | _, _ => false
          | _ => false)
      (encPair eSt encUnary) encBool := by
    let eR := encPair eSt encUnary
    have hT : ComputableInPolyTime (fun r : ((HornALCHOIQTBox × ℕ) × List Bool) × ℕ => r.1.1.1)
        eR encHornALCHOIQTBox :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolyTime (fun r : ((HornALCHOIQTBox × ℕ) × List Bool) × ℕ => r.1.1.2)
        eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hst : ComputableInPolyTime (fun r : ((HornALCHOIQTBox × ℕ) × List Bool) × ℕ => r.1.2)
        eR encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hk : ComputableInPolyTime (fun r : ((HornALCHOIQTBox × ℕ) × List Bool) × ℕ => r.2)
        eR encUnary := ComputableInPolyTime.snd _ _
    have hany := ComputableInPolyTime.anyWith haxCheck ((hT.prod hst).prod hk)
      (poly_alchoiq_axioms.comp hT)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_beq hk hj) hany
  have hstep : ComputableInPolyTime
      (fun q : (HornALCHOIQTBox × ℕ) × List Bool =>
        (List.range q.1.1.roles.length).map fun k =>
          (k == q.1.2) ||
          q.1.1.axioms.any fun ax => match ax with
            | .roleSub r s =>
              match q.1.1.roles.idxOf? r, q.1.1.roles.idxOf? s with
              | some jr, some js =>
                (q.2.getD jr false && (k == js)) ||
                (q.2.getD (invFinN q.1.1 jr) false && (k == invFinN q.1.1 js))
              | _, _ => false
            | _ => false)
      eSt encBits := by
    have hrange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (poly_alchoiq_roles.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst ePar encBits))))
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id' hrange)
  exact poly_boolFixpoint ComputableInPolyTime.id' hV hstep

theorem poly_bitsToMaskP :
    ComputableInPolyTime (fun p : ℕ × List Bool => bitsToMaskP p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  let eIn := encPair encUnary encBits
  have hP := ComputableInPolyTime.fst encUnary encBits
  have hbs := ComputableInPolyTime.snd encUnary encBits
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) eIn encUnary :=
    (ComputableInPolyTime.length_list encBool).comp ((bits_encList_polyTime encBool).1.comp hbs)
  have hrange := ComputableInPolyTime.range.comp hlen
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ =>
        if q.1.1.2.getD q.2 false then min q.1.1.1 (q.1.2 ||| min q.1.1.1 (2 ^ q.2)) else q.1.2)
      (encPair (encPair eIn encUnary) encUnary) encUnary := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hPq : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hbsq : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.2) eQ encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hacc : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hpow := poly_maskTwoPowP.comp (hPq.prod hj)
    have hor := poly_maskOrP.comp ((hPq.prod hacc).prod hpow)
    exact ComputableInPolyTime.ite (ComputableInPolyTime.bitsGetDWithInput hbsq hj false) hor hacc
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := eIn) (encA := encUnary) (encB := encUnary)
    (par := id) (list := fun p => List.range p.2.length) (init := fun _ => 0)
    (step := fun p acc j => if p.2.getD j false then min p.1 (acc ||| min p.1 (2 ^ j)) else acc)
    ComputableInPolyTime.id' hrange (ComputableInPolyTime.const (encOut := encUnary) 0) hstep
    (invariant := fun p _ acc => acc ≤ p.1)
    (fun _ => Nat.zero_le _)
    (fun p _ acc _ _ hacc => by split_ifs <;> [exact min_le_left _ _; exact hacc])
    (size := fun p => p.1)
    hP.polyBounded
    (fun p _ acc _ hacc => by simp only [encUnary_apply, List.length_replicate]; exact hacc)
  exact hfold.1

theorem poly_invMaskP :
    ComputableInPolyTime (fun p : (HornALCHOIQTBox × ℕ) × ℕ => invMaskP p.1.1 p.1.2 p.2)
      (encPair (encPair encHornALCHOIQTBox encUnary) encUnary) encUnary := by
  let eIn := encPair (encPair encHornALCHOIQTBox encUnary) encUnary
  have hT : ComputableInPolyTime (fun p : (HornALCHOIQTBox × ℕ) × ℕ => p.1.1)
      eIn encHornALCHOIQTBox :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hP : ComputableInPolyTime (fun p : (HornALCHOIQTBox × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hrange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_roles.comp hT))
  have hstep : ComputableInPolyTime
      (fun q : (((HornALCHOIQTBox × ℕ) × ℕ) × ℕ) × ℕ =>
        if maskBit q.1.1.2 q.2 then
          min q.1.1.1.2 (q.1.2 ||| min q.1.1.1.2 (2 ^ invFinN q.1.1.1.1 q.2))
        else q.1.2)
      (encPair (encPair eIn encUnary) encUnary) encUnary := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hTq : ComputableInPolyTime (fun q : (((HornALCHOIQTBox × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
        eQ encHornALCHOIQTBox :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hPq : ComputableInPolyTime (fun q : (((HornALCHOIQTBox × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hmq : ComputableInPolyTime (fun q : (((HornALCHOIQTBox × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hacc : ComputableInPolyTime (fun q : (((HornALCHOIQTBox × ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (((HornALCHOIQTBox × ℕ) × ℕ) × ℕ) × ℕ => q.2)
        eQ encUnary := ComputableInPolyTime.snd _ _
    have hbit := poly_maskBit.comp (hmq.prod hj)
    have hinv := poly_invFinN.comp (hTq.prod hj)
    have hpow := poly_maskTwoPowP.comp (hPq.prod hinv)
    have hor := poly_maskOrP.comp ((hPq.prod hacc).prod hpow)
    exact ComputableInPolyTime.ite hbit hor hacc
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := eIn) (encA := encUnary) (encB := encUnary)
    (par := id) (list := fun p => List.range p.1.1.roles.length) (init := fun _ => 0)
    (step := fun p acc j =>
      if maskBit p.2 j then min p.1.2 (acc ||| min p.1.2 (2 ^ invFinN p.1.1 j)) else acc)
    ComputableInPolyTime.id' hrange (ComputableInPolyTime.const (encOut := encUnary) 0) hstep
    (invariant := fun p _ acc => acc ≤ p.1.2)
    (fun _ => Nat.zero_le _)
    (fun p _ acc _ _ hacc => by split_ifs <;> [exact min_le_left _ _; exact hacc])
    (size := fun p => p.1.2)
    hP.polyBounded
    (fun p _ acc _ hacc => by simp only [encUnary_apply, List.length_replicate]; exact hacc)
  exact hfold.1

theorem poly_satInvTbl :
    ComputableInPolyTime satInvTbl encHornALCHOIQTBox (encList encUnary) := by
  rw [show satInvTbl = fun T => (List.range T.roles.length).map (invFinN T) from
    funext satInvTbl_def]
  have hrange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp poly_alchoiq_roles)
  exact ComputableInPolyTime.mapWith poly_invFinN ComputableInPolyTime.id' hrange

theorem poly_satSupTbl :
    ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => satSupTbl p.1 p.2)
      (encPair encHornALCHOIQTBox encUnary) (encList encUnary) := by
  let eIn := encPair encHornALCHOIQTBox encUnary
  have hT := ComputableInPolyTime.fst encHornALCHOIQTBox encUnary
  have hrange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_roles.comp hT))
  have hbody : ComputableInPolyTime
      (fun q : (HornALCHOIQTBox × ℕ) × ℕ => bitsToMaskP q.1.2 (supClosureBits q.1.1 q.2))
      (encPair eIn encUnary) encUnary := by
    let eQ := encPair eIn encUnary
    have hTq : ComputableInPolyTime (fun q : (HornALCHOIQTBox × ℕ) × ℕ => q.1.1) eQ
        encHornALCHOIQTBox :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hPq : ComputableInPolyTime (fun q : (HornALCHOIQTBox × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (HornALCHOIQTBox × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact poly_bitsToMaskP.comp (hPq.prod (poly_supClosureBits.comp (hTq.prod hj)))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrange

theorem poly_satInvMaskTbl :
    ComputableInPolyTime (fun p : HornALCHOIQTBox × ℕ => satInvMaskTbl p.1 p.2)
      (encPair encHornALCHOIQTBox encUnary) (encList encUnary) := by
  let eIn := encPair encHornALCHOIQTBox encUnary
  have hT := ComputableInPolyTime.fst encHornALCHOIQTBox encUnary
  have hP := ComputableInPolyTime.snd encHornALCHOIQTBox encUnary
  have hn := (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_roles.comp hT)
  have hrange := ComputableInPolyTime.range.comp (poly_maskTwoPowP.comp (hP.prod hn))
  exact ComputableInPolyTime.mapWith poly_invMaskP ComputableInPolyTime.id' hrange

/-! ### Shared Saturation Context Encoding and Block Accessor Combinators -/

/-- Packed parameter + bit-vector context for `satStep*`. -/
abbrev SatCtx :=
  (((HornALCHOIQTBox × State) × (List ℕ × ℕ)) × ((List ℕ × List ℕ) × (List ℕ × List Bool)))

/-- Polynomial-time encoding for `SatCtx`. -/
@[expose] def encSatCtx : SatCtx ↪ List Bool :=
  encPair (encPair (encPair encHornALCHOIQTBox encState) (encPair (encList encNat) encUnary))
    (encPair (encPair (encList encUnary) (encList encUnary))
      (encPair (encList encUnary) encBits))

theorem poly_ctxT : ComputableInPolyTime (fun c : SatCtx => c.1.1.1)
    encSatCtx encHornALCHOIQTBox :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))

theorem poly_ctxS : ComputableInPolyTime (fun c : SatCtx => c.1.1.2)
    encSatCtx encState :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))

theorem poly_ctxO : ComputableInPolyTime (fun c : SatCtx => c.1.2.1)
    encSatCtx (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))

theorem poly_ctxP : ComputableInPolyTime (fun c : SatCtx => c.1.2.2)
    encSatCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))

theorem poly_ctxInv : ComputableInPolyTime (fun c : SatCtx => c.2.1.1)
    encSatCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))

theorem poly_ctxSup : ComputableInPolyTime (fun c : SatCtx => c.2.1.2)
    encSatCtx (encList encUnary) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))

theorem poly_ctxInvM : ComputableInPolyTime (fun c : SatCtx => c.2.2.1)
    encSatCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))

theorem poly_ctxSt : ComputableInPolyTime (fun c : SatCtx => c.2.2.2)
    encSatCtx encBits :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))

theorem poly_ctxM : ComputableInPolyTime (fun c : SatCtx => c.1.1.1.concepts.length)
    encSatCtx encUnary :=
  (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_concepts.comp poly_ctxT)

theorem poly_ctxN : ComputableInPolyTime (fun c : SatCtx => c.1.1.1.roles.length)
    encSatCtx encUnary :=
  (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_roles.comp poly_ctxT)

theorem poly_ctxKO : ComputableInPolyTime (fun c : SatCtx => c.1.2.1.length)
    encSatCtx encUnary :=
  (ComputableInPolyTime.length_list encNat).comp poly_ctxO

theorem poly_ctxTwoM :
    ComputableInPolyTime (fun c : SatCtx => satTwoM c.1.1.1.concepts.length c.1.2.2)
      encSatCtx encUnary :=
  poly_maskTwoPowP.comp (poly_ctxP.prod poly_ctxM)

theorem poly_ctxTwoN :
    ComputableInPolyTime (fun c : SatCtx => satTwoN c.1.1.1.roles.length c.1.2.2)
      encSatCtx encUnary :=
  poly_maskTwoPowP.comp (poly_ctxP.prod poly_ctxN)

theorem poly_ctxU :
    ComputableInPolyTime (fun c : SatCtx => satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2)
      encSatCtx encUnary :=
  ComputableInPolyTime.unary_add' poly_ctxKO poly_ctxTwoM

theorem poly_satOffNam {γ : Type} {e : γ ↪ List Bool} {fU : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) :
    ComputableInPolyTime (fun x => satOffNam (fU x)) e encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1) hU

theorem poly_satOffEq {γ : Type} {e : γ ↪ List Bool} {fU : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) :
    ComputableInPolyTime (fun x => satOffEq (fU x)) e encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hU)

theorem poly_satOffCon {γ : Type} {e : γ ↪ List Bool} {fU : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) :
    ComputableInPolyTime (fun x => satOffCon (fU x)) e encUnary :=
  ComputableInPolyTime.unary_add' (poly_satOffEq hU) (ComputableInPolyTime.unary_mul' hU hU)

theorem poly_satOffRol {γ : Type} {e : γ ↪ List Bool} {fU fm : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hm : ComputableInPolyTime fm e encUnary) :
    ComputableInPolyTime (fun x => satOffRol (fU x) (fm x)) e encUnary :=
  ComputableInPolyTime.unary_add' (poly_satOffCon hU) (ComputableInPolyTime.unary_mul' hm hU)

theorem poly_satOffRls {γ : Type} {e : γ ↪ List Bool} {fU fm fn : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hm : ComputableInPolyTime fm e encUnary)
    (hn : ComputableInPolyTime fn e encUnary) :
    ComputableInPolyTime (fun x => satOffRls (fU x) (fm x) (fn x)) e encUnary :=
  ComputableInPolyTime.unary_add' (poly_satOffRol hU hm)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hn hU) hU)

theorem poly_satGetAct {γ : Type} {e : γ ↪ List Bool} {fst : γ → List Bool} {fu : γ → ℕ}
    (hst : ComputableInPolyTime fst e encBits) (hu : ComputableInPolyTime fu e encUnary) :
    ComputableInPolyTime (fun x => satGetAct (fst x) (fu x)) e encBool :=
  ComputableInPolyTime.bitsGetDWithInput hst
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1) hu) false

theorem poly_satGetNam {γ : Type} {e : γ ↪ List Bool} {fU : γ → ℕ}
    {fst : γ → List Bool} {fu : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hst : ComputableInPolyTime fst e encBits)
    (hu : ComputableInPolyTime fu e encUnary) :
    ComputableInPolyTime (fun x => satGetNam (fU x) (fst x) (fu x)) e encBool :=
  ComputableInPolyTime.bitsGetDWithInput hst
    (ComputableInPolyTime.unary_add' (poly_satOffNam hU) hu) false

theorem poly_satGetEq {γ : Type} {e : γ ↪ List Bool} {fU : γ → ℕ}
    {fst : γ → List Bool} {fu fv : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hst : ComputableInPolyTime fst e encBits)
    (hu : ComputableInPolyTime fu e encUnary) (hv : ComputableInPolyTime fv e encUnary) :
    ComputableInPolyTime (fun x => satGetEq (fU x) (fst x) (fu x) (fv x)) e encBool :=
  ComputableInPolyTime.bitsGetDWithInput hst
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (poly_satOffEq hU) (ComputableInPolyTime.unary_mul' hu hU))
      hv) false

theorem poly_satGetCon {γ : Type} {e : γ ↪ List Bool} {fU : γ → ℕ}
    {fst : γ → List Bool} {fi fu : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hst : ComputableInPolyTime fst e encBits)
    (hi : ComputableInPolyTime fi e encUnary) (hu : ComputableInPolyTime fu e encUnary) :
    ComputableInPolyTime (fun x => satGetCon (fU x) (fst x) (fi x) (fu x)) e encBool :=
  ComputableInPolyTime.bitsGetDWithInput hst
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (poly_satOffCon hU) (ComputableInPolyTime.unary_mul' hi hU))
      hu) false

theorem poly_satGetRol {γ : Type} {e : γ ↪ List Bool} {fU fm : γ → ℕ}
    {fst : γ → List Bool} {fj fu fv : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hm : ComputableInPolyTime fm e encUnary)
    (hst : ComputableInPolyTime fst e encBits) (fj_h : ComputableInPolyTime fj e encUnary)
    (hu : ComputableInPolyTime fu e encUnary) (hv : ComputableInPolyTime fv e encUnary) :
    ComputableInPolyTime (fun x => satGetRol (fU x) (fm x) (fst x) (fj x) (fu x) (fv x)) e
      encBool :=
  ComputableInPolyTime.bitsGetDWithInput hst
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (poly_satOffRol hU hm)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' fj_h hU) hu) hU))
      hv) false

theorem poly_satGetRls {γ : Type} {e : γ ↪ List Bool} {fU fm fn : γ → ℕ}
    {fst : γ → List Bool} {fR fu fv : γ → ℕ}
    (hU : ComputableInPolyTime fU e encUnary) (hm : ComputableInPolyTime fm e encUnary)
    (hn : ComputableInPolyTime fn e encUnary) (hst : ComputableInPolyTime fst e encBits)
    (hR : ComputableInPolyTime fR e encUnary) (hu : ComputableInPolyTime fu e encUnary)
    (hv : ComputableInPolyTime fv e encUnary) :
    ComputableInPolyTime (fun x => satGetRls (fU x) (fm x) (fn x) (fst x) (fR x) (fu x) (fv x)) e
      encBool :=
  ComputableInPolyTime.bitsGetDWithInput hst
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (poly_satOffRls hU hm hn)
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hR hU) hu) hU))
      hv) false

/-! ### Poly-Time Proofs for the 7 Saturation Step Functions -/

/-- Helper: checking `lhs.all (fun c => match T.concepts.idxOf? c with | some ic =>
    satGetCon U st ic u | none => true)`. -/
private theorem poly_lhsAllCon :
    ComputableInPolyTime
      (fun q : ((SatCtx × ℕ) × List ℕ) =>
        let U := satU q.1.1.1.2.1.length q.1.1.1.1.1.concepts.length q.1.1.1.2.2
        q.2.all fun c => match q.1.1.1.1.1.concepts.idxOf? c with
          | some ic => satGetCon U q.1.1.2.2.2 ic q.1.2
          | none => true)
      (encPair (encPair encSatCtx encUnary) (encList encNat)) encBool := by
  let eIn := encPair (encPair encSatCtx encUnary) (encList encNat)
  have hElem : ComputableInPolyTime
      (fun r : (SatCtx × ℕ) × ℕ =>
        let U := satU r.1.1.1.2.1.length r.1.1.1.1.1.concepts.length r.1.1.1.2.2
        match r.1.1.1.1.1.concepts.idxOf? r.2 with
        | some ic => satGetCon U r.1.1.2.2.2 ic r.1.2
        | none => true)
      (encPair (encPair encSatCtx encUnary) encNat) encBool := by
    let eR := encPair (encPair encSatCtx encUnary) encNat
    have hc : ComputableInPolyTime (fun r : (SatCtx × ℕ) × ℕ => r.1.1) eR encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hu : ComputableInPolyTime (fun r : (SatCtx × ℕ) × ℕ => r.1.2) eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hcon : ComputableInPolyTime (fun r : (SatCtx × ℕ) × ℕ => r.2) eR encNat :=
      ComputableInPolyTime.snd _ _
    have hidx := (poly_list_idxOf? encNat).comp
      ((poly_alchoiq_concepts.comp (poly_ctxT.comp hc)).prod hcon)
    have hic := ComputableInPolyTime.optionGetDWithInput hidx
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hget := poly_satGetCon (poly_ctxU.comp hc) (poly_ctxSt.comp hc) hic hu
    exact (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hidx) hget
      (ComputableInPolyTime.const true)).of_enc_eq fun r => by
      congr 1
      rcases r with ⟨⟨ctx, u⟩, c⟩
      simp only [Function.comp_apply]
      cases ctx.1.1.1.concepts.idxOf? c <;> rfl
  exact ComputableInPolyTime.allWith hElem (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _)

theorem poly_satStepBot :
    ComputableInPolyTime (fun c : SatCtx => satStepBot c.1.1.1 c.1.2.1 c.1.2.2 c.2.2.2)
      encSatCtx encBool := by
  have huBody : ComputableInPolyTime
      (fun q : (SatCtx × List ℕ) × ℕ =>
        let U := satU q.1.1.1.2.1.length q.1.1.1.1.1.concepts.length q.1.1.1.2.2
        satGetAct q.1.1.2.2.2 q.2 &&
        q.1.2.all fun c => match q.1.1.1.1.1.concepts.idxOf? c with
          | some ic => satGetCon U q.1.1.2.2.2 ic q.2
          | none => true)
      (encPair (encPair encSatCtx (encList encNat)) encUnary) encBool := by
    let eQ := encPair (encPair encSatCtx (encList encNat)) encUnary
    have hc : ComputableInPolyTime (fun q : (SatCtx × List ℕ) × ℕ => q.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hlhs : ComputableInPolyTime (fun q : (SatCtx × List ℕ) × ℕ => q.1.2) eQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hu : ComputableInPolyTime (fun q : (SatCtx × List ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (poly_satGetAct (poly_ctxSt.comp hc) hu)
      (poly_lhsAllCon.comp ((hc.prod hu).prod hlhs))
  have haxBody : ComputableInPolyTime
      (fun q : SatCtx × HornALCHOIQAxiom =>
        let U := satU q.1.1.2.1.length q.1.1.1.1.concepts.length q.1.1.2.2
        match q.2 with
        | .conj lhs none =>
          (List.range U).any fun u =>
            satGetAct q.1.2.2.2 u &&
            lhs.all fun c => match q.1.1.1.1.concepts.idxOf? c with
              | some ic => satGetCon U q.1.2.2.2 ic u
              | none => true
        | _ => false)
      (encPair encSatCtx encHornALCHOIQAxiom) encBool := by
    let eQ := encPair encSatCtx encHornALCHOIQAxiom
    have hc := ComputableInPolyTime.fst encSatCtx encHornALCHOIQAxiom
    have hax := ComputableInPolyTime.snd encSatCtx encHornALCHOIQAxiom
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const (encOut :=
        encUnary) 0))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.optionIsSome (poly_axConjRhs.comp hax)))
    have hany := ComputableInPolyTime.anyWith huBody (hc.prod (poly_axConjLhs.comp hax))
      (ComputableInPolyTime.range.comp (poly_ctxU.comp hc))
    exact (ComputableInPolyTime.bool_and' hcond hany).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨ctx, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | conj lhs rhs => cases rhs <;> rfl
      | _ => rfl
  exact ComputableInPolyTime.anyWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp poly_ctxT)

theorem poly_satStepAct :
    ComputableInPolyTime
      (fun p : SatCtx × ℕ => satStepAct p.1.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.2.2 p.2)
      (encPair encSatCtx encUnary) encBool := by
  let eIn := encPair encSatCtx encUnary
  have hc := ComputableInPolyTime.fst encSatCtx encUnary
  have hu := ComputableInPolyTime.snd encSatCtx encUnary
  have h1 := poly_unary_lt' hu (poly_ctxKO.comp hc)
  have hvBody : ComputableInPolyTime
      (fun q : ((SatCtx × ℕ) × ℕ) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        satGetRls U m n c.2.2.2 q.1.2 q.2 q.1.1.2)
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hcq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × ℕ) × ℕ => q.1.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × ℕ) × ℕ => q.1.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hRq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hvq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
      (poly_ctxSt.comp hcq) hRq hvq huq
  have hRBody : ComputableInPolyTime
      (fun q : (SatCtx × ℕ) × ℕ =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        (List.range U).any fun v => satGetRls U m n c.2.2.2 q.2 v q.1.2)
      (encPair eIn encUnary) encBool :=
    ComputableInPolyTime.anyWith hvBody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (poly_ctxU.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have h2 := ComputableInPolyTime.anyWith hRBody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hc))
  exact ComputableInPolyTime.bool_or' h1 h2

theorem poly_satStepNam :
    ComputableInPolyTime
      (fun p : SatCtx × ℕ => satStepNam p.1.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.2.2 p.2)
      (encPair encSatCtx encUnary) encBool := by
  let eIn := encPair encSatCtx encUnary
  have hc := ComputableInPolyTime.fst encSatCtx encUnary
  have hu := ComputableInPolyTime.snd encSatCtx encUnary
  have h1 := poly_unary_lt' hu (poly_ctxKO.comp hc)
  have hvBody : ComputableInPolyTime
      (fun q : (SatCtx × ℕ) × ℕ =>
        let U := satU q.1.1.1.2.1.length q.1.1.1.1.1.concepts.length q.1.1.1.2.2
        satGetNam U q.1.1.2.2.2 q.2 && satGetEq U q.1.1.2.2.2 q.2 q.1.2)
      (encPair eIn encUnary) encBool := by
    let eQ := encPair eIn encUnary
    have hcq : ComputableInPolyTime (fun q : (SatCtx × ℕ) × ℕ => q.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have huq : ComputableInPolyTime (fun q : (SatCtx × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hvq : ComputableInPolyTime (fun q : (SatCtx × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (poly_satGetNam (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hvq)
      (poly_satGetEq (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hvq huq)
  have h2 := ComputableInPolyTime.anyWith hvBody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxU.comp hc))
  have hxBody : ComputableInPolyTime
      (fun q : ((SatCtx × ℕ) × (ℕ × ℕ)) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let U := satU c.1.2.1.length m c.1.2.2
        satGetRol U m c.2.2.2 (c.2.1.1.getD q.1.2.2 0) q.1.1.2 q.2 &&
        satGetCon U c.2.2.2 q.1.2.1 q.2 && satGetNam U c.2.2.2 q.2)
      (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encBool := by
    let eQ := encPair (encPair eIn (encPair encUnary encUnary)) encUnary
    have hcq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1)
        eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hic : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hjr : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hxq : ComputableInPolyTime (fun q : ((SatCtx × ℕ) × (ℕ × ℕ)) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_ctxInv.comp hcq) hjr
      0
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq)
          (poly_ctxSt.comp hcq) hinvJr huq hxq)
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hxq))
      (poly_satGetNam (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hxq)
  have haxBody : ComputableInPolyTime
      (fun q : (SatCtx × ℕ) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let U := satU c.1.2.1.length m c.1.2.2
        match q.2 with
        | .func cf r d =>
          match c.1.1.1.concepts.idxOf? cf, c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            satGetCon U c.2.2.2 id q.1.2 &&
            (List.range U).any fun x =>
              satGetRol U m c.2.2.2 (c.2.1.1.getD jr 0) q.1.2 x &&
              satGetCon U c.2.2.2 ic x && satGetNam U c.2.2.2 x
          | _, _, _ => false
        | _ => false)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq : ComputableInPolyTime (fun q : (SatCtx × ℕ) × HornALCHOIQAxiom => q.1.1)
        eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp hcu
    have huq : ComputableInPolyTime (fun q : (SatCtx × ℕ) × HornALCHOIQAxiom => q.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp hcu
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have hcon := poly_alchoiq_concepts.comp (poly_ctxT.comp hcq)
    have hrol := poly_alchoiq_roles.comp (poly_ctxT.comp hcq)
    have ho1 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg1.comp hax))
    have ho2 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg2.comp hax))
    have ho3 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg3.comp hax))
    have hic := ComputableInPolyTime.optionGetDWithInput ho1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjr := ComputableInPolyTime.optionGetDWithInput ho2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hid := ComputableInPolyTime.optionGetDWithInput ho3
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const (encOut :=
        encUnary) 3))
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho1)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho2)
          (ComputableInPolyTime.optionIsSome ho3)))
    have hval := ComputableInPolyTime.bool_and'
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid huq)
      (ComputableInPolyTime.anyWith hxBody (hcu.prod (hic.prod hjr))
        (ComputableInPolyTime.range.comp (poly_ctxU.comp hcq)))
    exact (ComputableInPolyTime.bool_and' hcond hval).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨ctx, u⟩, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | func cf r d =>
        simp only [axTag_eq4, axArg1_eq4, axArg2_eq4, axArg3_eq3, beq_self_eq_true, Bool.true_and]
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | _ => rfl
  have h3 := ComputableInPolyTime.anyWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_ctxT.comp hc))
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3

theorem poly_satStepEq :
    ComputableInPolyTime
      (fun p : SatCtx × (ℕ × ℕ) =>
        satStepEq p.1.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair encSatCtx (encPair encUnary encUnary)) encBool := by
  let eIn := encPair encSatCtx (encPair encUnary encUnary)
  have hc := ComputableInPolyTime.fst encSatCtx (encPair encUnary encUnary)
  have hu : ComputableInPolyTime (fun p : SatCtx × (ℕ × ℕ) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hv : ComputableInPolyTime (fun p : SatCtx × (ℕ × ℕ) => p.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have h1 := poly_satGetEq (poly_ctxU.comp hc) (poly_ctxSt.comp hc) hv hu
  have hwBody : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × ℕ)) × ℕ =>
        let U := satU q.1.1.1.2.1.length q.1.1.1.1.1.concepts.length q.1.1.1.2.2
        satGetEq U q.1.1.2.2.2 q.1.2.1 q.2 && satGetEq U q.1.1.2.2.2 q.2 q.1.2.2)
      (encPair eIn encUnary) encBool := by
    let eQ := encPair eIn encUnary
    have hcq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have huq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hvq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.1.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hwq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (poly_satGetEq (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) huq hwq)
      (poly_satGetEq (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hwq hvq)
  have h2 := ComputableInPolyTime.anyWith hwBody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxU.comp hc))
  have hRBody : ComputableInPolyTime
      (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ =>
        let c := q.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        maskBit q.2 (c.2.1.1.getD q.1.1.2.2 0) &&
        satGetRls U m n c.2.2.2 q.2 q.1.1.1.2.1 q.1.2)
      (encPair (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encUnary) encBool := by
    let eQ := encPair (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encUnary
    have hcq : ComputableInPolyTime (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.1)
        eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have huq : ComputableInPolyTime (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ =>
        q.1.1.1.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hjr : ComputableInPolyTime (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hxq : ComputableInPolyTime (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hRq : ComputableInPolyTime (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => q.2)
        eQ encUnary := ComputableInPolyTime.snd _ _
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_ctxInv.comp hcq) hjr
      0
    exact ComputableInPolyTime.bool_and' (poly_maskBit.comp (hRq.prod hinvJr))
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq huq hxq)
  have hxBody : ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoN := satTwoN n c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        let invJr := c.2.1.1.getD q.1.2.2 0
        satGetCon U c.2.2.2 q.1.2.1 q.2 && satGetRol U m c.2.2.2 q.1.2.2 q.2 q.1.1.2.2 &&
        (satGetRol U m c.2.2.2 invJr q.1.1.2.1 q.2 ||
         (List.range twoN).any fun R => maskBit R invJr && satGetRls U m n c.2.2.2 R q.1.1.2.1 q.2))
      (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encBool := by
    let eQ := encPair (encPair eIn (encPair encUnary encUnary)) encUnary
    have hcq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.1)
        eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hvq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hic : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hjr : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hxq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.2)
        eQ encUnary := ComputableInPolyTime.snd _ _
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_ctxInv.comp hcq) hjr
      0
    have hR := ComputableInPolyTime.anyWith hRBody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hxq)
        (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq)
          (poly_ctxSt.comp hcq) hjr hxq hvq))
      (ComputableInPolyTime.bool_or'
        (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxSt.comp hcq)
          hinvJr huq hxq) hR)
  have haxBody : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoN := satTwoN n c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        match q.2 with
        | .func cf r d =>
          match c.1.1.1.concepts.idxOf? cf, c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            let invJr := c.2.1.1.getD jr 0
            satGetCon U c.2.2.2 id q.1.2.1 && satGetCon U c.2.2.2 id q.1.2.2 &&
            satGetNam U c.2.2.2 q.1.2.2 &&
            (List.range U).any fun x =>
              satGetCon U c.2.2.2 ic x && satGetRol U m c.2.2.2 jr x q.1.2.2 &&
              (satGetRol U m c.2.2.2 invJr q.1.2.1 x ||
               (List.range twoN).any fun R =>
                 maskBit R invJr && satGetRls U m n c.2.2.2 R q.1.2.1 x)
          | _, _, _ => false
        | .nomR cf a =>
          match c.1.1.1.concepts.idxOf? cf, c.1.2.1.idxOf? a with
          | some ic, some ia => (q.1.2.1 == ia) && satGetCon U c.2.2.2 ic q.1.2.2
          | _, _ => false
        | _ => false)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom => q.1.1)
        eQ encSatCtx := (ComputableInPolyTime.fst _ _).comp hcu
    have huq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom => q.1.2.1)
        eQ encUnary := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have hvq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom => q.1.2.2)
        eQ encUnary := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have hcon := poly_alchoiq_concepts.comp (poly_ctxT.comp hcq)
    have hrol := poly_alchoiq_roles.comp (poly_ctxT.comp hcq)
    have ho1 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg1.comp hax))
    have ho2r := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg2.comp hax))
    have ho3 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg3.comp hax))
    have ho2a := (poly_list_idxOf? encNat).comp ((poly_ctxO.comp hcq).prod (poly_axArg2.comp hax))
    have hic := ComputableInPolyTime.optionGetDWithInput ho1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjr := ComputableInPolyTime.optionGetDWithInput ho2r
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hid := ComputableInPolyTime.optionGetDWithInput ho3
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hia := ComputableInPolyTime.optionGetDWithInput ho2a
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hfuncB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const (encOut :=
          encUnary) 3))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho1)
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho2r)
            (ComputableInPolyTime.optionIsSome ho3))))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid huq)
            (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hvq))
          (poly_satGetNam (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hvq))
        (ComputableInPolyTime.anyWith hxBody (hcu.prod (hic.prod hjr))
          (ComputableInPolyTime.range.comp (poly_ctxU.comp hcq))))
    have hnomB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq (poly_axTag.comp hax) (ComputableInPolyTime.const (encOut :=
          encUnary) 4))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho1)
          (ComputableInPolyTime.optionIsSome ho2a)))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq huq hia)
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hvq))
    exact (ComputableInPolyTime.bool_or' hfuncB hnomB).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨ctx, u, v⟩, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | func cf r d =>
        simp only [axTag_eq4, axArg1_eq4, axArg2_eq4, axArg3_eq3, beq_self_eq_true, Bool.true_and,
          show (3 == 4) = false from rfl, Bool.false_and, Bool.or_false]
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | nomR cf a =>
        simp only [axTag_eq5, axArg1_eq5, axArg2_eq5, beq_self_eq_true, Bool.true_and,
          show (4 == 3) = false from rfl, Bool.false_and, Bool.false_or]
        cases ctx.1.1.1.concepts.idxOf? cf <;> cases ctx.1.2.1.idxOf? a <;> rfl
      | _ => rfl
  have h3 := ComputableInPolyTime.anyWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_ctxT.comp hc))
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3

/-- Helper for `conceptPred` and `rolePred` in `encPredSym`. -/
theorem poly_conceptPred :
    ComputableInPolyTime conceptPred encNat encPredSym := by
  rw [show conceptPred = fun c => ⟨c, 1⟩ from funext conceptPred_def]
  exact poly_predSym_mk.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encNat) 1))

theorem poly_rolePred :
    ComputableInPolyTime rolePred encNat encPredSym := by
  rw [show rolePred = fun r => ⟨r, 2⟩ from funext rolePred_def]
  exact poly_predSym_mk.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encNat) 2))

/-- Helper for `satStepCon` inner `∃ S, maskBit S jr ∧ ∃ Z, ...`. -/
private theorem poly_satStepCon_SZ :
    ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        (List.range twoN).any fun S => maskBit S q.1.2.1 &&
          (List.range twoM).any fun Z =>
            maskBit Z q.1.1.2.1 && satGetRls U m n c.2.2.2 S q.2 (c.1.2.1.length + Z) &&
            satGetCon U c.2.2.2 q.1.2.2 (c.1.2.1.length + Z))
      (encPair (encPair (encPair encSatCtx (encPair encUnary encUnary))
        (encPair encUnary encUnary)) encUnary) encBool := by
  let eIn := encPair (encPair (encPair encSatCtx (encPair encUnary encUnary))
    (encPair encUnary encUnary)) encUnary
  have hZ : ComputableInPolyTime
      (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
        let c := r.1.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 r.1.1.1.1.2.1 && satGetRls U m n c.2.2.2 r.1.2 r.1.1.2 (c.1.2.1.length + r.2) &&
        satGetCon U c.2.2.2 r.1.1.1.2.2 (c.1.2.1.length + r.2))
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eR := encPair (encPair eIn encUnary) encUnary
    have hcq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.1.1) eR encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hiq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.1) eR encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
    have hid : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.2) eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hxq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.2) eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hSq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.2) eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hZq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.2) eR encUnary :=
      ComputableInPolyTime.snd _ _
    have hOZ := ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq) hZq
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_maskBit.comp (hZq.prod hiq))
        (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
          (poly_ctxSt.comp hcq) hSq hxq hOZ))
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hOZ)
  have hS : ComputableInPolyTime
      (fun r : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ =>
        let c := r.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 r.1.1.2.1 &&
        (List.range twoM).any fun Z =>
          maskBit Z r.1.1.1.2.1 && satGetRls U m n c.2.2.2 r.2 r.1.2 (c.1.2.1.length + Z) &&
          satGetCon U c.2.2.2 r.1.1.2.2 (c.1.2.1.length + Z))
      (encPair eIn encUnary) encBool := by
    let eR := encPair eIn encUnary
    have hcq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.1) eR encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hjr : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.2.1) eR encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hSq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ => r.2) eR encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and' (poly_maskBit.comp (hSq.prod hjr))
      (ComputableInPolyTime.anyWith hZ ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_ctxTwoM.comp hcq)))
  exact ComputableInPolyTime.anyWith hS ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp
      (poly_ctxTwoN.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))

theorem poly_satStepCon :
    ComputableInPolyTime
      (fun p : SatCtx × (ℕ × ℕ) =>
        satStepCon p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair encSatCtx (encPair encUnary encUnary)) encBool := by
  let eIn := encPair encSatCtx (encPair encUnary encUnary)
  have hc := ComputableInPolyTime.fst encSatCtx (encPair encUnary encUnary)
  have hi : ComputableInPolyTime (fun p : SatCtx × (ℕ × ℕ) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hu : ComputableInPolyTime (fun p : SatCtx × (ℕ × ℕ) => p.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  -- Clause 1: abox_concept
  have h1 : ComputableInPolyTime
      (fun p : SatCtx × (ℕ × ℕ) =>
        decide (p.2.2 < p.1.1.2.1.length) &&
        p.1.1.1.2.contains
          ⟨conceptPred (p.1.1.1.1.concepts.getD p.2.1 0), [p.1.1.2.1.getD p.2.2 0]⟩)
      eIn encBool := by
    have hpred := poly_conceptPred.comp (ComputableInPolyTime.listGetDWithInput
      (poly_alchoiq_concepts.comp (poly_ctxT.comp hc)) hi
      0)
    have harg := (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.listGetDWithInput (poly_ctxO.comp hc) hu 0).prod
        (ComputableInPolyTime.const (encOut := encList encNat) []))
    have hga := poly_groundAtom_mk.comp (hpred.prod harg)
    exact ComputableInPolyTime.bool_and' (poly_unary_lt' hu (poly_ctxKO.comp hc))
      (poly_list_contains (poly_ctxS.comp hc) hga)
  -- Clause 2: anon_mem_concept
  have h2v : ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × ℕ)) × ℕ) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let U := satU c.1.2.1.length m c.1.2.2
        satGetRol U m c.2.2.2 q.1.2 q.2 q.1.1.2.2)
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hcq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1)
        eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hjq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hvq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxSt.comp hcq) hjq hvq huq
  have h2j := ComputableInPolyTime.anyWith h2v ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp
      (poly_ctxU.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have h2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (poly_unary_le' (poly_ctxKO.comp hc) hu)
      (poly_maskBit.comp ((ComputableInPolyTime.unary_sub' hu (poly_ctxKO.comp hc)).prod hi)))
    (ComputableInPolyTime.anyWith h2j ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_ctxN.comp hc)))
  -- Clause 3: concept_eq
  have h3v : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × ℕ)) × ℕ =>
        let U := satU q.1.1.1.2.1.length q.1.1.1.1.1.concepts.length q.1.1.1.2.2
        satGetCon U q.1.1.2.2.2 q.1.2.1 q.2 && satGetEq U q.1.1.2.2.2 q.2 q.1.2.2)
      (encPair eIn encUnary) encBool := by
    let eQ := encPair eIn encUnary
    have hcq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hiq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.1.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hvq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hiq hvq)
      (poly_satGetEq (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hvq huq)
  have h3 := ComputableInPolyTime.anyWith h3v ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxU.comp hc))
  -- Clause 4: axioms
  have hexLv : ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let U := satU c.1.2.1.length m c.1.2.2
        satGetRol U m c.2.2.2 q.1.2.1 q.1.1.2.2 q.2 && satGetCon U c.2.2.2 q.1.2.2 q.2)
      (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encBool := by
    let eQ := encPair (encPair eIn (encPair encUnary encUnary)) encUnary
    have hcq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.1)
        eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hjr : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hic : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hvq : ComputableInPolyTime (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.2)
        eQ encUnary := ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxSt.comp hcq) hjr huq hvq)
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hvq)
  have hFuncPullR : ComputableInPolyTime
      (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
        let c := q.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        maskBit q.2 (c.2.1.1.getD q.1.1.2.2.1 0) &&
        satGetRls U m n c.2.2.2 q.2 q.1.1.1.2.2 q.1.2)
      (encPair (encPair (encPair eIn (encPair encUnary (encPair encUnary encUnary))) encUnary)
        encUnary) encBool := by
    let eQ := encPair (encPair (encPair
        eIn (encPair encUnary (encPair encUnary encUnary))) encUnary)
      encUnary
    have hcq : ComputableInPolyTime
        (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have huq : ComputableInPolyTime
        (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.1.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hjr : ComputableInPolyTime
        (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.2.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hxq : ComputableInPolyTime
        (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hRq : ComputableInPolyTime
        (fun q : (((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_ctxInv.comp hcq) hjr
      0
    exact ComputableInPolyTime.bool_and' (poly_maskBit.comp (hRq.prod hinvJr))
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq huq hxq)
  have hFuncPullX : ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        let invJr := c.2.1.1.getD q.1.2.2.1 0
        satGetCon U c.2.2.2 q.1.2.1 q.2 &&
        ((List.range twoN).any fun R =>
            maskBit R invJr && satGetRls U m n c.2.2.2 R q.1.1.2.2 q.2) &&
        ((List.range twoN).any fun S => maskBit S q.1.2.2.1 &&
          (List.range twoM).any fun Z =>
            maskBit Z q.1.1.2.1 && satGetRls U m n c.2.2.2 S q.2 (c.1.2.1.length + Z) &&
            satGetCon U c.2.2.2 q.1.2.2.2 (c.1.2.1.length + Z)))
      (encPair (encPair eIn (encPair encUnary (encPair encUnary encUnary))) encUnary) encBool := by
    let eQ := encPair (encPair eIn (encPair encUnary (encPair encUnary encUnary))) encUnary
    have hcu : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.1.1) eQ eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcq := (ComputableInPolyTime.fst _ _).comp hcu
    have hic : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hjd : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.2) eQ (encPair encUnary encUnary)
          :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hxq : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hxq)
        (ComputableInPolyTime.anyWith hFuncPullR ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq))))
      (poly_satStepCon_SZ.comp ((hcu.prod hjd).prod hxq))
  have hFuncNamX : ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        satGetCon U c.2.2.2 q.1.2.1 q.2 && satGetRol U m c.2.2.2 q.1.2.2.1 q.2 q.1.1.2.2 &&
        (List.range twoN).any fun R => maskBit R q.1.2.2.1 &&
          (List.range twoM).any fun Z =>
            maskBit Z q.1.1.2.1 && satGetRls U m n c.2.2.2 R q.2 (c.1.2.1.length + Z) &&
            satGetCon U c.2.2.2 q.1.2.2.2 (c.1.2.1.length + Z))
      (encPair (encPair eIn (encPair encUnary (encPair encUnary encUnary))) encUnary) encBool := by
    let eQ := encPair (encPair eIn (encPair encUnary (encPair encUnary encUnary))) encUnary
    have hcu : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.1.1) eQ eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcq := (ComputableInPolyTime.fst _ _).comp hcu
    have huq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have hic : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hjd : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.2) eQ (encPair encUnary encUnary)
          :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hjr := (ComputableInPolyTime.fst _ _).comp hjd
    have hxq : ComputableInPolyTime
        (fun q : ((SatCtx × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hxq)
        (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq)
          (poly_ctxSt.comp hcq) hjr hxq huq))
      (poly_satStepCon_SZ.comp ((hcu.prod hjd).prod hxq))
  have haxBody : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        match q.2 with
        | .conj lhs (some d) =>
          match c.1.1.1.concepts.idxOf? d with
          | some id =>
            (q.1.2.1 == id) && satGetAct c.2.2.2 q.1.2.2 &&
            lhs.all fun cf => match c.1.1.1.concepts.idxOf? cf with
              | some ic => satGetCon U c.2.2.2 ic q.1.2.2
              | none => true
          | none => false
        | .exL r cf d =>
          match c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? cf, c.1.1.1.concepts.idxOf? d with
          | some jr, some ic, some id =>
            (q.1.2.1 == id) &&
            (List.range U).any fun v =>
                satGetRol U m c.2.2.2 jr q.1.2.2 v && satGetCon U c.2.2.2 ic v
          | _, _, _ => false
        | .func cf r d =>
          match c.1.1.1.concepts.idxOf? cf, c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            let invJr := c.2.1.1.getD jr 0
            (satGetCon U c.2.2.2 id q.1.2.2 &&
              (List.range U).any fun x =>
                satGetCon U c.2.2.2 ic x &&
                ((List.range twoN).any fun R =>
                  maskBit R invJr && satGetRls U m n c.2.2.2 R q.1.2.2 x) &&
                ((List.range twoN).any fun S => maskBit S jr &&
                  (List.range twoM).any fun Z =>
                    maskBit Z q.1.2.1 && satGetRls U m n c.2.2.2 S x (c.1.2.1.length + Z) &&
                    satGetCon U c.2.2.2 id (c.1.2.1.length + Z))) ||
            (satGetCon U c.2.2.2 id q.1.2.2 && satGetNam U c.2.2.2 q.1.2.2 &&
              (List.range U).any fun x =>
                satGetCon U c.2.2.2 ic x && satGetRol U m c.2.2.2 jr x q.1.2.2 &&
                (List.range twoN).any fun R => maskBit R jr &&
                  (List.range twoM).any fun Z =>
                    maskBit Z q.1.2.1 && satGetRls U m n c.2.2.2 R x (c.1.2.1.length + Z) &&
                    satGetCon U c.2.2.2 id (c.1.2.1.length + Z))
          | _, _, _ => false
        | .nomL a cf =>
          match c.1.2.1.idxOf? a, c.1.1.1.concepts.idxOf? cf with
          | some ia, some ic => (q.1.2.1 == ic) && (q.1.2.2 == ia)
          | _, _ => false
        | _ => false)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom => q.1.1)
        eQ encSatCtx := (ComputableInPolyTime.fst _ _).comp hcu
    have hiq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom => q.1.2.1)
        eQ encUnary := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have huq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × ℕ)) × HornALCHOIQAxiom => q.1.2.2)
        eQ encUnary := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have htag := poly_axTag.comp hax
    have hcon := poly_alchoiq_concepts.comp (poly_ctxT.comp hcq)
    have hrol := poly_alchoiq_roles.comp (poly_ctxT.comp hcq)
    -- conj
    have hrhs := poly_axConjRhs.comp hax
    have hd_conj := ComputableInPolyTime.optionGetDWithInput hrhs
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hoid_conj := (poly_list_idxOf? encNat).comp (hcon.prod hd_conj)
    have hid_conj := ComputableInPolyTime.optionGetDWithInput hoid_conj
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hConjB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut := encUnary) 0))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hrhs)
          (ComputableInPolyTime.optionIsSome hoid_conj)))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq hiq hid_conj)
          (poly_satGetAct (poly_ctxSt.comp hcq) huq))
        (poly_lhsAllCon.comp ((hcq.prod huq).prod (poly_axConjLhs.comp hax))))
    -- exL
    have hor1 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg1.comp hax))
    have hoc2 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg2.comp hax))
    have hoc3 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg3.comp hax))
    have hjr1 := ComputableInPolyTime.optionGetDWithInput hor1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hic2 := ComputableInPolyTime.optionGetDWithInput hoc2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hid3 := ComputableInPolyTime.optionGetDWithInput hoc3
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hExLB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut := encUnary) 2))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hor1)
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hoc2)
            (ComputableInPolyTime.optionIsSome hoc3))))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hiq hid3)
        (ComputableInPolyTime.anyWith hexLv (hcu.prod (hjr1.prod hic2))
          (ComputableInPolyTime.range.comp (poly_ctxU.comp hcq))))
    -- func
    have hoc1 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg1.comp hax))
    have hor2 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg2.comp hax))
    have hic1 := ComputableInPolyTime.optionGetDWithInput hoc1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjr2 := ComputableInPolyTime.optionGetDWithInput hor2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hFuncB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut := encUnary) 3))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hoc1)
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hor2)
            (ComputableInPolyTime.optionIsSome hoc3))))
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and'
          (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid3 huq)
          (ComputableInPolyTime.anyWith hFuncPullX (hcu.prod (hic1.prod (hjr2.prod hid3)))
            (ComputableInPolyTime.range.comp (poly_ctxU.comp hcq))))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid3 huq)
            (poly_satGetNam (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) huq))
          (ComputableInPolyTime.anyWith hFuncNamX (hcu.prod (hic1.prod (hjr2.prod hid3)))
            (ComputableInPolyTime.range.comp (poly_ctxU.comp hcq)))))
    -- nomL
    have hoa1 := (poly_list_idxOf? encNat).comp ((poly_ctxO.comp hcq).prod (poly_axArg1.comp hax))
    have hia1 := ComputableInPolyTime.optionGetDWithInput hoa1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hNomLB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut := encUnary) 6))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hoa1)
          (ComputableInPolyTime.optionIsSome hoc2)))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hiq hic2)
        (ComputableInPolyTime.unary_beq huq hia1))
    exact (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' hConjB hExLB)
      (ComputableInPolyTime.bool_or' hFuncB hNomLB)).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨ctx, i, u⟩, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | conj lhs rhs =>
        cases rhs with
        | none => rfl
        | some d =>
          simp only [axTag_eq1, axConjLhs_eq1, axConjRhs_eq1, Option.isSome_some, Option.getD_some,
            beq_self_eq_true, Bool.true_and, show (0 == 2) = false from rfl,
            show (0 == 3) = false from rfl, show (0 == 6) = false from rfl,
            Bool.false_and, Bool.or_false]
          cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | exL r cf d =>
        simp only [axTag_eq3, axArg1_eq3, axArg2_eq3, axArg3_eq2, beq_self_eq_true, Bool.true_and,
          show (2 == 0) = false from rfl, show (2 == 3) = false from rfl,
          show (2 == 6) = false from rfl, Bool.false_and, Bool.false_or, Bool.or_false]
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | func cf r d =>
        simp only [axTag_eq4, axArg1_eq4, axArg2_eq4, axArg3_eq3, beq_self_eq_true, Bool.true_and,
          show (3 == 0) = false from rfl, show (3 == 2) = false from rfl,
          show (3 == 6) = false from rfl, Bool.false_and, Bool.false_or, Bool.or_false]
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | nomL a cf =>
        simp only [axTag_eq7, axArg1_eq7, axArg2_eq7, beq_self_eq_true, Bool.true_and,
          show (6 == 0) = false from rfl, show (6 == 2) = false from rfl,
          show (6 == 3) = false from rfl, Bool.false_and, Bool.false_or]
        cases ctx.1.2.1.idxOf? a <;> cases ctx.1.1.1.concepts.idxOf? cf <;> rfl
      | _ => rfl
  have h4 := ComputableInPolyTime.anyWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_ctxT.comp hc))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3) h4


end Papers.arxiv_2203_09361
