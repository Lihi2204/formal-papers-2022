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


public import Papers.arxiv_2203_09361.HornSROIQUpperParseFormula
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith


/-!
# Poly-Time Horn-SROIQ TBox Parsing, Non-Simple Roles, and Regularity Search

Poly-time computability of `parseHornSROIQTBox`, `nonSimpleRolesB`, and `findRankDirP`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Poly-Time Proof for `parseSROIQFormulaB` -/

private theorem poly_parsed_ax :
    ComputableInPolyTime ParsedSROIQItem.ax encHornALCHOIQAxiom encParsedSROIQItem := by
  exact (ComputableInPolyTime.bitsAppend (encIn := encHornALCHOIQAxiom)
    (ComputableInPolyTime.const [false, false])
    (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl)).of_enc_eq
    fun _ => rfl

private theorem poly_parsed_inv :
    ComputableInPolyTime ParsedSROIQItem.inv encNat encParsedSROIQItem := by
  exact (ComputableInPolyTime.bitsAppend (encIn := encNat)
    (ComputableInPolyTime.const [false, true])
    (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl)).of_enc_eq
    fun _ => rfl

private theorem poly_parsed_chain :
    ComputableInPolyTime ParsedSROIQItem.chain
      (encPair encNat (encPair encNat encNat)) encParsedSROIQItem := by
  exact (ComputableInPolyTime.bitsAppend (encIn := encPair encNat (encPair encNat encNat))
    (ComputableInPolyTime.const [true, false])
    (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl)).of_enc_eq
    fun _ => rfl

private theorem poly_opt2 {γ α β δ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encD : δ ↪ List Bool}
    {f : γ → Option α} {g : γ → Option β} {k : α × β → Option δ}
    (da : α) (db : β)
    (hf : ComputableInPolyTime f encIn (encOption encA))
    (hg : ComputableInPolyTime g encIn (encOption encB))
    (hk : ComputableInPolyTime k (encPair encA encB) (encOption encD)) :
    ComputableInPolyTime
      (fun x => match f x, g x with | some a, some b => k (a, b) | _, _ => none)
      encIn (encOption encD) := by
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.optionIsSome hf) (ComputableInPolyTime.optionIsSome hg)
  have hva := ComputableInPolyTime.optionGetDWithInput hf
    (ComputableInPolyTime.const (encIn := encIn) da)
  have hvb := ComputableInPolyTime.optionGetDWithInput hg
    (ComputableInPolyTime.const (encIn := encIn) db)
  exact (ComputableInPolyTime.ite hcond (hk.comp (hva.prod hvb))
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encOption encD) none)).of_enc_eq
    fun x => by congr 1; cases hf' : f x <;> cases hg' : g x <;> simp [hf', hg']

private theorem poly_opt3 {γ α β δ ε : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encD : δ ↪ List Bool} {encE : ε ↪ List Bool}
    {f : γ → Option α} {g : γ → Option β} {h : γ → Option δ}
    {k : α × (β × δ) → Option ε} (da : α) (db : β) (dd : δ)
    (hf : ComputableInPolyTime f encIn (encOption encA))
    (hg : ComputableInPolyTime g encIn (encOption encB))
    (hh : ComputableInPolyTime h encIn (encOption encD))
    (hk : ComputableInPolyTime k (encPair encA (encPair encB encD)) (encOption encE)) :
    ComputableInPolyTime
      (fun x => match f x, g x, h x with
        | some a, some b, some d => k (a, (b, d)) | _, _, _ => none)
      encIn (encOption encE) := by
  have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hf)
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hg)
      (ComputableInPolyTime.optionIsSome hh))
  have hva := ComputableInPolyTime.optionGetDWithInput hf
    (ComputableInPolyTime.const (encIn := encIn) da)
  have hvb := ComputableInPolyTime.optionGetDWithInput hg
    (ComputableInPolyTime.const (encIn := encIn) db)
  have hvd := ComputableInPolyTime.optionGetDWithInput hh
    (ComputableInPolyTime.const (encIn := encIn) dd)
  exact (ComputableInPolyTime.ite hcond (hk.comp (hva.prod (hvb.prod hvd)))
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encOption encE) none)).of_enc_eq
    fun x => by
      congr 1; cases hf' : f x <;> cases hg' : g x <;> cases hh' : h x <;> simp [hf', hg', hh']

private theorem poly_parseSROIQBranch2aB :
    ComputableInPolyTime (fun p : List Bool × List Bool => parseSROIQBranch2aB p.1 p.2)
      (encPair encBits encBits) (encOption encParsedSROIQItem) := by
  let eIn := encPair encBits encBits
  let eOut := encOption encParsedSROIQItem
  have hnone := ComputableInPolyTime.const (encIn := eIn) (encOut := eOut) none
  have hlhs := ComputableInPolyTime.fst encBits encBits
  have hrhs := ComputableInPolyTime.snd encBits encBits
  have hlbody := ComputableInPolyTime.bitsDropWithInput hlhs (ComputableInPolyTime.const 4)
  have hrhdrop := ComputableInPolyTime.bitsDropWithInput hrhs (ComputableInPolyTime.const 4)
  have hexb := ComputableInPolyTime.dropFrame.comp hrhdrop
  have hexbd := ComputableInPolyTime.bitsDropWithInput hexb (ComputableInPolyTime.const 4)
  have hexR := poly_opt3 0 0 0 ((poly_matchConceptAtomB 0).comp hlbody)
    ((poly_matchRoleAtomB 0 1).comp (ComputableInPolyTime.unframe.comp hexbd))
    ((poly_matchConceptAtomB 1).comp (ComputableInPolyTime.dropFrame.comp hexbd))
    ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp (poly_parsed_ax.comp poly_ax_exR))
  have hnomR := poly_opt2 0 0 ((poly_matchConceptAtomB 0).comp hlbody) (poly_matchNomREqB.comp hrhs)
    ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp (poly_parsed_ax.comp poly_ax_nomR))
  have hconjBot := ComputableInPolyTime.optionMapWithInput
    (f := fun _ cs => ParsedSROIQItem.ax (.conj cs none))
    (poly_parseBigAndConceptsB.comp hlbody)
    ((poly_parsed_ax.comp poly_ax_conj).comp
      ((ComputableInPolyTime.snd eIn (encList encNat)).prod
        (ComputableInPolyTime.const (encOut := encOption encNat) none)))
  have hconjPos := poly_opt2 0 [] ((poly_matchConceptAtomB 0).comp hrhs)
    (poly_parseBigAndConceptsB.comp hlbody)
    ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp
      ((poly_parsed_ax.comp poly_ax_conj).comp
        ((ComputableInPolyTime.snd encNat (encList encNat)).prod
          ((ComputableInPolyTime.optionSome encNat).comp
            (ComputableInPolyTime.fst encNat (encList encNat))))))
  have hall := ComputableInPolyTime.ite
    (ComputableInPolyTime.beq
      (ComputableInPolyTime.bitsTakeWithInput hlhs (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const [false, true, false, false]))
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.bitsTakeWithInput hrhs (ComputableInPolyTime.const 4))
          (ComputableInPolyTime.const [false, true, true, true]))
        (ComputableInPolyTime.beq (ComputableInPolyTime.unframe.comp hrhdrop)
          (ComputableInPolyTime.const (encNat 1))))
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.bitsTakeWithInput hexb (ComputableInPolyTime.const 4))
          (ComputableInPolyTime.const [false, true, false, true]))
        hexR hnone)
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.bitsTakeWithInput hrhs (ComputableInPolyTime.const 4))
          (ComputableInPolyTime.const [false, false, true, true]))
        hnomR
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.beq hrhs
            (ComputableInPolyTime.const [false, false, false, true]))
          hconjBot hconjPos)))
    hnone
  exact hall.of_enc_eq fun p => by
    congr 1; dsimp only [parseSROIQBranch2aB_def]; dsimp only [Function.comp_apply]
    split_ifs <;> try rfl
    · cases matchConceptAtomB 0 (p.1.drop 4) <;>
      cases matchRoleAtomB 0 1 (unframe ((dropFrame (p.2.drop 4)).drop 4)) <;>
      cases matchConceptAtomB 1 (dropFrame ((dropFrame (p.2.drop 4)).drop 4)) <;> rfl
    · cases matchConceptAtomB 0 (p.1.drop 4) <;> cases matchNomREqB p.2 <;> rfl
    · cases matchConceptAtomB 0 p.2 <;> cases parseBigAndConceptsB (p.1.drop 4) <;> rfl

private theorem poly_parseSROIQBranch2b1B :
    ComputableInPolyTime (fun p : List Bool × List Bool => parseSROIQBranch2b1B p.1 p.2)
      (encPair encBits encBits) (encOption encParsedSROIQItem) := by
  let eIn := encPair encBits encBits
  let eOut := encOption encParsedSROIQItem
  have hnone := ComputableInPolyTime.const (encIn := eIn) (encOut := eOut) none
  have hlhs := ComputableInPolyTime.fst encBits encBits
  have hrhs := ComputableInPolyTime.snd encBits encBits
  have hlbody := ComputableInPolyTime.bitsDropWithInput hlhs (ComputableInPolyTime.const 4)
  have hlbd := ComputableInPolyTime.bitsDropWithInput hlbody (ComputableInPolyTime.const 4)
  have hexL := poly_opt3 0 0 0
    ((poly_matchRoleAtomB 0 1).comp (ComputableInPolyTime.unframe.comp hlbd))
    ((poly_matchConceptAtomB 1).comp (ComputableInPolyTime.dropFrame.comp hlbd))
    ((poly_matchConceptAtomB 0).comp hrhs)
    ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp (poly_parsed_ax.comp poly_ax_exL))
  have hinvB := poly_opt2 0 0 ((poly_matchRoleAtomB 0 1).comp hlbody)
    ((poly_matchRoleAtomB 1 0).comp hrhs)
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (ComputableInPolyTime.snd encNat encNat)
        (poly_invRole.comp (ComputableInPolyTime.fst encNat encNat)))
      ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp
        (poly_parsed_inv.comp (ComputableInPolyTime.fst encNat encNat)))
      (ComputableInPolyTime.const (encOut := eOut) none))
  have hrs := poly_opt2 0 0 ((poly_matchRoleAtomB 0 1).comp hlbody)
    ((poly_matchRoleAtomB 0 1).comp hrhs)
    ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp
      (poly_parsed_ax.comp poly_ax_roleSub))
  have hroleSub := ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrs) hrs hinvB
  have hall := ComputableInPolyTime.ite
    (ComputableInPolyTime.beq
      (ComputableInPolyTime.bitsTakeWithInput hlhs (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const [false, true, false, false]))
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.bitsTakeWithInput hlbody (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const [false, true, false, true]))
      hexL hroleSub)
    hnone
  exact hall.of_enc_eq fun p => by
    congr 1; dsimp only [parseSROIQBranch2b1B_def]; dsimp only [Function.comp_apply]
    cases h1 : (p.1.take 4 == [false, true, false, false])
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      cases h2 : ((p.1.drop 4).take 4 == [false, true, false, true])
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases Option.eq_none_or_eq_some (matchRoleAtomB 0 1 (p.1.drop 4)) with ha | ⟨a, ha⟩ <;>
        rcases Option.eq_none_or_eq_some (matchRoleAtomB 0 1 p.2) with hb | ⟨b, hb⟩ <;>
        rcases Option.eq_none_or_eq_some (matchRoleAtomB 1 0 p.2) with hc | ⟨c, hc⟩ <;>
        simp only [ha, hb, hc, Option.isSome_some, Option.isSome_none, ↓reduceIte,
          Bool.false_eq_true]
      · simp only [↓reduceIte]
        cases matchRoleAtomB 0 1 (unframe ((p.1.drop 4).drop 4)) <;>
        cases matchConceptAtomB 1 (dropFrame ((p.1.drop 4).drop 4)) <;>
        cases matchConceptAtomB 0 p.2 <;> rfl

private theorem ite_opt5_eq (o1 o2 o3 o4 o5 : Option ℕ) :
    (if (o1.isSome && (o2.isSome && (o3.isSome && (o4.isSome && o5.isSome)))) = true then
      if ((o4.getD 0 == o2.getD 0) && (o5.getD 0 == o3.getD 0)) = true then
        some (ParsedSROIQItem.ax (.func (o1.getD 0) (o2.getD 0) (o3.getD 0)))
      else none
    else none) =
    match o1, o2, o3, o4, o5 with
    | some c, some r, some d, some r', some d' =>
      if r' == r && d' == d then some (.ax (.func c r d)) else none
    | _, _, _, _, _ => none := by
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> rfl

private theorem poly_parseSROIQBranch2b2B :
    ComputableInPolyTime parseSROIQBranch2b2B encBits (encOption encParsedSROIQItem) := by
  let eOut := encOption encParsedSROIQItem
  have hnone := ComputableInPolyTime.const (encIn := encBits) (encOut := eOut) none
  have h4 := ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 4
  have hC := ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
    [false, true, false, true]
  have hs3d := ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' h4
  have hlhs3 := ComputableInPolyTime.unframe.comp hs3d
  have hrhs3 := ComputableInPolyTime.dropFrame.comp hs3d
  have hlbody3 := ComputableInPolyTime.bitsDropWithInput hlhs3 h4
  have hl3d := ComputableInPolyTime.bitsDropWithInput hlbody3 h4
  have ha1 := ComputableInPolyTime.unframe.comp hl3d
  have hr1 := ComputableInPolyTime.dropFrame.comp hl3d
  have hr1d := ComputableInPolyTime.bitsDropWithInput hr1 h4
  have ha2 := ComputableInPolyTime.unframe.comp hr1d
  have hr2 := ComputableInPolyTime.dropFrame.comp hr1d
  have hr2d := ComputableInPolyTime.bitsDropWithInput hr2 h4
  have ha3 := ComputableInPolyTime.unframe.comp hr2d
  have hr3 := ComputableInPolyTime.dropFrame.comp hr2d
  have hr3d := ComputableInPolyTime.bitsDropWithInput hr3 h4
  have ha4 := ComputableInPolyTime.unframe.comp hr3d
  have ha5 := ComputableInPolyTime.dropFrame.comp hr3d
  have hchain := poly_opt3 0 0 0 ((poly_matchRoleAtomB 0 1).comp ha1)
    ((poly_matchRoleAtomB 1 2).comp hr1) ((poly_matchRoleAtomB 0 2).comp hrhs3)
    ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp poly_parsed_chain)
  have m1 := (poly_matchConceptAtomB 0).comp ha1
  have m2 := (poly_matchRoleAtomB 0 1).comp ha2
  have m3 := (poly_matchConceptAtomB 1).comp ha3
  have m4 := (poly_matchRoleAtomB 0 2).comp ha4
  have m5 := (poly_matchConceptAtomB 2).comp ha5
  have hok := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome m1)
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome m2)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome m3)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome m4)
          (ComputableInPolyTime.optionIsSome m5))))
  have h0 := ComputableInPolyTime.const (encIn := encBits) (encOut := encNat) 0
  have v1 := ComputableInPolyTime.optionGetDWithInput m1 h0
  have v2 := ComputableInPolyTime.optionGetDWithInput m2 h0
  have v3 := ComputableInPolyTime.optionGetDWithInput m3 h0
  have v4 := ComputableInPolyTime.optionGetDWithInput m4 h0
  have v5 := ComputableInPolyTime.optionGetDWithInput m5 h0
  have hfunc0 := ComputableInPolyTime.ite hok
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq v4 v2)
        (ComputableInPolyTime.beq v5 v3))
      ((ComputableInPolyTime.optionSome encParsedSROIQItem).comp
        ((poly_parsed_ax.comp poly_ax_func).comp (v1.prod (v2.prod v3)))) hnone) hnone
  let fFunc : List Bool → Option ParsedSROIQItem := fun fb =>
    let l3d := ((unframe (fb.drop 4)).drop 4).drop 4
    let r1d := (dropFrame l3d).drop 4
    let r2d := (dropFrame r1d).drop 4
    let r3d := (dropFrame r2d).drop 4
    match matchConceptAtomB 0 (unframe l3d), matchRoleAtomB 0 1 (unframe r1d),
        matchConceptAtomB 1 (unframe r2d), matchRoleAtomB 0 2 (unframe r3d),
        matchConceptAtomB 2 (dropFrame r3d) with
    | some c, some r, some d, some r', some d' =>
      if r' == r && d' == d then some (.ax (.func c r d)) else none
    | _, _, _, _, _ => none
  have hfunc : ComputableInPolyTime fFunc encBits eOut :=
    hfunc0.of_enc_eq fun fb => congrArg eOut (ite_opt5_eq _ _ _ _ _).symm
  have hall := ComputableInPolyTime.ite
    (ComputableInPolyTime.beq (ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' h4)
      (ComputableInPolyTime.const [false, true, true, false]))
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (ComputableInPolyTime.bitsTakeWithInput hlhs3 h4)
        (ComputableInPolyTime.const [false, true, false, false]))
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.beq (ComputableInPolyTime.bitsTakeWithInput hlbody3 h4) hC)
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.beq hrhs3 (ComputableInPolyTime.const
            ([false, false, true, true] ++ encPair encTerm encTerm (.var 1, .var 2))))
          (ComputableInPolyTime.ite
            (ComputableInPolyTime.beq (ComputableInPolyTime.bitsTakeWithInput hr1 h4) hC)
            (ComputableInPolyTime.ite
              (ComputableInPolyTime.beq (ComputableInPolyTime.bitsTakeWithInput hr2 h4) hC)
              (ComputableInPolyTime.ite
                (ComputableInPolyTime.beq (ComputableInPolyTime.bitsTakeWithInput hr3 h4) hC)
                hfunc hnone) hnone) hnone)
          hchain) hnone) hnone) hnone
  exact hall.of_enc_eq fun fb => by
    congr 1; dsimp only [parseSROIQBranch2b2B_def]; dsimp only [fFunc, Function.comp_apply]
    split_ifs <;> try rfl
    cases matchRoleAtomB 0 1 (unframe (((unframe (fb.drop 4)).drop 4).drop 4)) <;>
    cases matchRoleAtomB 1 2 (dropFrame (((unframe (fb.drop 4)).drop 4).drop 4)) <;>
    cases matchRoleAtomB 0 2 (dropFrame (fb.drop 4)) <;> rfl

theorem poly_parseSROIQFormulaB :
    ComputableInPolyTime parseSROIQFormulaB encBits (encOption encParsedSROIQItem) := by
  let eOut := encOption encParsedSROIQItem
  have hnone := ComputableInPolyTime.const (encIn := encBits) (encOut := eOut) none
  have h4 := ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 4
  have hAll := ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
    [true, false, false, false]
  have hOr := ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
    [false, true, true, false]
  have hhd := ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' h4
  have hbody := ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' h4
  have hb1 := ComputableInPolyTime.optionMapWithInput
    (f := fun _ (p : ℕ × ℕ) => ParsedSROIQItem.ax (.nomL p.1 p.2)) poly_matchNomLAtomB
    ((poly_parsed_ax.comp poly_ax_nomL).comp
      (ComputableInPolyTime.snd encBits (encPair encNat encNat)))
  have hsub := ComputableInPolyTime.dropFrame.comp hbody
  have hshd := ComputableInPolyTime.bitsTakeWithInput hsub h4
  have hsbody := ComputableInPolyTime.bitsDropWithInput hsub h4
  have h2a := poly_parseSROIQBranch2aB.comp
    ((ComputableInPolyTime.unframe.comp hsbody).prod (ComputableInPolyTime.dropFrame.comp hsbody))
  have hsub2 := ComputableInPolyTime.dropFrame.comp hsbody
  have hs2hd := ComputableInPolyTime.bitsTakeWithInput hsub2 h4
  have hs2body := ComputableInPolyTime.bitsDropWithInput hsub2 h4
  have h2b1 := poly_parseSROIQBranch2b1B.comp
    ((ComputableInPolyTime.unframe.comp hs2body).prod (ComputableInPolyTime.dropFrame.comp hs2body))
  have h2b2 := poly_parseSROIQBranch2b2B.comp (ComputableInPolyTime.dropFrame.comp hs2body)
  have h2b := ComputableInPolyTime.ite (ComputableInPolyTime.beq hs2hd hOr) h2b1
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq hs2hd hAll)
        (ComputableInPolyTime.beq (ComputableInPolyTime.unframe.comp hs2body)
          (ComputableInPolyTime.const (encNat 2)))) h2b2 hnone)
  have hall := ComputableInPolyTime.ite
    (ComputableInPolyTime.beq hhd (ComputableInPolyTime.const [false, false, true, false])) hb1
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq hhd hAll)
        (ComputableInPolyTime.beq (ComputableInPolyTime.unframe.comp hbody)
          (ComputableInPolyTime.const (encNat 0))))
      (ComputableInPolyTime.ite (ComputableInPolyTime.beq hshd hOr) h2a
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.beq hshd hAll)
            (ComputableInPolyTime.beq (ComputableInPolyTime.unframe.comp hsbody)
              (ComputableInPolyTime.const (encNat 1)))) h2b hnone)) hnone)
  exact hall.of_enc_eq fun _ => rfl


theorem poly_dedupList_nat :
    ComputableInPolyTime (dedupList (α := ℕ)) (encList encNat) (encList encNat) := by
  have heq : ∀ l : List ℕ,
      dedupList l = l.reverse.foldl (fun acc x => if acc.contains x then acc else x :: acc) [] := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      simp only [dedupList_eq2, List.contains_iff_mem, mem_dedupList]
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ => if p.1.2.contains p.2 then p.1.2 else p.2 :: p.1.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) (encList encNat) := by
    let eQ := encPair (encPair (encList encNat) (encList encNat)) encNat
    have hacc : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2) eQ (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2) eQ encNat :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.ite (poly_list_contains hacc hx) hacc
      ((ComputableInPolyTime.cons encNat).comp (hx.prod hacc))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encList encNat) (encP := encList encNat) (encA := encNat) (encB := encList encNat)
    (par := fun l => l) (list := List.reverse) (init := fun _ => [])
    (step := fun _ acc x => if acc.contains x then acc else x :: acc)
    ComputableInPolyTime.id' (ComputableInPolyTime.listReverse encNat)
    (ComputableInPolyTime.const []) hstep
    (invariant := fun _ consumed acc =>
      (encList encNat acc).length ≤ (encList encNat consumed).length)
    (fun _ => le_rfl)
    (fun _ consumed acc x _ hinv => by
      have happ : ∀ l : List ℕ, (encList encNat (l ++ [x])).length =
          (encList encNat l).length + (frame (encNat x)).length := fun l => by
        induction l with
        | nil => simp [encList_nil, encList_cons]
        | cons y ys ih =>
          rw [List.cons_append, encList_cons, encList_cons, List.length_append,
            List.length_append, ih]; omega
      rw [happ]
      split_ifs
      · omega
      · simp only [encList_cons, List.length_append]; omega)
    (size := fun l => (encList encNat l.reverse).length)
    (ComputableInPolyTime.listReverse encNat).polyBounded_length
    (fun l consumed acc hpref hinv => by
      have hlen : (encList encNat consumed).length ≤ (encList encNat l.reverse).length := by
        obtain ⟨suf, hsuf⟩ := hpref
        rw [← hsuf]
        clear hsuf hinv
        induction consumed with
        | nil => simp [encList_nil]
        | cons y ys ih => simp only [List.cons_append, encList_cons, List.length_append]; omega
      omega)
  exact hfold.1.of_enc_eq fun l => congrArg (encList encNat) (heq l)

private theorem poly_splitSROIQItems :
    ComputableInPolyTime (splitSROIQItems 0) (encList encParsedSROIQItem)
      (encOption (encPair (encList encHornALCHOIQAxiom)
        (encPair (encList encNat) (encList (encPair encNat (encPair encNat encNat)))))) := by
  let eOut := encPair (encList encHornALCHOIQAxiom)
    (encPair (encList encNat) (encList (encPair encNat (encPair encNat encNat))))
  let eSt := encOption (encPair encUnary eOut)
  let stepF : Option (ℕ × (List HornALCHOIQAxiom × List ℕ × List (ℕ × ℕ × ℕ))) →
      ParsedSROIQItem →
      Option (ℕ × (List HornALCHOIQAxiom × List ℕ × List (ℕ × ℕ × ℕ))) := fun st it =>
    match st with
    | none => none
    | some (ph, axs, rs, cs) =>
      match it with
      | .ax a => if ph = 0 then some (0, a :: axs, rs, cs) else none
      | .inv r => if ph ≤ 1 then some (1, axs, r :: rs, cs) else none
      | .chain c => some (2, axs, rs, c :: cs)
  have heq_fold : ∀ (items : List ParsedSROIQItem) (ph : ℕ)
      (axs : List HornALCHOIQAxiom) (rs : List ℕ) (cs : List (ℕ × ℕ × ℕ)),
      (items.foldl stepF (some (ph, axs, rs, cs))).map
          (fun s => (s.2.1.reverse, s.2.2.1.reverse, s.2.2.2.reverse)) =
        (splitSROIQItems ph items).map
          (fun t => (axs.reverse ++ t.1, rs.reverse ++ t.2.1, cs.reverse ++ t.2.2)) := by
    intro items
    induction items with
    | nil => intro ph axs rs cs; simp [splitSROIQItems_eq1]
    | cons it rest ih =>
      intro ph axs rs cs
      cases it with
      | ax a =>
        simp only [List.foldl_cons, stepF, splitSROIQItems_eq2]
        split_ifs with hp
        · subst hp
          rw [ih 0 (a :: axs) rs cs]
          cases splitSROIQItems 0 rest with
          | none => rfl
          | some t => simp [List.reverse_cons, List.append_assoc]
        · have hnone : ∀ l : List ParsedSROIQItem, l.foldl stepF none = none := by
            intro l; induction l with | nil => rfl | cons _ _ ih' => exact ih'
          rw [hnone]; rfl
      | inv r =>
        simp only [List.foldl_cons, stepF, splitSROIQItems_eq3]
        split_ifs with hp
        · rw [ih 1 axs (r :: rs) cs]
          cases splitSROIQItems 1 rest with
          | none => rfl
          | some t => simp [List.reverse_cons, List.append_assoc]
        · have hnone : ∀ l : List ParsedSROIQItem, l.foldl stepF none = none := by
            intro l; induction l with | nil => rfl | cons _ _ ih' => exact ih'
          rw [hnone]; rfl
      | chain c =>
        simp only [List.foldl_cons, stepF, splitSROIQItems_eq4]
        rw [ih 2 axs rs (c :: cs)]
        cases splitSROIQItems 2 rest with
        | none => rfl
        | some t => simp [List.reverse_cons, List.append_assoc]
  have hstep : ComputableInPolyTime
      (fun q : (List ParsedSROIQItem × Option (ℕ × (List HornALCHOIQAxiom × List ℕ ×
          List (ℕ × ℕ × ℕ)))) × ParsedSROIQItem => stepF q.1.2 q.2)
      (encPair (encPair (encList encParsedSROIQItem) eSt) encParsedSROIQItem) eSt := by
    let eQ := encPair (encPair (encList encParsedSROIQItem) eSt) encParsedSROIQItem
    have hst := (ComputableInPolyTime.snd (encList encParsedSROIQItem) eSt).comp
      (ComputableInPolyTime.fst (encPair (encList encParsedSROIQItem) eSt) encParsedSROIQItem)
    have hit := ComputableInPolyTime.snd (encPair (encList encParsedSROIQItem) eSt)
      encParsedSROIQItem
    have hitB : ComputableInPolyTime (fun q => encParsedSROIQItem q.2) eQ encBits :=
      (ComputableInPolyTime.of_eq fun _ => rfl).comp hit
    have hb0 := ComputableInPolyTime.bitsGetDWithInput hitB (ComputableInPolyTime.const 0) false
    have hb1 := ComputableInPolyTime.bitsGetDWithInput hitB (ComputableInPolyTime.const 1) false
    have hdrop2 := ComputableInPolyTime.bitsDropWithInput hitB (ComputableInPolyTime.const 2)
    have hisSome := ComputableInPolyTime.optionIsSome hst
    have hval := ComputableInPolyTime.optionGetDWithInput hst
      (ComputableInPolyTime.const (0, ([], [], [])))
    have hph := (ComputableInPolyTime.fst encUnary eOut).comp hval
    have hout := (ComputableInPolyTime.snd encUnary eOut).comp hval
    have haxs := (ComputableInPolyTime.fst _ _).comp hout
    have hrs := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hout)
    have hcs := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hout)
    have hnone := ComputableInPolyTime.const (encIn := eQ) (encOut := eSt) none
    have haxCons : ComputableInPolyTime
        (fun q => if q.2 matches .ax _ then
            some (0, (match q.2 with | .ax a => a :: (q.1.2.getD (0, [], [], [])).2.1 | _ => []),
              (q.1.2.getD (0, [], [], [])).2.2.1, (q.1.2.getD (0, [], [], [])).2.2.2)
          else none) eQ eSt := by
      have hconsA : ComputableInPolyTime
          (fun q => frame (encParsedSROIQItem q.2 |>.drop 2) ++
            encList encHornALCHOIQAxiom (q.1.2.getD (0, [], [], [])).2.1) eQ encBits :=
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hdrop2)
          ((ComputableInPolyTime.of_eq fun _ => rfl).comp haxs)
      have hpair : ComputableInPolyTime
          (fun q => ([true] ++ frame (encUnary 0)) ++ (frame
            (frame ((encParsedSROIQItem q.2).drop 2) ++
              encList encHornALCHOIQAxiom (q.1.2.getD (0, [], [], [])).2.1) ++
            encPair (encList encNat) (encList (encPair encNat (encPair encNat encNat)))
              ((q.1.2.getD (0, [], [], [])).2.2.1, (q.1.2.getD (0, [], [], [])).2.2.2)))
          eQ encBits :=
        ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.const (encIn := eQ) (encOut := encBits)
            ([true] ++ frame (encUnary 0)))
          (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hconsA)
            ((ComputableInPolyTime.of_eq fun _ => rfl).comp (hrs.prod hcs)))
      exact (ComputableInPolyTime.ite
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.ite hb0 (ComputableInPolyTime.const false)
            (ComputableInPolyTime.const true))
          (ComputableInPolyTime.ite hb1 (ComputableInPolyTime.const false)
            (ComputableInPolyTime.const true)))
        hpair (ComputableInPolyTime.const (encOption (encPair encUnary eOut) none))).of_enc_eq
        fun q => by
          rcases q with ⟨⟨_, st⟩, it⟩
          cases it <;>
            simp [eSt, eOut, encParsedSROIQItem_def, mkEnc_def, encOption_some, encOption_none,
              encPair_apply, encList_cons]
    have hinvCons : ComputableInPolyTime
        (fun q => if q.2 matches .inv _ then
            some (1, (q.1.2.getD (0, [], [], [])).2.1,
              (match q.2 with | .inv r => r :: (q.1.2.getD (0, [], [], [])).2.2.1 | _ => []),
              (q.1.2.getD (0, [], [], [])).2.2.2)
          else none) eQ eSt := by
      have hr := poly_bitsToNat.comp hdrop2
      have hres := (ComputableInPolyTime.optionSome (encPair encUnary eOut)).comp
        ((ComputableInPolyTime.const 1).prod
          (haxs.prod (((ComputableInPolyTime.cons encNat).comp (hr.prod hrs)).prod hcs)))
      exact (ComputableInPolyTime.ite
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.ite hb0 (ComputableInPolyTime.const false)
            (ComputableInPolyTime.const true)) hb1)
        hres hnone).of_enc_eq fun q => by
          congr 1; rcases q with ⟨⟨_, st⟩, it⟩
          cases it <;> simp [encParsedSROIQItem_def, mkEnc_def, bitsToNat_bits]
    have hchCons : ComputableInPolyTime
        (fun q => if q.2 matches .chain _ then
            some (2, (q.1.2.getD (0, [], [], [])).2.1, (q.1.2.getD (0, [], [], [])).2.2.1,
              (match q.2 with | .chain c => c :: (q.1.2.getD (0, [], [], [])).2.2.2 | _ => []))
          else none) eQ eSt := by
      have hc1 := poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp hdrop2)
      have hc2 := poly_bitsToNat.comp
        (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hdrop2))
      have hc3 := poly_bitsToNat.comp
        (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp hdrop2))
      have hres := (ComputableInPolyTime.optionSome (encPair encUnary eOut)).comp
        ((ComputableInPolyTime.const 2).prod
          (haxs.prod (hrs.prod ((ComputableInPolyTime.cons _).comp
            ((hc1.prod (hc2.prod hc3)).prod hcs)))))
      exact (ComputableInPolyTime.ite hb0 hres hnone).of_enc_eq fun q => by
        congr 1; rcases q with ⟨⟨_, st⟩, it⟩
        cases it <;>
          simp [encParsedSROIQItem_def, mkEnc_def, encPair_apply, unframe_frame_append,
            dropFrame_frame_append, bitsToNat_bits]
    have hph0 := ComputableInPolyTime.unary_beq hph (ComputableInPolyTime.const 0)
    have hph1 := poly_unary_le' hph (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.ite hisSome
      (ComputableInPolyTime.ite hb0 hchCons
        (ComputableInPolyTime.ite hb1
          (ComputableInPolyTime.ite hph1 hinvCons hnone)
          (ComputableInPolyTime.ite hph0 haxCons hnone))) hnone).of_enc_eq fun q => by
      congr 1; rcases q with ⟨⟨_, st⟩, it⟩
      cases st with
      | none => simp [stepF]
      | some s =>
        rcases s with ⟨ph, axs, rs, cs⟩
        cases it <;> simp [stepF, encParsedSROIQItem_def, mkEnc_def]
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encList encParsedSROIQItem) (encP := encList encParsedSROIQItem)
    (encA := encParsedSROIQItem) (encB := eSt)
    (par := fun l => l) (list := fun l => l) (init := fun _ => some (0, [], [], []))
    (step := fun _ st it => stepF st it)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (some (0, [], [], []))) hstep
    (invariant := fun _ consumed st =>
      match st with
      | none => True
      | some (ph, axs, rs, cs) =>
          ph ≤ 2 ∧
          (encList encHornALCHOIQAxiom axs).length + (encList encNat rs).length +
            (encList (encPair encNat (encPair encNat encNat)) cs).length ≤
          (encList encParsedSROIQItem consumed).length)
    (fun _ => by simp [encList_nil])
    (fun _ consumed st it _ hinv => by
      cases st with
      | none => trivial
      | some s =>
        rcases s with ⟨ph, axs, rs, cs⟩
        have happ : ∀ l : List ParsedSROIQItem, (encList encParsedSROIQItem (l ++ [it])).length =
            (encList encParsedSROIQItem l).length +
              (frame (encParsedSROIQItem it)).length := fun l => by
          induction l with
          | nil => simp [encList_nil, encList_cons]
          | cons y ys ih =>
            rw [List.cons_append, encList_cons, encList_cons, List.length_append,
              List.length_append, ih]; omega
        cases it with
        | ax a =>
          simp only [stepF]
          split_ifs
          · refine ⟨by omega, ?_⟩
            have ha : (encParsedSROIQItem (.ax a)).length =
                (encHornALCHOIQAxiom a).length + 2 := rfl
            rw [happ, encList_cons, List.length_append, length_frame, length_frame, ha]; omega
          · trivial
        | inv r =>
          simp only [stepF]
          split_ifs
          · refine ⟨by omega, ?_⟩
            have hr : (encParsedSROIQItem (.inv r)).length = (encNat r).length + 2 := rfl
            rw [happ, encList_cons, List.length_append, length_frame, length_frame, hr]; omega
          · trivial
        | chain c =>
          refine ⟨by omega, ?_⟩
          have hc : (encParsedSROIQItem (.chain c)).length =
              (encPair encNat (encPair encNat encNat) c).length + 2 := rfl
          rw [happ, encList_cons, List.length_append, length_frame, length_frame, hc]; omega)
    (size := fun l => 6 * (encList encParsedSROIQItem l).length + 20)
    (by refine ⟨fun N => 6 * N + 20, by fun_prop, fun _ => le_rfl⟩)
    (fun l consumed st hpref hinv => by
      cases st with
      | none => simp [eSt, encOption_none]
      | some s =>
        rcases s with ⟨ph, axs, rs, cs⟩
        have hlen : (encList encParsedSROIQItem consumed).length ≤
            (encList encParsedSROIQItem l).length := by
          obtain ⟨suf, hsuf⟩ := hpref; rw [← hsuf]
          clear hsuf hinv
          induction consumed with
          | nil => simp [encList_nil]
          | cons y ys ih => simp only [List.cons_append, encList_cons, List.length_append]; omega
        simp only [eSt, eOut, encOption_some, List.length_cons, length_encPair, encUnary_apply,
          List.length_replicate]
        omega)
  have hfin : ComputableInPolyTime
      (fun l => (l.foldl stepF (some (0, [], [], []))).map
        fun s => (s.2.1.reverse, s.2.2.1.reverse, s.2.2.2.reverse))
      (encList encParsedSROIQItem) (encOption eOut) :=
    ComputableInPolyTime.optionMapWithInput
      (f := fun _ (s : ℕ × (List HornALCHOIQAxiom × List ℕ × List (ℕ × ℕ × ℕ))) =>
        (s.2.1.reverse, s.2.2.1.reverse, s.2.2.2.reverse)) hfold.1 (by
      have hs := (ComputableInPolyTime.snd encUnary eOut).comp
        (ComputableInPolyTime.snd (encList encParsedSROIQItem) (encPair encUnary eOut))
      have h1 := (ComputableInPolyTime.listReverse encHornALCHOIQAxiom).comp
        ((ComputableInPolyTime.fst _ _).comp hs)
      have h2 := (ComputableInPolyTime.listReverse encNat).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs))
      have h3 := (ComputableInPolyTime.listReverse (encPair encNat (encPair encNat encNat))).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs))
      exact h1.prod (h2.prod h3))
  exact hfin.of_enc_eq fun l => by
    congr 1
    have h := heq_fold l 0 [] [] []
    simpa using h.symm

theorem poly_parseHornSROIQTBox :
    ComputableInPolyTime parseHornSROIQTBox
      (encList encFOFormula) (encOption encHornSROIQTBox) := by
  have hmap : ComputableInPolyTime
      (fun tb : TBox => tb.map fun φ => parseSROIQFormulaB (encFOFormula φ))
      (encList encFOFormula) (encList (encOption encParsedSROIQItem)) :=
    ComputableInPolyTime.mapWith
      (f := fun p : Unit × FOFormula => parseSROIQFormulaB (encFOFormula p.2))
      (poly_parseSROIQFormulaB.comp
        ((ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.snd encUnit _)))
      (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
  have hallSome := ComputableInPolyTime.allWith
    (test := fun p : Unit × Option ParsedSROIQItem => p.2.isSome)
    (ComputableInPolyTime.optionIsSome
      (ComputableInPolyTime.snd encUnit (encOption encParsedSROIQItem)))
    (ComputableInPolyTime.const ()) hmap
  have hunwrap : ComputableInPolyTime
      (fun tb : TBox => (tb.map fun φ => parseSROIQFormulaB (encFOFormula φ)).map
        fun o => o.getD (.inv 0))
      (encList encFOFormula) (encList encParsedSROIQItem) :=
    ComputableInPolyTime.mapWith
      (f := fun p : Unit × Option ParsedSROIQItem => p.2.getD (.inv 0))
      (ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd encUnit _)
        (ComputableInPolyTime.const (ParsedSROIQItem.inv 0)))
      (ComputableInPolyTime.const ()) hmap
  have hsplit := poly_splitSROIQItems.comp hunwrap
  have haxC : ComputableInPolyTime HornALCHOIQAxiom.concepts
      encHornALCHOIQAxiom (encList encNat) := by
    have ht := poly_axTag
    have h0 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)
    have h1 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 1)
    have h2 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 2)
    have h3 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 3)
    have h4 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 4)
    have h5 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 5)
    have hnil := ComputableInPolyTime.const (encIn := encHornALCHOIQAxiom)
      (encOut := encList encNat) []
    have hlhs := poly_axConjLhs
    have hrhs := poly_axConjRhs
    have hconj := ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrhs)
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.optionGetDWithInput hrhs
          (ComputableInPolyTime.const (encOut := encNat) 0)).prod hlhs)) hlhs
    have h13 := (ComputableInPolyTime.cons encNat).comp
      (poly_axArg1.prod ((ComputableInPolyTime.cons encNat).comp (poly_axArg3.prod hnil)))
    have h23 := (ComputableInPolyTime.cons encNat).comp
      (poly_axArg2.prod ((ComputableInPolyTime.cons encNat).comp (poly_axArg3.prod hnil)))
    have h1s := (ComputableInPolyTime.cons encNat).comp (poly_axArg1.prod hnil)
    have h2s := (ComputableInPolyTime.cons encNat).comp (poly_axArg2.prod hnil)
    exact (ComputableInPolyTime.ite h0 hconj
      (ComputableInPolyTime.ite h1 h13
        (ComputableInPolyTime.ite h2 h23
          (ComputableInPolyTime.ite h3 h13
            (ComputableInPolyTime.ite h4 h1s
              (ComputableInPolyTime.ite h5 hnil h2s)))))).of_enc_eq fun ax => by
      congr 1; cases ax with
      | conj lhs rhs => cases rhs <;> rfl
      | _ => rfl
  have haxI : ComputableInPolyTime HornALCHOIQAxiom.inds
      encHornALCHOIQAxiom (encList encNat) := by
    have ht := poly_axTag
    have h4 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 4)
    have h6 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 6)
    have hnil := ComputableInPolyTime.const (encIn := encHornALCHOIQAxiom)
      (encOut := encList encNat) []
    have h2s := (ComputableInPolyTime.cons encNat).comp (poly_axArg2.prod hnil)
    have h1s := (ComputableInPolyTime.cons encNat).comp (poly_axArg1.prod hnil)
    exact (ComputableInPolyTime.ite h4 h2s (ComputableInPolyTime.ite h6 h1s hnil)).of_enc_eq
      fun ax => by congr 1; cases ax <;> rfl
  have hbuild := ComputableInPolyTime.optionMapWithInput
    (f := fun _ (t : List HornALCHOIQAxiom × List ℕ × List (ℕ × ℕ × ℕ)) =>
      HornSROIQTBox.mk (HornALCHOIQTBox.mk (dedupList (t.1.flatMap HornALCHOIQAxiom.concepts))
        t.2.1 (dedupList (t.1.flatMap HornALCHOIQAxiom.inds)) t.1) t.2.2) hsplit (by
    let eT := encPair (encList encHornALCHOIQAxiom)
      (encPair (encList encNat) (encList (encPair encNat (encPair encNat encNat))))
    have ht := ComputableInPolyTime.snd (encList encFOFormula) eT
    have haxs := (ComputableInPolyTime.fst _ _).comp ht
    have hrs := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp ht)
    have hcs := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp ht)
    have hcsC := poly_dedupList_nat.comp (ComputableInPolyTime.flatMapWith
      (f := fun p : Unit × HornALCHOIQAxiom => p.2.concepts)
      (haxC.comp (ComputableInPolyTime.snd encUnit _)) (ComputableInPolyTime.const ()) haxs)
    have hcsI := poly_dedupList_nat.comp (ComputableInPolyTime.flatMapWith
      (f := fun p : Unit × HornALCHOIQAxiom => p.2.inds)
      (haxI.comp (ComputableInPolyTime.snd encUnit _)) (ComputableInPolyTime.const ()) haxs)
    exact (poly_sroiq_mk.comp
      ((poly_alchoiq_mk.comp (hcsC.prod (hrs.prod (hcsI.prod haxs)))).prod hcs)).of_enc_eq
      fun _ => rfl)
  exact (ComputableInPolyTime.ite hallSome hbuild
    (ComputableInPolyTime.const (encOut := encOption encHornSROIQTBox) none)).of_enc_eq fun tb => by
    congr 1
    have hmapM : ∀ l : List FOFormula,
        (l.all fun φ => (parseSROIQFormula φ).isSome) = true →
        l.mapM parseSROIQFormula = some (l.map fun φ => (parseSROIQFormula φ).getD (.inv 0)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons φ tl ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_true] at h
        cases hφ : parseSROIQFormula φ with
        | none => rw [hφ] at h; simp at h
        | some it =>
          simp only [List.mapM_cons, hφ, bind, Option.bind_some, ih h.2, pure, List.map_cons,
            Option.getD_some]
    have hmapM_none : ∀ l : List FOFormula,
        (l.all fun φ => (parseSROIQFormula φ).isSome) = false →
        l.mapM parseSROIQFormula = none := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons φ tl ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_false_iff] at h
        cases hφ : parseSROIQFormula φ with
        | none => simp [List.mapM_cons, hφ]
        | some it =>
          simp only [hφ, Option.isSome_some, Bool.true_eq_false, false_or] at h
          simp [List.mapM_cons, hφ, ih h]
    have heqMap : (tb.map fun φ => parseSROIQFormulaB (encFOFormula φ)) =
        tb.map parseSROIQFormula := List.map_congr_left fun φ _ => parseSROIQFormulaB_eq φ
    have heqAll : ((tb.map fun φ => parseSROIQFormulaB (encFOFormula φ)).all Option.isSome) =
        tb.all (fun φ => (parseSROIQFormula φ).isSome) := by
      rw [heqMap, List.all_map]; rfl
    dsimp only [Function.comp_apply]
    rw [heqAll]
    dsimp only [parseHornSROIQTBox_def]
    cases hall : tb.all (fun φ => (parseSROIQFormula φ).isSome) with
    | false =>
      rw [hmapM_none tb hall]; rfl
    | true =>
      rw [hmapM tb hall, heqMap]
      simp only [bind, Option.bind_some, ↓reduceIte]
      have hmap_eq : (List.map (fun o : Option ParsedSROIQItem => o.getD (.inv 0))
          (tb.map parseSROIQFormula)) =
          tb.map (fun φ => (parseSROIQFormula φ).getD (.inv 0)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      cases splitSROIQItems 0 (tb.map fun φ => (parseSROIQFormula φ).getD (.inv 0)) with
      | none => rfl
      | some t => rfl

/-! ### Poly-Time Non-Simple Roles and Regularity Witness Search -/

theorem poly_nonSimpleRolesB :
    ComputableInPolyTime nonSimpleRolesB encHornSROIQTBox (encList encNat) := by
  let ePar := encHornSROIQTBox
  let eSt := encList encNat
  have hstep : ComputableInPolyTime
      (fun p : HornSROIQTBox × List ℕ => nonSimpleStep p.1 p.2) (encPair ePar eSt) eSt := by
    let eQ := encPair ePar eSt
    have hT := ComputableInPolyTime.fst ePar eSt
    have hcur := ComputableInPolyTime.snd ePar eSt
    have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp hT)
    have htest : ComputableInPolyTime
        (fun q : (HornSROIQTBox × List ℕ) × ℕ =>
          q.1.2.contains q.2 ||
          q.1.2.contains (invRole q.2) ||
          q.1.1.roleChains.any (fun c => c.2.2 == q.2) ||
          q.1.1.base.axioms.any (fun ax => match ax with
            | .roleSub r s' => s' == q.2 && q.1.2.contains r
            | _ => false))
        (encPair eQ encNat) encBool := by
      let eR := encPair eQ encNat
      have hT' := (ComputableInPolyTime.fst ePar eSt).comp (ComputableInPolyTime.fst eQ encNat)
      have hcur' := (ComputableInPolyTime.snd ePar eSt).comp (ComputableInPolyTime.fst eQ encNat)
      have hs := ComputableInPolyTime.snd eQ encNat
      have hc1 := poly_list_contains hcur' hs
      have hc2 := poly_list_contains hcur' (poly_invRole.comp hs)
      have hc3 := ComputableInPolyTime.anyWith
        (test := fun p : ℕ × (ℕ × ℕ × ℕ) => p.2.2.2 == p.1)
        (ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
            (ComputableInPolyTime.snd encNat _)))
          (ComputableInPolyTime.fst encNat _))
        hs (poly_sroiq_roleChains.comp hT')
      have hc4 : ComputableInPolyTime
          (fun q : (HornSROIQTBox × List ℕ) × ℕ =>
            q.1.1.base.axioms.any fun ax => match ax with
              | .roleSub r s' => s' == q.2 && q.1.2.contains r
              | _ => false) eR encBool :=
        ComputableInPolyTime.anyWith
          (encP := encPair (encList encNat) encNat) (encA := encHornALCHOIQAxiom)
          (test := fun p : (List ℕ × ℕ) × HornALCHOIQAxiom =>
            match p.2 with | .roleSub r s' => s' == p.1.2 && p.1.1.contains r | _ => false)
          (by
            let eL := encPair (encList encNat) encNat
            have hcurP := (ComputableInPolyTime.fst (encList encNat) encNat).comp
              (ComputableInPolyTime.fst eL encHornALCHOIQAxiom)
            have hsP := (ComputableInPolyTime.snd (encList encNat) encNat).comp
              (ComputableInPolyTime.fst eL encHornALCHOIQAxiom)
            have haxP := ComputableInPolyTime.snd eL encHornALCHOIQAxiom
            have h5 := ComputableInPolyTime.unary_beq (poly_axTag.comp haxP)
              (ComputableInPolyTime.const 5)
            have hbody := ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.beq (poly_axArg2.comp haxP) hsP)
              (poly_list_contains hcurP (poly_axArg1.comp haxP))
            exact (ComputableInPolyTime.bool_and' h5 hbody).of_enc_eq fun p => by
              congr 1; rcases p with ⟨⟨cur, s⟩, ax⟩; cases ax <;> rfl)
          (hcur'.prod hs) (poly_alchoiq_axioms.comp (poly_sroiq_base.comp hT'))
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hc1 hc2) hc3) hc4
    exact ComputableInPolyTime.filterWith htest ComputableInPolyTime.id' hroles
  have hcount : ComputableInPolyTime (fun T : HornSROIQTBox => T.base.roles.length + 1)
      encHornSROIQTBox encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encNat).comp
        (poly_alchoiq_roles.comp poly_sroiq_base))
      (ComputableInPolyTime.const 1)
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := encHornSROIQTBox) (encPar := ePar) (encState := eSt)
    (par := fun T => T) (count := fun T => T.base.roles.length + 1)
    (init := fun _ => []) (step := nonSimpleStep)
    ComputableInPolyTime.id' hcount (ComputableInPolyTime.const []) hstep
    (invariant := fun T _ st => st.Sublist T.base.roles)
    (fun _ => List.nil_sublist _)
    (fun T _ _ _ _ => List.filter_sublist)
    (size := fun T => (encList encNat T.base.roles).length)
    (poly_alchoiq_roles.comp poly_sroiq_base).polyBounded_length
    (fun T _ st _ hsub => by
      clear hstep hcount
      change (encList encNat st).length ≤ (encList encNat T.base.roles).length
      generalize T.base.roles = l at hsub
      induction hsub with
      | slnil => simp [encList_nil]
      | cons a _ ih => simp only [encList_cons, List.length_append]; omega
      | cons_cons a _ ih => simp only [encList_cons, List.length_append]; omega)
  exact hiter.1

/-- Check regularity of `T` against a unary-encoded assignment list `vals` on `T.evenRoles`. -/
@[expose]
def checkRankDirVals (T : HornSROIQTBox) (vals : List ℕ) : Bool :=
  checkRankDir T (rankFromVals T.evenRoles vals) (dirFromVals T.evenRoles vals)

/-- Bounded search for a regularity witness `vals` on `T.evenRoles`. -/
@[expose]
def findRankDirP (T : HornSROIQTBox) (P : ℕ) : Option (List ℕ) :=
  let E := T.evenRoles
  let base := 2 * (E.length + 1)
  let cnt := min P (powCapped P base E.length)
  ((List.range cnt).find? fun idx =>
    checkRankDirVals T (decodeTuple 0 (List.range base) E.length idx)).map fun idx =>
      decodeTuple 0 (List.range base) E.length idx

theorem findRankDirP_sound {T : HornSROIQTBox} {P : ℕ} {vals : List ℕ}
    (h : findRankDirP T P = some vals) :
    vals.length = T.evenRoles.length ∧
    (∀ v ∈ vals, v < 2 * (T.evenRoles.length + 1)) ∧
    checkRankDirVals T vals = true := by
  unfold findRankDirP at h
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨idx, hfind, rfl⟩ := h
  have hpred := List.find?_some hfind
  refine ⟨decodeTuple_length _ _ _ _, fun v hv => ?_, hpred⟩
  have hne : List.range (2 * (T.evenRoles.length + 1)) ≠ [] := by
    intro heq
    have := congrArg List.length heq; simp at this
  exact List.mem_range.mp (decodeTuple_mem 0 hne _ _ hv)

theorem findRankDirP_complete {T : HornSROIQTBox} {P : ℕ}
    (hnodup : T.base.roles.Nodup)
    (hinvR : ∀ r ∈ T.base.roles, invRole r ∈ T.base.roles)
    (hsubR : ∀ r s, .roleSub r s ∈ T.base.axioms → r ∈ T.base.roles ∧ s ∈ T.base.roles)
    (hchR : ∀ c ∈ T.roleChains, c.1 ∈ T.base.roles ∧ c.2.1 ∈ T.base.roles ∧ c.2.2 ∈ T.base.roles)
    (hP : (2 * (T.evenRoles.length + 1)) ^ T.evenRoles.length ≤ P)
    (hreg : T.IsRegular) :
    ∃ vals, findRankDirP T P = some vals := by
  obtain ⟨vals, hlen, hlt, hchk⟩ := (isRegular_iff_exists_vals hnodup hinvR hsubR hchR).mp hreg
  let E := T.evenRoles
  let base := 2 * (E.length + 1)
  have hmem : ∀ v ∈ vals, v ∈ List.range base := fun v hv => List.mem_range.mpr (hlt v hv)
  obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 (List.range base) hlen hmem
  rw [List.length_range] at hidx
  have hcnt : min P (powCapped P base E.length) = base ^ E.length := by
    have hP' : base ^ E.length ≤ P := hP
    rw [powCapped_eq_of_le P base E.length hP']; omega
  unfold findRankDirP
  dsimp only
  cases hf : (List.range (min P (powCapped P base E.length))).find?
      (fun i => checkRankDirVals T (decodeTuple 0 (List.range base) E.length i)) with
  | some i => exact ⟨_, rfl⟩
  | none =>
    have hfalse := List.find?_eq_none.mp hf idx (List.mem_range.mpr (by rw [hcnt]; exact hidx))
    rw [hdec] at hfalse
    exact absurd hchk hfalse

private theorem nat_bits_getD_zero (r : ℕ) : r.bits.getD 0 false = decide (r % 2 ≠ 0) := by
  cases r using Nat.binaryRec with
  | zero => simp
  | bit b m =>
    by_cases h0 : m = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.bit]
    · have hbits : (Nat.bit b m).bits = b :: m.bits := by
        cases b with
        | false =>
          have hm : m ≠ 0 := fun h' => h0 ⟨h', rfl⟩
          simpa [Nat.bit] using Nat.bit0_bits m hm
        | true => simp [Nat.bit]
      rw [hbits, List.getD_cons_zero]
      cases b <;> simp [Nat.bit]

theorem poly_evenRoles :
    ComputableInPolyTime HornSROIQTBox.evenRoles encHornSROIQTBox (encList encNat) := by
  rw [show HornSROIQTBox.evenRoles = fun T => T.base.roles.filter (fun r => r % 2 == 0) from
    funext HornSROIQTBox.evenRoles_def]
  have hroles := poly_alchoiq_roles.comp poly_sroiq_base
  have htest : ComputableInPolyTime (fun r : ℕ => r % 2 == 0) encNat encBool := by
    have hb0 := ComputableInPolyTime.bitsGetDWithInput
      ComputableInPolyTime.natBits (ComputableInPolyTime.const 0) false
    exact (ComputableInPolyTime.ite hb0 (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)).of_enc_eq fun r => by
      congr 1
      simp only [nat_bits_getD_zero]
      by_cases h0 : r % 2 = 0 <;> simp [h0]
  exact ComputableInPolyTime.filterWith (htest.comp (ComputableInPolyTime.snd encUnit encNat))
    (ComputableInPolyTime.const ()) hroles

theorem poly_rankFromVals :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => rankFromVals p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encUnary)) encNat) encUnary := by
  dsimp only [rankFromVals_def]
  let eIn := encPair (encPair (encList encNat) (encList encUnary)) encNat
  have hE : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1) eIn (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hV : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2) eIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2) eIn encNat :=
    ComputableInPolyTime.snd _ _
  have hisOdd := ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.natBits.comp hr) (ComputableInPolyTime.const 0) false
  have he : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ =>
      if p.2 % 2 = 0 then p.2 else invRole p.2) eIn encNat :=
    (ComputableInPolyTime.ite hisOdd (poly_invRole.comp hr) hr).of_enc_eq fun p => by
      congr 1
      rcases p with ⟨⟨_, _⟩, r⟩
      dsimp only [Function.comp_apply]
      simp only [nat_bits_getD_zero]
      by_cases h0 : r % 2 = 0 <;> simp [h0]
  have hidx := (poly_list_idxOf? encNat).comp (hE.prod he)
  have hisSome := ComputableInPolyTime.optionIsSome hidx
  have hi := ComputableInPolyTime.optionGetDWithInput hidx (ComputableInPolyTime.const 0)
  have hval := ComputableInPolyTime.listGetDWithInput hV hi 0
  have hdiv := ComputableInPolyTime.unary_div' hval (ComputableInPolyTime.const 2)
  exact (ComputableInPolyTime.ite hisSome hdiv (ComputableInPolyTime.const 0)).of_enc_eq fun p => by
    congr 1; dsimp only [Function.comp_apply]
    have hopt : ∀ o : Option ℕ,
        (match o with | some i => p.1.2.getD i 0 / 2 | none => 0) =
        if o.isSome = true then p.1.2.getD (o.getD 0) 0 / 2 else 0 := fun o => by cases o <;> rfl
    exact hopt _

theorem poly_dirFromVals :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => dirFromVals p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encUnary)) encNat) encBool := by
  dsimp only [dirFromVals_def]
  let eIn := encPair (encPair (encList encNat) (encList encUnary)) encNat
  have hE : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1) eIn (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hV : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2) eIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2) eIn encNat :=
    ComputableInPolyTime.snd _ _
  have hisOdd := ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.natBits.comp hr) (ComputableInPolyTime.const 0) false
  have he : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ =>
      if p.2 % 2 = 0 then p.2 else invRole p.2) eIn encNat :=
    (ComputableInPolyTime.ite hisOdd (poly_invRole.comp hr) hr).of_enc_eq fun p => by
      congr 1
      rcases p with ⟨⟨_, _⟩, r⟩
      dsimp only [Function.comp_apply]
      simp only [nat_bits_getD_zero]
      by_cases h0 : r % 2 = 0 <;> simp [h0]
  have hidx := (poly_list_idxOf? encNat).comp (hE.prod he)
  have hisSome := ComputableInPolyTime.optionIsSome hidx
  have hi := ComputableInPolyTime.optionGetDWithInput hidx (ComputableInPolyTime.const 0)
  have hval := ComputableInPolyTime.listGetDWithInput hV hi 0
  have hd := ComputableInPolyTime.ite hisSome
    (ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_mod' hval (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const (encOut := encBool) true)
  have hnotd := ComputableInPolyTime.ite hd
    (ComputableInPolyTime.const (encOut := encBool) false)
    (ComputableInPolyTime.const (encOut := encBool) true)
  exact (ComputableInPolyTime.ite hisOdd hnotd hd).of_enc_eq fun p => by
    congr 1
    rcases p with ⟨⟨E, V⟩, r⟩
    dsimp only [Function.comp_apply]
    simp only [nat_bits_getD_zero]
    have hopt : ∀ o : Option ℕ,
        (if r % 2 = 0 then (match o with | some i => V.getD i 0 % 2 == 0 | none => true)
         else !(match o with | some i => V.getD i 0 % 2 == 0 | none => true)) =
        (if decide (r % 2 ≠ 0) = true then
          if (if o.isSome = true then V.getD (o.getD 0) 0 % 2 == 0 else true) = true then false
          else true
         else if o.isSome = true then V.getD (o.getD 0) 0 % 2 == 0 else true) := fun o => by
      by_cases h0 : r % 2 = 0 <;> cases o <;> simp [h0]; rfl
    exact hopt _

theorem poly_checkRankDirVals :
    ComputableInPolyTime (fun p : HornSROIQTBox × List ℕ => checkRankDirVals p.1 p.2)
      (encPair encHornSROIQTBox (encList encUnary)) encBool := by
  dsimp only [checkRankDirVals, checkRankDir_def]
  let eIn := encPair encHornSROIQTBox (encList encUnary)
  have hT := ComputableInPolyTime.fst encHornSROIQTBox (encList encUnary)
  have hV := ComputableInPolyTime.snd encHornSROIQTBox (encList encUnary)
  have hE := poly_evenRoles.comp hT
  have hEV := hE.prod hV
  have haxs := poly_alchoiq_axioms.comp (poly_sroiq_base.comp hT)
  have hchs := poly_sroiq_roleChains.comp hT
  have h1 : ComputableInPolyTime
      (fun p : HornSROIQTBox × List ℕ =>
        p.1.base.axioms.all fun ax => match ax with
          | .roleSub r s =>
              decide (rankFromVals p.1.evenRoles p.2 r ≤ rankFromVals p.1.evenRoles p.2 s) &&
              (decide (rankFromVals p.1.evenRoles p.2 r ≠ rankFromVals p.1.evenRoles p.2 s) ||
                (r == s) || (r == invRole s))
          | _ => true) eIn encBool :=
    (ComputableInPolyTime.allWith
      (encP := encPair (encList encNat) (encList encUnary)) (encA := encHornALCHOIQAxiom)
      (test := fun q : (List ℕ × List ℕ) × HornALCHOIQAxiom => match q.2 with
        | .roleSub r s =>
            decide (rankFromVals q.1.1 q.1.2 r ≤ rankFromVals q.1.1 q.1.2 s) &&
            (decide (rankFromVals q.1.1 q.1.2 r ≠ rankFromVals q.1.1 q.1.2 s) ||
              (r == s) || (r == invRole s))
        | _ => true)
      (by
        let eQ := encPair (encPair (encList encNat) (encList encUnary)) encHornALCHOIQAxiom
        have hEV' := ComputableInPolyTime.fst (encPair (encList encNat) (encList encUnary))
          encHornALCHOIQAxiom
        have hax' := ComputableInPolyTime.snd (encPair (encList encNat) (encList encUnary))
          encHornALCHOIQAxiom
        have hr := poly_axArg1.comp hax'
        have hs := poly_axArg2.comp hax'
        have hrr := poly_rankFromVals.comp (hEV'.prod hr)
        have hrs := poly_rankFromVals.comp (hEV'.prod hs)
        have h5 := ComputableInPolyTime.unary_beq (poly_axTag.comp hax')
          (ComputableInPolyTime.const 5)
        have hne := ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hrr hrs)
          (ComputableInPolyTime.const (encOut := encBool) false)
          (ComputableInPolyTime.const (encOut := encBool) true)
        have hbody := ComputableInPolyTime.bool_and' (poly_unary_le' hrr hrs)
          (ComputableInPolyTime.bool_or'
            (ComputableInPolyTime.bool_or' hne (ComputableInPolyTime.beq hr hs))
            (ComputableInPolyTime.beq hr (poly_invRole.comp hs)))
        exact (ComputableInPolyTime.ite h5 hbody
          (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq fun q => by
            congr 1; rcases q with ⟨⟨E, V⟩, ax⟩; cases ax <;> simp [axTag_eq1, axTag_eq2, axTag_eq3,
              axTag_eq4, axTag_eq5, axTag_eq6, axTag_eq7,
              axArg1_eq6,
              axArg2_eq6]; rfl)
      hEV haxs).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun p : HornSROIQTBox × List ℕ =>
        p.1.roleChains.all fun c =>
          let rank := rankFromVals p.1.evenRoles p.2
          let dir := dirFromVals p.1.evenRoles p.2
          let r₁ := c.1; let r₂ := c.2.1; let s := c.2.2
          (decide (rank r₁ < rank s) && decide (rank r₂ < rank s)) ||
          ((r₁ == s) && (r₂ == s)) ||
          (!p.1.base.axioms.contains (.roleSub (invRole s) s) &&
           !p.1.base.axioms.contains (.roleSub s (invRole s)) &&
           ((dir s && (r₁ == s) && decide (rank r₂ < rank s)) ||
            (!dir s && decide (rank r₁ < rank s) && (r₂ == s))))) eIn encBool :=
    (ComputableInPolyTime.allWith
      (encP := encPair (encPair (encList encNat) (encList encUnary)) (encList encHornALCHOIQAxiom))
      (encA := encPair encNat (encPair encNat encNat))
      (test := fun q : ((List ℕ × List ℕ) × List HornALCHOIQAxiom) × (ℕ × ℕ × ℕ) =>
        let rank := rankFromVals q.1.1.1 q.1.1.2
        let dir := dirFromVals q.1.1.1 q.1.1.2
        let r₁ := q.2.1; let r₂ := q.2.2.1; let s := q.2.2.2
        (decide (rank r₁ < rank s) && decide (rank r₂ < rank s)) ||
        ((r₁ == s) && (r₂ == s)) ||
        (!q.1.2.contains (.roleSub (invRole s) s) &&
         !q.1.2.contains (.roleSub s (invRole s)) &&
         ((dir s && (r₁ == s) && decide (rank r₂ < rank s)) ||
          (!dir s && decide (rank r₁ < rank s) && (r₂ == s)))))
      (by
        let eP := encPair (encPair (encList encNat) (encList encUnary))
          (encList encHornALCHOIQAxiom)
        let eC := encPair encNat (encPair encNat encNat)
        let eQ := encPair eP eC
        have hEV' := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eP eC)
        have haxs' := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eP eC)
        have hc := ComputableInPolyTime.snd eP eC
        have hr1 := (ComputableInPolyTime.fst encNat _).comp hc
        have hr2 := (ComputableInPolyTime.fst encNat encNat).comp
          ((ComputableInPolyTime.snd encNat _).comp hc)
        have hs := (ComputableInPolyTime.snd encNat encNat).comp
          ((ComputableInPolyTime.snd encNat _).comp hc)
        have rk1 := poly_rankFromVals.comp (hEV'.prod hr1)
        have rk2 := poly_rankFromVals.comp (hEV'.prod hr2)
        have rks := poly_rankFromVals.comp (hEV'.prod hs)
        have ds := poly_dirFromVals.comp (hEV'.prod hs)
        have notb : ∀ {f : _ → Bool}, ComputableInPolyTime f eQ encBool →
            ComputableInPolyTime (fun x => !f x) eQ encBool := fun {f} hf =>
          (ComputableInPolyTime.ite hf (ComputableInPolyTime.const false)
            (ComputableInPolyTime.const true)).of_enc_eq fun x => by congr 1; cases f x <;> rfl
        have hn1 := notb (poly_list_contains haxs'
          (poly_ax_roleSub.comp ((poly_invRole.comp hs).prod hs)))
        have hn2 := notb (poly_list_contains haxs'
          (poly_ax_roleSub.comp (hs.prod (poly_invRole.comp hs))))
        have hb1 := ComputableInPolyTime.bool_and' (poly_unary_lt' rk1 rks) (poly_unary_lt' rk2 rks)
        have hb2 := ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.beq hr1 hs) (ComputableInPolyTime.beq hr2 hs)
        have hb3a := ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' ds (ComputableInPolyTime.beq hr1 hs))
          (poly_unary_lt' rk2 rks)
        have hb3b := ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (notb ds) (poly_unary_lt' rk1 rks))
          (ComputableInPolyTime.beq hr2 hs)
        exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hb1 hb2)
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hn1 hn2)
            (ComputableInPolyTime.bool_or' hb3a hb3b)))
      (hEV.prod haxs) hchs).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.bool_and' h1 h2

theorem poly_findRankDirP :
    ComputableInPolyTime (fun p : HornSROIQTBox × ℕ => findRankDirP p.1 p.2)
      (encPair encHornSROIQTBox encUnary) (encOption (encList encUnary)) := by
  unfold findRankDirP
  let eIn := encPair encHornSROIQTBox encUnary
  have hT := ComputableInPolyTime.fst encHornSROIQTBox encUnary
  have hP := ComputableInPolyTime.snd encHornSROIQTBox encUnary
  have hElen := (ComputableInPolyTime.length_list encNat).comp (poly_evenRoles.comp hT)
  have hbase := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.unary_add' hElen (ComputableInPolyTime.const 1))
  have hpow := computableInPolyTime_powCapped.comp ((hP.prod hbase).prod hElen)
  have hcnt : ComputableInPolyTime
      (fun p : HornSROIQTBox × ℕ => min p.2 (powCapped p.2 (2 * (p.1.evenRoles.length + 1))
        p.1.evenRoles.length)) eIn encUnary :=
    (ComputableInPolyTime.ite (poly_unary_le' hP hpow) hP hpow).of_enc_eq fun p => by
      congr 1; dsimp only [Function.comp_apply]
      by_cases h : p.2 ≤ powCapped p.2 (2 * (p.1.evenRoles.length + 1)) p.1.evenRoles.length
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_ge h)]
  have hrange := ComputableInPolyTime.range.comp hcnt
  have hdec : ComputableInPolyTime
      (fun q : (HornSROIQTBox × ℕ) × ℕ =>
        decodeTuple 0 (List.range (2 * (q.1.1.evenRoles.length + 1))) q.1.1.evenRoles.length q.2)
      (encPair eIn encUnary) (encList encUnary) := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    exact (computableInPolyTime_decodeTuple (encA := encUnary) 0).comp
      (((ComputableInPolyTime.range.comp (hbase.comp hq1)).prod (hElen.comp hq1)).prod hidx)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (q : HornSROIQTBox × ℕ) (idx : ℕ) =>
      checkRankDirVals q.1 (decodeTuple 0 (List.range (2 * (q.1.evenRoles.length + 1)))
        q.1.evenRoles.length idx)) hrange
    ((poly_checkRankDirVals.comp
      ((hT.comp (ComputableInPolyTime.fst eIn encUnary)).prod hdec)).of_enc_eq fun _ => rfl)
  exact ComputableInPolyTime.optionMapWithInput hfind hdec

end Papers.arxiv_2203_09361
