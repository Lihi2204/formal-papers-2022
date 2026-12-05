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

public import Papers.arxiv_2203_09361.HornSROIQUpperSatStep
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
# Polynomial-Time Computability of `satStepRol`, `satStepRls`, `satStepB`, and `satClosureB`

Completes the `ComputableInPolyTime` proofs for the remaining saturation step functions and
`satClosureB`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

theorem poly_satStepRol :
    ComputableInPolyTime
      (fun p : SatCtx × (ℕ × (ℕ × ℕ)) =>
        satStepRol p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encSatCtx (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eIn := encPair encSatCtx (encPair encUnary (encPair encUnary encUnary))
  have hc := ComputableInPolyTime.fst encSatCtx (encPair encUnary (encPair encUnary encUnary))
  have hj : ComputableInPolyTime (fun p : SatCtx × (ℕ × (ℕ × ℕ)) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hu : ComputableInPolyTime (fun p : SatCtx × (ℕ × (ℕ × ℕ)) => p.2.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hv : ComputableInPolyTime (fun p : SatCtx × (ℕ × (ℕ × ℕ)) => p.2.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  -- Clause 1: abox_role
  have h1 : ComputableInPolyTime
      (fun p : SatCtx × (ℕ × (ℕ × ℕ)) =>
        decide (p.2.2.1 < p.1.1.2.1.length) && decide (p.2.2.2 < p.1.1.2.1.length) &&
        p.1.1.1.2.contains
          ⟨rolePred (p.1.1.1.1.roles.getD p.2.1 0),
            [p.1.1.2.1.getD p.2.2.1 0, p.1.1.2.1.getD p.2.2.2 0]⟩)
      eIn encBool := by
    have hpred := poly_rolePred.comp (ComputableInPolyTime.listGetDWithInput
      (poly_alchoiq_roles.comp (poly_ctxT.comp hc)) hj
      0)
    have ha1 := ComputableInPolyTime.listGetDWithInput (poly_ctxO.comp hc) hu
      0
    have ha2 := ComputableInPolyTime.listGetDWithInput (poly_ctxO.comp hc) hv
      0
    have hargs := (ComputableInPolyTime.cons encNat).comp (ha1.prod
      ((ComputableInPolyTime.cons encNat).comp (ha2.prod
        (ComputableInPolyTime.const (encOut := encList encNat) []))))
    have hga := poly_groundAtom_mk.comp (hpred.prod hargs)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_unary_lt' hu (poly_ctxKO.comp hc)) (poly_unary_lt' hv (poly_ctxKO.comp hc)))
      (poly_list_contains (poly_ctxS.comp hc) hga)
  -- Clause 2: role_of_roles
  have h2R : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        maskBit q.2 q.1.2.1 && satGetRls U m n c.2.2.2 q.2 q.1.2.2.1 q.1.2.2.2)
      (encPair eIn encUnary) encBool := by
    let eQ := encPair eIn encUnary
    have hcq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ => q.1.1) eQ encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hjq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hvq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ => q.1.2.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hRq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and' (poly_maskBit.comp (hRq.prod hjq))
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq huq hvq)
  have h2 := ComputableInPolyTime.anyWith h2R ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hc))
  -- Clause 3: axioms (exR, func)
  have hFuncZ : ComputableInPolyTime
      (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) × ℕ =>
        let c := r.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        satGetRls U m n c.2.2.2 r.1.2 r.1.1.1.2.2.1 (c.1.2.1.length + r.2) &&
        satGetCon U c.2.2.2 r.1.1.2.2 (c.1.2.1.length + r.2))
      (encPair (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encUnary) encBool := by
    let eR := encPair (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encUnary
    have hcq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.1) eR encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have huq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.2.2.1) eR encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
    have hid : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.2.2) eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hRq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) × ℕ => r.1.2) eR encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hZq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) × ℕ => r.2) eR encUnary :=
      ComputableInPolyTime.snd _ _
    have hOZ := ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq) hZq
    exact ComputableInPolyTime.bool_and'
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq huq hOZ)
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hOZ)
  have hFuncR : ComputableInPolyTime
      (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
        let c := r.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 r.1.2.1 && maskBit r.2 r.1.1.2.1 &&
        (List.range twoM).any fun Z =>
          satGetRls U m n c.2.2.2 r.2 r.1.1.2.2.1 (c.1.2.1.length + Z) &&
          satGetCon U c.2.2.2 r.1.2.2 (c.1.2.1.length + Z))
      (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encBool := by
    let eR := encPair (encPair eIn (encPair encUnary encUnary)) encUnary
    have hcq : ComputableInPolyTime
        (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => r.1.1.1) eR encSatCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hjq : ComputableInPolyTime
        (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => r.1.1.2.1) eR encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hjr : ComputableInPolyTime
        (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => r.1.2.1) eR encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hRq : ComputableInPolyTime
        (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => r.2) eR encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (poly_maskBit.comp (hRq.prod hjr))
        (poly_maskBit.comp (hRq.prod hjq)))
      (ComputableInPolyTime.anyWith hFuncZ ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_ctxTwoM.comp hcq)))
  have haxBody : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        match q.2 with
        | .exR cf r d =>
          match c.1.1.1.concepts.idxOf? cf, c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            (q.1.2.1 == jr) && (q.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (2 ^ id)) &&
            satGetCon U c.2.2.2 ic q.1.2.2.1
          | _, _, _ => false
        | .func cf r d =>
          match c.1.1.1.concepts.idxOf? cf, c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            satGetCon U c.2.2.2 ic q.1.2.2.1 && satGetRol U m c.2.2.2 jr q.1.2.2.1 q.1.2.2.2 &&
            satGetCon U c.2.2.2 id q.1.2.2.2 && satGetNam U c.2.2.2 q.1.2.2.2 &&
            (List.range twoN).any fun R =>
              maskBit R jr && maskBit R q.1.2.1 &&
              (List.range twoM).any fun Z =>
                satGetRls U m n c.2.2.2 R q.1.2.2.1 (c.1.2.1.length + Z) &&
                satGetCon U c.2.2.2 id (c.1.2.1.length + Z)
          | _, _, _ => false
        | _ => false)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.1)
        eQ encSatCtx := (ComputableInPolyTime.fst _ _).comp hcu
    have hjq : ComputableInPolyTime (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.2.1)
        eQ encUnary := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have huq : ComputableInPolyTime
        (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.2.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have hvq : ComputableInPolyTime
        (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have htag := poly_axTag.comp hax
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
    have hidxOK := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho1)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho2)
        (ComputableInPolyTime.optionIsSome ho3))
    have hExRB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut :=
          encUnary) 1)) hidxOK)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq hjq hjr)
          (ComputableInPolyTime.unary_beq hvq (ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq)
              (poly_maskTwoPowP.comp ((poly_ctxP.comp hcq).prod hid)))))
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic huq))
    have hFuncB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut :=
          encUnary) 3)) hidxOK)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic huq)
              (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxSt.comp hcq)
                hjr huq hvq))
            (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hvq))
          (poly_satGetNam (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hvq))
        (ComputableInPolyTime.anyWith hFuncR (hcu.prod (hjr.prod hid))
          (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq))))
    exact (ComputableInPolyTime.bool_or' hExRB hFuncB).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨ctx, j, u, v⟩, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | exR cf r d =>
        simp only [axTag_eq2, axArg1_eq2, axArg2_eq2, axArg3_eq1, beq_self_eq_true, Bool.true_and,
          show (1 == 3) = false from rfl, Bool.false_and, Bool.or_false]
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | func cf r d =>
        simp only [axTag_eq4, axArg1_eq4, axArg2_eq4, axArg3_eq3, beq_self_eq_true, Bool.true_and,
          show (3 == 1) = false from rfl, Bool.false_and, Bool.false_or]
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | _ => rfl
  have h3 := ComputableInPolyTime.anyWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_ctxT.comp hc))
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3

/-- Helper for `ax_func_merge` inside `satStepRls`. -/
private theorem poly_satStepRls_merge :
    ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        decide (c.1.2.1.length ≤ q.1.2.2.2) && satGetCon U c.2.2.2 q.2.1 q.1.2.2.1 &&
        (List.range twoN).any fun R1 => maskBit R1 q.2.2.1 &&
          (List.range twoN).any fun R2 => maskBit R2 q.2.2.1 &&
            (q.1.2.1 == min c.1.2.2 (R1 ||| R2)) &&
            (List.range twoM).any fun Y =>
              satGetRls U m n c.2.2.2 R1 q.1.2.2.1 (c.1.2.1.length + Y) &&
              satGetCon U c.2.2.2 q.2.2.2 (c.1.2.1.length + Y) &&
              (List.range twoM).any fun Z =>
                (q.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (Y ||| Z)) &&
                satGetRls U m n c.2.2.2 R2 q.1.2.2.1 (c.1.2.1.length + Z) &&
                satGetCon U c.2.2.2 q.2.2.2 (c.1.2.1.length + Z))
      (encPair (encPair encSatCtx (encPair encUnary (encPair encUnary encUnary)))
        (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eTriple := encPair encUnary (encPair encUnary encUnary)
  let eIn := encPair (encPair encSatCtx eTriple) eTriple
  let e1 := encPair eIn encUnary
  let e2 := encPair e1 encUnary
  let e3 := encPair e2 encUnary
  let e4 := encPair e3 encUnary
  have hZ : ComputableInPolyTime
      (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ × ℕ) × ℕ =>
        let c := r.1.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        (r.1.1.1.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (r.1.2.2 ||| r.2)) &&
        satGetRls U m n c.2.2.2 r.1.2.1 r.1.1.1.1.2.2.1 (c.1.2.1.length + r.2) &&
        satGetCon U c.2.2.2 r.1.1.1.2.2.2 (c.1.2.1.length + r.2))
      (encPair (encPair e1 (encPair encUnary encUnary)) encUnary) encBool := by
    let eRZ := encPair (encPair e1 (encPair encUnary encUnary)) encUnary
    have hbase : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ × ℕ) × ℕ => r.1.1.1)
        eRZ eIn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)))
    have hid := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hR2 := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair eIn encUnary) (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.fst
          (encPair (encPair eIn encUnary) (encPair encUnary encUnary)) encUnary))
    have hY := (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd (encPair eIn encUnary) (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.fst
          (encPair (encPair eIn encUnary) (encPair encUnary encUnary)) encUnary))
    have hZq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ × ℕ) × ℕ => r.2)
        eRZ encUnary := ComputableInPolyTime.snd _ _
    have hOZ := ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq) hZq
    have hYZ := poly_maskOrP.comp (((poly_ctxP.comp hcq).prod hY).prod hZq)
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hvq (ComputableInPolyTime.unary_add'
            (poly_ctxKO.comp hcq) hYZ))
        (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
          (poly_ctxSt.comp hcq) hR2 huq hOZ))
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hOZ)).of_enc_eq
      fun r => by congr 1
  have hY : ComputableInPolyTime
      (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ × ℕ) × ℕ =>
        let c := r.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        satGetRls U m n c.2.2.2 r.1.2.1 r.1.1.1.2.2.1 (c.1.2.1.length + r.2) &&
        satGetCon U c.2.2.2 r.1.1.2.2.2 (c.1.2.1.length + r.2) &&
        (List.range twoM).any fun Z =>
          (r.1.1.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (r.2 ||| Z)) &&
          satGetRls U m n c.2.2.2 r.1.2.2 r.1.1.1.2.2.1 (c.1.2.1.length + Z) &&
          satGetCon U c.2.2.2 r.1.1.2.2.2 (c.1.2.1.length + Z))
      (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encBool := by
    let eRY := encPair (encPair eIn (encPair encUnary encUnary)) encUnary
    have hbase : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ × ℕ) × ℕ => r.1.1) eRY eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)))
    have hid := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hR1 := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd eIn (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.fst (encPair eIn (encPair encUnary encUnary)) encUnary))
    have hR2 := (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd eIn (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.fst (encPair eIn (encPair encUnary encUnary)) encUnary))
    have hYq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ × ℕ) × ℕ => r.2) eRY encUnary :=
      ComputableInPolyTime.snd _ _
    have hOY := ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq) hYq
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
          (poly_ctxSt.comp hcq) hR1 huq hOY)
        (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hOY))
      (ComputableInPolyTime.anyWith hZ ((hbase.prod hR1).prod (hR2.prod hYq))
        (ComputableInPolyTime.range.comp (poly_ctxTwoM.comp hcq)))).of_enc_eq
      fun r => by congr 1
  have hR2 : ComputableInPolyTime
      (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
        let c := r.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 r.1.1.2.2.1 && (r.1.1.1.2.1 == min c.1.2.2 (r.1.2 ||| r.2)) &&
        (List.range twoM).any fun Y =>
          satGetRls U m n c.2.2.2 r.1.2 r.1.1.1.2.2.1 (c.1.2.1.length + Y) &&
          satGetCon U c.2.2.2 r.1.1.2.2.2 (c.1.2.1.length + Y) &&
          (List.range twoM).any fun Z =>
            (r.1.1.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (Y ||| Z)) &&
            satGetRls U m n c.2.2.2 r.2 r.1.1.1.2.2.1 (c.1.2.1.length + Z) &&
            satGetCon U c.2.2.2 r.1.1.2.2.2 (c.1.2.1.length + Z))
      e2 encBool := by
    have hbase : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => r.1.1) e2 eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have hRq := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase))
    have hjr := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hR1 : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => r.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hR2q : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => r.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_maskBit.comp (hR2q.prod hjr))
        (ComputableInPolyTime.unary_beq hRq
            (poly_maskOrP.comp (((poly_ctxP.comp hcq).prod hR1).prod hR2q))))
      (ComputableInPolyTime.anyWith hY (hbase.prod (hR1.prod hR2q))
        (ComputableInPolyTime.range.comp (poly_ctxTwoM.comp hcq)))).of_enc_eq
      fun r => by congr 1
  have hR1 : ComputableInPolyTime
      (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := r.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 r.1.2.2.1 &&
        (List.range twoN).any fun R2 => maskBit R2 r.1.2.2.1 &&
          (r.1.1.2.1 == min c.1.2.2 (r.2 ||| R2)) &&
          (List.range twoM).any fun Y =>
            satGetRls U m n c.2.2.2 r.2 r.1.1.2.2.1 (c.1.2.1.length + Y) &&
            satGetCon U c.2.2.2 r.1.2.2.2 (c.1.2.1.length + Y) &&
            (List.range twoM).any fun Z =>
              (r.1.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (Y ||| Z)) &&
              satGetRls U m n c.2.2.2 R2 r.1.1.2.2.1 (c.1.2.1.length + Z) &&
              satGetCon U c.2.2.2 r.1.2.2.2 (c.1.2.1.length + Z))
      e1 encBool := by
    have hbase := ComputableInPolyTime.fst eIn encUnary
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have hjr := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hR1q := ComputableInPolyTime.snd eIn encUnary
    exact (ComputableInPolyTime.bool_and' (poly_maskBit.comp (hR1q.prod hjr))
      (ComputableInPolyTime.anyWith hR2 ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq)))).of_enc_eq
      fun r => by congr 1
  have h1 := ComputableInPolyTime.fst (encPair encSatCtx eTriple) eTriple
  have h2 := ComputableInPolyTime.snd (encPair encSatCtx eTriple) eTriple
  have hcq := (ComputableInPolyTime.fst encSatCtx eTriple).comp h1
  have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd encSatCtx eTriple).comp h1))
  have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd encSatCtx eTriple).comp h1))
  have hic := (ComputableInPolyTime.fst _ _).comp h2
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (poly_unary_le' (poly_ctxKO.comp hcq) hvq)
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic huq))
    (ComputableInPolyTime.anyWith hR1 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq)))).of_enc_eq
    fun q => by congr 1

/-- Helper for `ax_func_pull_roles` inside `satStepRls`. -/
private theorem poly_satStepRls_pull :
    ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        let invJr := c.2.1.1.getD q.2.2.1 0
        satGetCon U c.2.2.2 q.2.1 q.1.2.2.2 && satGetCon U c.2.2.2 q.2.2.2 q.1.2.2.1 &&
        (List.range twoN).any fun R1 => maskBit R1 invJr &&
          satGetRls U m n c.2.2.2 R1 q.1.2.2.1 q.1.2.2.2 &&
          (List.range twoN).any fun S => maskBit S q.2.2.1 &&
            (q.1.2.1 == min c.1.2.2 (R1 ||| c.2.2.1.getD S 0)) &&
            (List.range twoM).any fun Z =>
              satGetRls U m n c.2.2.2 S q.1.2.2.2 (c.1.2.1.length + Z) &&
              satGetCon U c.2.2.2 q.2.2.2 (c.1.2.1.length + Z))
      (encPair (encPair encSatCtx (encPair encUnary (encPair encUnary encUnary)))
        (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eTriple := encPair encUnary (encPair encUnary encUnary)
  let eIn := encPair (encPair encSatCtx eTriple) eTriple
  let e1 := encPair eIn encUnary
  let e2 := encPair e1 encUnary
  let e3 := encPair e2 encUnary
  have hZ : ComputableInPolyTime
      (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ) × ℕ =>
        let c := r.1.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        satGetRls U m n c.2.2.2 r.1.2 r.1.1.1.1.2.2.2 (c.1.2.1.length + r.2) &&
        satGetCon U c.2.2.2 r.1.1.1.2.2.2 (c.1.2.1.length + r.2))
      e3 encBool := by
    have hbase : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ) × ℕ => r.1.1.1)
        e3 eIn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)))
    have hid := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hSq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ) × ℕ => r.1.2)
        e3 encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hZq : ComputableInPolyTime
        (fun r : ((((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ) × ℕ => r.2)
        e3 encUnary := ComputableInPolyTime.snd _ _
    have hOZ := ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq) hZq
    exact ComputableInPolyTime.bool_and'
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hSq hvq hOZ)
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid hOZ)
  have hS : ComputableInPolyTime
      (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
        let c := r.1.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 r.1.1.2.2.1 && (r.1.1.1.2.1 == min c.1.2.2 (r.1.2 ||| c.2.2.1.getD r.2 0)) &&
        (List.range twoM).any fun Z =>
          satGetRls U m n c.2.2.2 r.2 r.1.1.1.2.2.2 (c.1.2.1.length + Z) &&
          satGetCon U c.2.2.2 r.1.1.2.2.2 (c.1.2.1.length + Z))
      e2 encBool := by
    have hbase : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => r.1.1) e2 eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have hRq := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase))
    have hjr := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hR1 : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => r.1.2) e2 encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hSq : ComputableInPolyTime
        (fun r : (((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => r.2) e2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hinvS := ComputableInPolyTime.listGetDWithInput (poly_ctxInvM.comp hcq) hSq
      0
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (poly_maskBit.comp (hSq.prod hjr))
        (ComputableInPolyTime.unary_beq hRq
            (poly_maskOrP.comp (((poly_ctxP.comp hcq).prod hR1).prod hinvS))))
      (ComputableInPolyTime.anyWith hZ ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_ctxTwoM.comp hcq)))
  have hR1 : ComputableInPolyTime
      (fun r : ((SatCtx × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := r.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        maskBit r.2 (c.2.1.1.getD r.1.2.2.1 0) &&
        satGetRls U m n c.2.2.2 r.2 r.1.1.2.2.1 r.1.1.2.2.2 &&
        (List.range twoN).any fun S => maskBit S r.1.2.2.1 &&
          (r.1.1.2.1 == min c.1.2.2 (r.2 ||| c.2.2.1.getD S 0)) &&
          (List.range twoM).any fun Z =>
            satGetRls U m n c.2.2.2 S r.1.1.2.2.2 (c.1.2.1.length + Z) &&
            satGetCon U c.2.2.2 r.1.2.2.2 (c.1.2.1.length + Z))
      e1 encBool := by
    have hbase := ComputableInPolyTime.fst eIn encUnary
    have hcq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hbase)))
    have hjr := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hbase))
    have hR1q := ComputableInPolyTime.snd eIn encUnary
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_ctxInv.comp hcq) hjr
      0
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (poly_maskBit.comp (hR1q.prod hinvJr))
        (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
          (poly_ctxSt.comp hcq) hR1q huq hvq))
      (ComputableInPolyTime.anyWith hS ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq)))
  have h1 := ComputableInPolyTime.fst (encPair encSatCtx eTriple) eTriple
  have h2 := ComputableInPolyTime.snd (encPair encSatCtx eTriple) eTriple
  have hcq := (ComputableInPolyTime.fst encSatCtx eTriple).comp h1
  have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd encSatCtx eTriple).comp h1))
  have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd encSatCtx eTriple).comp h1))
  have hic := (ComputableInPolyTime.fst _ _).comp h2
  have hid := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h2)
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic hvq)
      (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hid huq))
    (ComputableInPolyTime.anyWith hR1 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hcq)))).of_enc_eq
    fun q => by congr 1

theorem poly_satStepRls :
    ComputableInPolyTime
      (fun p : SatCtx × (ℕ × (ℕ × ℕ)) =>
        satStepRls p.1.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2.1 p.2.2.2)
      (encPair encSatCtx (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eTriple := encPair encUnary (encPair encUnary encUnary)
  let eIn := encPair encSatCtx eTriple
  have hc := ComputableInPolyTime.fst encSatCtx eTriple
  have hR : ComputableInPolyTime (fun p : SatCtx × (ℕ × (ℕ × ℕ)) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hu : ComputableInPolyTime (fun p : SatCtx × (ℕ × (ℕ × ℕ)) => p.2.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hv : ComputableInPolyTime (fun p : SatCtx × (ℕ × (ℕ × ℕ)) => p.2.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  -- Clause 1: roles_of_role
  have h1j : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let U := satU c.1.2.1.length m c.1.2.2
        (q.1.2.1 == c.2.1.2.getD q.2 0) && satGetRol U m c.2.2.2 q.2 q.1.2.2.1 q.1.2.2.2)
      (encPair eIn encUnary) encBool := by
    let eQ := encPair eIn encUnary
    have hcq := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eIn encUnary)
    have hRq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst eIn encUnary))
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hjq := ComputableInPolyTime.snd eIn encUnary
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hRq (ComputableInPolyTime.listGetDWithInput
        (poly_ctxSup.comp hcq) hjq 0))
      (poly_satGetRol (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxSt.comp hcq) hjq huq hvq)
  have h1 := ComputableInPolyTime.anyWith h1j ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxN.comp hc))
  -- Clause 2: roles_inv_named
  have h2R0 : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        (q.1.2.1 == c.2.2.1.getD q.2 0) && satGetRls U m n c.2.2.2 q.2 q.1.2.2.2 q.1.2.2.1)
      (encPair eIn encUnary) encBool := by
    have hcq := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eIn encUnary)
    have hRq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst eIn encUnary))
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hR0 := ComputableInPolyTime.snd eIn encUnary
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hRq (ComputableInPolyTime.listGetDWithInput
        (poly_ctxInvM.comp hcq) hR0 0))
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hR0 hvq huq)
  have h2 := ComputableInPolyTime.bool_and'
    (poly_satGetNam (poly_ctxU.comp hc) (poly_ctxSt.comp hc) hu)
    (ComputableInPolyTime.anyWith h2R0 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_ctxTwoN.comp hc)))
  -- Clause 3 & 4: roles_eq_l, roles_eq_r
  have h3u0 : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        satGetRls U m n c.2.2.2 q.1.2.1 q.2 q.1.2.2.2 && satGetEq U c.2.2.2 q.2 q.1.2.2.1)
      (encPair eIn encUnary) encBool := by
    have hcq := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eIn encUnary)
    have hRq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst eIn encUnary))
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hu0 := ComputableInPolyTime.snd eIn encUnary
    exact ComputableInPolyTime.bool_and'
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq hu0 hvq)
      (poly_satGetEq (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hu0 huq)
  have h3 := ComputableInPolyTime.anyWith h3u0 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxU.comp hc))
  have h4v0 : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        satGetRls U m n c.2.2.2 q.1.2.1 q.1.2.2.1 q.2 && satGetEq U c.2.2.2 q.2 q.1.2.2.2)
      (encPair eIn encUnary) encBool := by
    have hcq := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst eIn encUnary)
    have hRq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst eIn encUnary))
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst eIn encUnary)))
    have hv0 := ComputableInPolyTime.snd eIn encUnary
    exact ComputableInPolyTime.bool_and'
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq huq hv0)
      (poly_satGetEq (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hv0 hvq)
  have h4 := ComputableInPolyTime.anyWith h4v0 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (poly_ctxU.comp hc))
  -- Clause 5: axioms (exL, func)
  have hexLY : ComputableInPolyTime
      (fun q : ((SatCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let U := satU c.1.2.1.length m c.1.2.2
        (q.1.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (q.2 ||| min c.1.2.2 (2 ^ q.1.2))) &&
        satGetRls U m n c.2.2.2 q.1.1.2.1 q.1.1.2.2.1 (c.1.2.1.length + q.2))
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hcu := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst (encPair
        eIn encUnary) encUnary)
    have hcq := (ComputableInPolyTime.fst _ _).comp hcu
    have hRq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hcu))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hcu))
    have hid := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst (encPair
        eIn encUnary) encUnary)
    have hYq := ComputableInPolyTime.snd (encPair eIn encUnary) encUnary
    have hpow := poly_maskTwoPowP.comp ((poly_ctxP.comp hcq).prod hid)
    have hor := poly_maskOrP.comp (((poly_ctxP.comp hcq).prod hYq).prod hpow)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hvq (ComputableInPolyTime.unary_add'
          (poly_ctxKO.comp hcq) hor))
      (poly_satGetRls (poly_ctxU.comp hcq) (poly_ctxM.comp hcq) (poly_ctxN.comp hcq)
        (poly_ctxSt.comp hcq) hRq huq (ComputableInPolyTime.unary_add' (poly_ctxKO.comp hcq) hYq))
  have haxBody : ComputableInPolyTime
      (fun q : (SatCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.1.concepts.length; let n := c.1.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let twoN := satTwoN n c.1.2.2
        let U := satU c.1.2.1.length m c.1.2.2
        match q.2 with
        | .exL r cf d =>
          match c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? cf, c.1.1.1.concepts.idxOf? d with
          | some jr, some ic, some id =>
            decide (c.1.2.1.length ≤ q.1.2.2.2) && satGetCon U c.2.2.2 ic q.1.2.2.1 &&
            maskBit q.1.2.1 (c.2.1.1.getD jr 0) &&
            (List.range twoM).any fun Y =>
              (q.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (Y ||| min c.1.2.2 (2 ^ id))) &&
              satGetRls U m n c.2.2.2 q.1.2.1 q.1.2.2.1 (c.1.2.1.length + Y)
          | _, _, _ => false
        | .func cf r d =>
          match c.1.1.1.concepts.idxOf? cf, c.1.1.1.roles.idxOf? r, c.1.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            let invJr := c.2.1.1.getD jr 0
            (decide (c.1.2.1.length ≤ q.1.2.2.2) && satGetCon U c.2.2.2 ic q.1.2.2.1 &&
              (List.range twoN).any fun R1 => maskBit R1 jr &&
                (List.range twoN).any fun R2 => maskBit R2 jr &&
                  (q.1.2.1 == min c.1.2.2 (R1 ||| R2)) &&
                  (List.range twoM).any fun Y =>
                    satGetRls U m n c.2.2.2 R1 q.1.2.2.1 (c.1.2.1.length + Y) &&
                    satGetCon U c.2.2.2 id (c.1.2.1.length + Y) &&
                    (List.range twoM).any fun Z =>
                      (q.1.2.2.2 == c.1.2.1.length + min c.1.2.2 (Y ||| Z)) &&
                      satGetRls U m n c.2.2.2 R2 q.1.2.2.1 (c.1.2.1.length + Z) &&
                      satGetCon U c.2.2.2 id (c.1.2.1.length + Z)) ||
            (satGetCon U c.2.2.2 ic q.1.2.2.2 && satGetCon U c.2.2.2 id q.1.2.2.1 &&
              (List.range twoN).any fun R1 => maskBit R1 invJr &&
                satGetRls U m n c.2.2.2 R1 q.1.2.2.1 q.1.2.2.2 &&
                (List.range twoN).any fun S => maskBit S jr &&
                  (q.1.2.1 == min c.1.2.2 (R1 ||| c.2.2.1.getD S 0)) &&
                  (List.range twoM).any fun Z =>
                    satGetRls U m n c.2.2.2 S q.1.2.2.2 (c.1.2.1.length + Z) &&
                    satGetCon U c.2.2.2 id (c.1.2.1.length + Z))
          | _, _, _ => false
        | _ => false)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq := (ComputableInPolyTime.fst _ _).comp hcu
    have hRq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have huq := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hcu))
    have hvq := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hcu))
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have htag := poly_axTag.comp hax
    have hcon := poly_alchoiq_concepts.comp (poly_ctxT.comp hcq)
    have hrol := poly_alchoiq_roles.comp (poly_ctxT.comp hcq)
    have hor1 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg1.comp hax))
    have hoc2 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg2.comp hax))
    have hoc3 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg3.comp hax))
    have hoc1 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg1.comp hax))
    have hor2 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg2.comp hax))
    have hjr1 := ComputableInPolyTime.optionGetDWithInput hor1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hic2 := ComputableInPolyTime.optionGetDWithInput hoc2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hid3 := ComputableInPolyTime.optionGetDWithInput hoc3
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hic1 := ComputableInPolyTime.optionGetDWithInput hoc1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjr2 := ComputableInPolyTime.optionGetDWithInput hor2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hExLB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut := encUnary) 2))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hor1)
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hoc2)
            (ComputableInPolyTime.optionIsSome hoc3))))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (poly_unary_le' (poly_ctxKO.comp hcq) hvq)
            (poly_satGetCon (poly_ctxU.comp hcq) (poly_ctxSt.comp hcq) hic2 huq))
          (poly_maskBit.comp (hRq.prod (ComputableInPolyTime.listGetDWithInput
            (poly_ctxInv.comp hcq) hjr1 0))))
        (ComputableInPolyTime.anyWith hexLY (hcu.prod hid3)
          (ComputableInPolyTime.range.comp (poly_ctxTwoM.comp hcq))))
    have hFuncB := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const (encOut := encUnary) 3))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hoc1)
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hor2)
            (ComputableInPolyTime.optionIsSome hoc3))))
      (ComputableInPolyTime.bool_or'
        (poly_satStepRls_merge.comp (hcu.prod (hic1.prod (hjr2.prod hid3))))
        (poly_satStepRls_pull.comp (hcu.prod (hic1.prod (hjr2.prod hid3)))))
    exact (ComputableInPolyTime.bool_or' hExLB hFuncB).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨ctx, R, u, v⟩, ax⟩
      simp only [Function.comp_apply]
      cases ax with
      | exL r cf d =>
        simp only [axTag_eq3, axArg1_eq3, axArg2_eq3, axArg3_eq2, beq_self_eq_true, Bool.true_and,
          show (2 == 3) = false from rfl, Bool.false_and, Bool.or_false]
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | func cf r d =>
        simp only [axTag_eq4, axArg1_eq4, axArg2_eq4, axArg3_eq3, beq_self_eq_true, Bool.true_and,
          show (3 == 2) = false from rfl, Bool.false_and, Bool.false_or]
        cases ctx.1.1.1.concepts.idxOf? cf <;>
        cases ctx.1.1.1.roles.idxOf? r <;>
        cases ctx.1.1.1.concepts.idxOf? d <;> rfl
      | _ => rfl
  have h5 := ComputableInPolyTime.anyWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_ctxT.comp hc))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3) h4) h5

/-! ### Poly-Time `satStepB` and `satClosureB` -/

theorem poly_satStepB :
    ComputableInPolyTime
      (fun c : SatCtx =>
        satStepB c.1.1.1 c.1.1.2 c.1.2.1 c.1.2.2 c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2)
      encSatCtx encBits := by
  let eC := encSatCtx
  let toBits := (bits_encList_polyTime encBool).2
  have hU := poly_ctxU
  have hUU := ComputableInPolyTime.unary_mul' hU hU
  -- Block 0: bot
  have hb0 : ComputableInPolyTime
      (fun c : SatCtx => [satStepBot c.1.1.1 c.1.2.1 c.1.2.2 c.2.2.2]) eC encBits :=
    toBits.comp ((ComputableInPolyTime.cons encBool).comp (poly_satStepBot.prod
      (ComputableInPolyTime.const (encOut := encList encBool) [])))
  -- Block 1: act
  have hb1 : ComputableInPolyTime
      (fun c : SatCtx =>
        (List.range (satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2)).map
          (satStepAct c.1.1.1 c.1.2.1 c.1.2.2 c.2.2.2)) eC encBits :=
    toBits.comp (ComputableInPolyTime.mapWith poly_satStepAct ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hU))
  -- Block 2: nam
  have hb2 : ComputableInPolyTime
      (fun c : SatCtx =>
        (List.range (satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2)).map
          (satStepNam c.1.1.1 c.1.2.1 c.1.2.2 c.2.1.1 c.2.2.2)) eC encBits :=
    toBits.comp (ComputableInPolyTime.mapWith poly_satStepNam ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hU))
  -- Block 3: eq
  have heqBody : ComputableInPolyTime
      (fun q : SatCtx × ℕ =>
        let U := satU q.1.1.2.1.length q.1.1.1.1.concepts.length q.1.1.2.2
        satStepEq q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.2.2 (q.2 / U) (q.2 % U))
      (encPair eC encUnary) encBool := by
    have hcq := ComputableInPolyTime.fst eC encUnary
    have hq := ComputableInPolyTime.snd eC encUnary
    have hUq := hU.comp hcq
    exact poly_satStepEq.comp
      (hcq.prod ((ComputableInPolyTime.unary_div' hq hUq).prod
        (ComputableInPolyTime.unary_mod' hq hUq)))
  have hb3 : ComputableInPolyTime
      (fun c : SatCtx =>
        let U := satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2
        (List.range (U * U)).map fun q =>
          satStepEq c.1.1.1 c.1.2.1 c.1.2.2 c.2.1.1 c.2.2.2 (q / U) (q % U)) eC encBits :=
    toBits.comp (ComputableInPolyTime.mapWith heqBody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hUU))
  -- Block 4: con
  have hconBody : ComputableInPolyTime
      (fun q : SatCtx × ℕ =>
        let U := satU q.1.1.2.1.length q.1.1.1.1.concepts.length q.1.1.2.2
        satStepCon q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.2.2
          (q.2 / U) (q.2 % U))
      (encPair eC encUnary) encBool := by
    have hcq := ComputableInPolyTime.fst eC encUnary
    have hq := ComputableInPolyTime.snd eC encUnary
    have hUq := hU.comp hcq
    exact poly_satStepCon.comp
      (hcq.prod ((ComputableInPolyTime.unary_div' hq hUq).prod
        (ComputableInPolyTime.unary_mod' hq hUq)))
  have hb4 : ComputableInPolyTime
      (fun c : SatCtx =>
        let U := satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2
        (List.range (c.1.1.1.concepts.length * U)).map fun q =>
          satStepCon c.1.1.1 c.1.1.2 c.1.2.1 c.1.2.2 c.2.1.1 c.2.2.2 (q / U) (q % U)) eC encBits :=
    toBits.comp (ComputableInPolyTime.mapWith hconBody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul' poly_ctxM hU)))
  -- Block 5: rol
  have hrolBody : ComputableInPolyTime
      (fun q : SatCtx × ℕ =>
        let U := satU q.1.1.2.1.length q.1.1.1.1.concepts.length q.1.1.2.2
        satStepRol q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.2.2
          (q.2 / (U * U)) ((q.2 % (U * U)) / U) (q.2 % U))
      (encPair eC encUnary) encBool := by
    have hcq := ComputableInPolyTime.fst eC encUnary
    have hq := ComputableInPolyTime.snd eC encUnary
    have hUq := hU.comp hcq
    have hUUq := hUU.comp hcq
    exact poly_satStepRol.comp
      (hcq.prod ((ComputableInPolyTime.unary_div' hq hUUq).prod
        ((ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_mod' hq hUUq) hUq).prod
          (ComputableInPolyTime.unary_mod' hq hUq))))
  have hb5 : ComputableInPolyTime
      (fun c : SatCtx =>
        let U := satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2
        (List.range (c.1.1.1.roles.length * U * U)).map fun q =>
          satStepRol c.1.1.1 c.1.1.2 c.1.2.1 c.1.2.2 c.2.2.2
            (q / (U * U)) ((q % (U * U)) / U) (q % U)) eC encBits :=
    toBits.comp (ComputableInPolyTime.mapWith hrolBody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' poly_ctxN hU) hU)))
  -- Block 6: rls
  have hrlsBody : ComputableInPolyTime
      (fun q : SatCtx × ℕ =>
        let U := satU q.1.1.2.1.length q.1.1.1.1.concepts.length q.1.1.2.2
        satStepRls q.1.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2
          (q.2 / (U * U)) ((q.2 % (U * U)) / U) (q.2 % U))
      (encPair eC encUnary) encBool := by
    have hcq := ComputableInPolyTime.fst eC encUnary
    have hq := ComputableInPolyTime.snd eC encUnary
    have hUq := hU.comp hcq
    have hUUq := hUU.comp hcq
    exact poly_satStepRls.comp
      (hcq.prod ((ComputableInPolyTime.unary_div' hq hUUq).prod
        ((ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_mod' hq hUUq) hUq).prod
          (ComputableInPolyTime.unary_mod' hq hUq))))
  have hb6 : ComputableInPolyTime
      (fun c : SatCtx =>
        let U := satU c.1.2.1.length c.1.1.1.concepts.length c.1.2.2
        let twoN := satTwoN c.1.1.1.roles.length c.1.2.2
        (List.range (twoN * U * U)).map fun q =>
          satStepRls c.1.1.1 c.1.2.1 c.1.2.2 c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
            (q / (U * U)) ((q % (U * U)) / U) (q % U)) eC encBits :=
    toBits.comp (ComputableInPolyTime.mapWith hrlsBody ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' poly_ctxTwoN hU) hU)))
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend
            (ComputableInPolyTime.bitsAppend hb0 hb1) hb2) hb3) hb4) hb5) hb6)

theorem poly_satClosureB :
    ComputableInPolyTime
      (fun p : (HornALCHOIQTBox × State) × (List ℕ × ℕ) =>
        satClosureB p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encHornALCHOIQTBox encState) (encPair (encList encNat) encUnary))
      encBits := by
  let eIn := encPair (encPair encHornALCHOIQTBox encState) (encPair (encList encNat) encUnary)
  let ePar := encPair
      eIn (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary))
  have hT : ComputableInPolyTime (fun p : (HornALCHOIQTBox × State) × (List ℕ × ℕ) => p.1.1)
      eIn encHornALCHOIQTBox := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hO : ComputableInPolyTime (fun p : (HornALCHOIQTBox × State) × (List ℕ × ℕ) => p.2.1)
      eIn (encList encNat) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hP : ComputableInPolyTime (fun p : (HornALCHOIQTBox × State) × (List ℕ × ℕ) => p.2.2)
      eIn encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hInv := poly_satInvTbl.comp hT
  have hSup := poly_satSupTbl.comp (hT.prod hP)
  have hInvM := poly_satInvMaskTbl.comp (hT.prod hP)
  have hpar := ComputableInPolyTime.id'.prod ((hInv.prod hSup).prod hInvM)
  have hm := (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_concepts.comp hT)
  have hn := (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_roles.comp hT)
  have hkO := (ComputableInPolyTime.length_list encNat).comp hO
  have htwoM := poly_maskTwoPowP.comp (hP.prod hm)
  have htwoN := poly_maskTwoPowP.comp (hP.prod hn)
  have hU := ComputableInPolyTime.unary_add' hkO htwoM
  have hV : ComputableInPolyTime
      (fun p : (HornALCHOIQTBox × State) × (List ℕ × ℕ) =>
        satTotalBits p.2.1.length p.1.1.concepts.length p.1.1.roles.length p.2.2) eIn encUnary :=
    ComputableInPolyTime.unary_add' (poly_satOffRls hU hm hn)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' htwoN hU) hU)
  have hpack : ComputableInPolyTime
      (fun q : (((HornALCHOIQTBox × State) × (List ℕ × ℕ)) ×
          ((List ℕ × List ℕ) × List ℕ)) × List Bool =>
        (q.1.1, (q.1.2.1, (q.1.2.2, q.2))))
      (encPair ePar encBits) encSatCtx := by
    let eQ := encPair ePar encBits
    have hp := ComputableInPolyTime.fst ePar encBits
    have hst := ComputableInPolyTime.snd ePar encBits
    exact ((ComputableInPolyTime.fst _ _).comp hp).prod
      (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)).prod
        (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)).prod hst))
  have hstep := poly_satStepB.comp hpack
  exact (poly_boolFixpoint hpar hV hstep).of_enc_eq fun p => by congr 1

end Papers.arxiv_2203_09361
