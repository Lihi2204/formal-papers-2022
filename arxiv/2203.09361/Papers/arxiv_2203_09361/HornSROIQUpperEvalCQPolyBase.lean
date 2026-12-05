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

public import Papers.arxiv_2203_09361.HornSROIQUpperEvalCQBase
public import Papers.arxiv_2203_09361.HornSROIQUpperAutChain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Computability Base for `evalCQB` (`checkSteinerWitnessB`)

Proves `ComputableInPolyTime` for `termGroundValB`, `cqTerms`, `steinerAncIterB`, `atomRoleNFAB`,
`edgeUpAtomB`, `edgeDnAtomB`, `checkSteinerWitnessB`, `evalCQB`, and `evalUCQB` in the unary
padding parameter `P` and the precomputed saturation/automaton context `EvalCQCtx`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Helper Poly-Time Lemmas (`termGroundValB`, `cqTerms`, `steinerAncIterB`, `atomRoleNFAB`) -/

private theorem poly_optUnary_beq {γ : Type} {e : γ ↪ List Bool} {f g : γ → Option ℕ}
    (hf : ComputableInPolyTime f e (encOption encUnary))
    (hg : ComputableInPolyTime g e (encOption encUnary)) :
    ComputableInPolyTime (fun x => f x == g x) e encBool := by
  have h1 := ComputableInPolyTime.optionIsSome hf
  have h2 := ComputableInPolyTime.optionIsSome hg
  have hv1 := ComputableInPolyTime.optionGetDWithInput hf (ComputableInPolyTime.const 0)
  have hv2 := ComputableInPolyTime.optionGetDWithInput hg (ComputableInPolyTime.const 0)
  refine (ComputableInPolyTime.ite h1
    (ComputableInPolyTime.bool_and' h2 (ComputableInPolyTime.unary_beq hv1 hv2))
    (poly_bool_not' h2)).of_enc_eq fun x => ?_
  congr 1
  rcases Option.eq_none_or_eq_some (f x) with hfx | ⟨a, hfx⟩ <;>
  rcases Option.eq_none_or_eq_some (g x) with hgx | ⟨b, hgx⟩ <;>
    simp [hfx, hgx]

theorem poly_termGroundValB :
    ComputableInPolyTime
      (fun p : (CQ × List (ℕ × ℕ)) × Term => termGroundValB p.1.1 p.1.2 p.2)
      (encPair (encPair encCQ (encList (encPair encNat encNat))) encTerm) (encOption encNat) := by
  let eIn := encPair (encPair encCQ (encList (encPair encNat encNat))) encTerm
  have hcq : ComputableInPolyTime (fun p : (CQ × List (ℕ × ℕ)) × Term => p.1.1) eIn encCQ :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have henv : ComputableInPolyTime (fun p : (CQ × List (ℕ × ℕ)) × Term => p.1.2)
      eIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime (fun p : (CQ × List (ℕ × ℕ)) × Term => p.2) eIn encTerm :=
    ComputableInPolyTime.snd _ _
  have hisC := poly_termIsConst.comp ht
  have hpay := poly_termPayload.comp ht
  have hex := poly_list_contains (poly_cq_exVars.comp hcq) hpay
  have hval := poly_envLookup.comp (henv.prod hpay)
  have hvarBranch := ComputableInPolyTime.ite hex
    (ComputableInPolyTime.const (encIn := eIn) (encOut := encOption encNat) none)
    ((ComputableInPolyTime.optionSome encNat).comp hval)
  refine (ComputableInPolyTime.ite hisC
    ((ComputableInPolyTime.optionSome encNat).comp hpay) hvarBranch).of_enc_eq fun p => ?_
  congr 1
  rcases p with ⟨⟨cq, env⟩, t⟩
  cases t <;> simp [termGroundValB_eq1, termGroundValB_eq2, termIsConst_eq1, termIsConst_eq2,
    termPayload_eq1, termPayload_eq2]

theorem poly_cqAtomTerms :
    ComputableInPolyTime CQAtom.terms encCQAtom (encList encTerm) := by
  have htag := poly_cqAtomTag
  have ht1 := poly_cqAtomTerm1
  have ht2 := poly_cqAtomTerm2
  have hnil := ComputableInPolyTime.const (encIn := encCQAtom) (encOut := encList encTerm) []
  have h1 := (ComputableInPolyTime.cons encTerm).comp (ht1.prod hnil)
  have h2 := (ComputableInPolyTime.cons encTerm).comp
    (ht1.prod ((ComputableInPolyTime.cons encTerm).comp (ht2.prod hnil)))
  have hisRole := ComputableInPolyTime.unary_beq htag
    (ComputableInPolyTime.const (encIn := encCQAtom) (encOut := encUnary) 3)
  refine (ComputableInPolyTime.ite hisRole h2 h1).of_enc_eq fun a => ?_
  congr 1
  cases a <;> simp [CQAtom.terms_eq1, CQAtom.terms_eq2, CQAtom.terms_eq3, CQAtom.terms_eq4,
    cqAtomTag_eq1, cqAtomTag_eq2, cqAtomTag_eq3, cqAtomTag_eq4, cqAtomTerm1_eq1, cqAtomTerm1_eq2,
    cqAtomTerm1_eq3, cqAtomTerm1_eq4,
    cqAtomTerm2_eq4]

theorem poly_cqTerms : ComputableInPolyTime cqTerms encCQ (encList encTerm) := by
  rw [show cqTerms = fun cq => (cq.atoms.map CQAtom.terms).flatten from funext cqTerms_def]
  exact (ComputableInPolyTime.flatten encTerm).comp
    ((ComputableInPolyTime.map poly_cqAtomTerms).comp poly_cq_atoms)

theorem poly_steinerAncIterB :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        steinerAncIterB p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary))
      encBool := by
  let eIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary)
  have hP : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hI : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hK : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        let p := q.1.1
        let cur := q.1.2
        if cur == p.2.1 then p.2.1
        else
          let pv := vecGet p.1.1.1 (p.1.1.2 + 1) p.1.2 cur
          if pv == 0 then cur else pv - 1)
      (encPair (encPair eIn encUnary) encUnary) encUnary := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hp : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1) eQ eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcur : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hPq := hP.comp hp
    have hNq := hN.comp hp
    have hParq : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.2) eQ encUnary :=
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp hp
    have hIq := hI.comp hp
    have hN1 := ComputableInPolyTime.unary_add' hNq (ComputableInPolyTime.const 1)
    have hpv := poly_vecGet.comp (((hPq.prod hN1).prod hParq).prod hcur)
    have hsub := ComputableInPolyTime.unary_sub' hpv (ComputableInPolyTime.const 1)
    have helse := ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq hpv (ComputableInPolyTime.const 0)) hcur hsub
    exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hcur hIq) hIq helse
  have hbound : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => max p.2.2 (max p.2.1 (p.1.1.2 + 1))) eIn encUnary :=
    ComputableInPolyTime.unary_max' hK
      (ComputableInPolyTime.unary_max' hI
        (ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1)))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := eIn) (encA := encUnary) (encB := encUnary)
    (par := id) (list := fun p => List.range p.1.1.2) (init := fun p => p.2.2)
    (step := fun p cur _ =>
      if cur == p.2.1 then p.2.1
      else
        let pv := vecGet p.1.1.1 (p.1.1.2 + 1) p.1.2 cur
        if pv == 0 then cur else pv - 1)
    ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hN) hK hstep
    (invariant := fun p _ cur => cur ≤ max p.2.2 (max p.2.1 (p.1.1.2 + 1)))
    (fun _ => le_max_left _ _)
    (fun p _ cur _ _ hcur => by
      dsimp only
      split_ifs
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact hcur
      · have hlt : vecGet p.1.1.1 (p.1.1.2 + 1) p.1.2 cur < p.1.1.2 + 1 :=
          vecGet_lt (Nat.succ_pos _)
        have : vecGet p.1.1.1 (p.1.1.2 + 1) p.1.2 cur - 1 ≤ p.1.1.2 + 1 := by omega
        exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _)))
    (size := fun p => max p.2.2 (max p.2.1 (p.1.1.2 + 1)))
    hbound.polyBounded
    (fun _ _ _ _ hacc => by simp only [encUnary_apply, List.length_replicate]; exact hacc)
  exact (ComputableInPolyTime.unary_beq hfold.1 hI).of_enc_eq fun _ => rfl

theorem poly_atomRoleNFAB :
    ComputableInPolyTime
      (fun p : (HornSROIQTBox × List RoleNFA) × CQAtom => atomRoleNFAB p.1.1 p.1.2 p.2)
      (encPair (encPair encHornSROIQTBox (encList encRoleNFA)) encCQAtom) encRoleNFA := by
  let eIn := encPair (encPair encHornSROIQTBox (encList encRoleNFA)) encCQAtom
  have hT : ComputableInPolyTime (fun p : (HornSROIQTBox × List RoleNFA) × CQAtom => p.1.1)
      eIn encHornSROIQTBox :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have htbl : ComputableInPolyTime (fun p : (HornSROIQTBox × List RoleNFA) × CQAtom => p.1.2)
      eIn (encList encRoleNFA) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : (HornSROIQTBox × List RoleNFA) × CQAtom => p.2)
      eIn encCQAtom := ComputableInPolyTime.snd _ _
  have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp hT)
  have htag := poly_cqAtomTag.comp ha
  have hr := poly_cqAtomPred.comp ha
  have hisRole := ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 3)
  have hmem := poly_list_contains hroles hr
  have hlkp := poly_lookupNFA.comp ((hroles.prod htbl).prod hr)
  have hdef := ComputableInPolyTime.const (encIn := eIn) (encOut := encRoleNFA) (singleRoleNFA 0)
  refine (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and' hisRole hmem)
    hlkp hdef).of_enc_eq fun p => ?_
  congr 1
  rcases p with ⟨⟨T, tbl⟩, a⟩
  cases a <;> simp [atomRoleNFAB_eq1, atomRoleNFAB_eq2, cqAtomTag_eq1, cqAtomTag_eq2, cqAtomTag_eq3,
    cqAtomTag_eq4, cqAtomPred_eq1, cqAtomPred_eq2, cqAtomPred_eq3, cqAtomPred_eq4]

private theorem poly_edgeUpAtomB :
    ComputableInPolyTime
      (fun p : ((((HornSROIQTBox × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × List Term) ×
          (CQAtom × ℕ) =>
        edgeUpAtomB p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2.1.1 p.1.1.2.1.2 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2.1 p.2.2)
      (encPair
        (encPair
          (encPair
            (encPair (encPair encHornSROIQTBox encUnary) (encPair encUnary encUnary))
            (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
          (encList encTerm))
        (encPair encCQAtom encUnary))
      encBool := by
  let eL := encPair
    (encPair (encPair encHornSROIQTBox encUnary) (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hT := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hP := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hN := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hPar := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hTC := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hH1 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hI := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hJ := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hTerms := (ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary))
  have hA := (ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd (encPair eL (encList encTerm)) (encPair encCQAtom encUnary))
  have hK := (ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd (encPair eL (encList encTerm)) (encPair encCQAtom encUnary))
  have hisRole := ComputableInPolyTime.unary_beq (poly_cqAtomTag.comp hA)
    (ComputableInPolyTime.const 3)
  have hmem := poly_list_contains (poly_alchoiq_roles.comp (poly_sroiq_base.comp hT))
    (poly_cqAtomPred.comp hA)
  have ht1Idx := ComputableInPolyTime.optionGetDWithInput
    ((poly_list_idxOf? encTerm).comp (hTerms.prod (poly_cqAtomTerm1.comp hA)))
    (ComputableInPolyTime.const 0)
  have hnd1 := poly_vecGet.comp (((hP.prod hN).prod hTC).prod ht1Idx)
  have hh1k := poly_vecGet.comp (((hP.prod hN).prod hH1).prod hK)
  have hanc1 := poly_steinerAncIterB.comp (((hP.prod hN).prod hPar).prod (hI.prod hnd1))
  have hanc2 := poly_steinerAncIterB.comp (((hP.prod hN).prod hPar).prod (hh1k.prod hJ))
  have hbody := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hmem hanc1) hanc2
  refine (ComputableInPolyTime.bool_and' hisRole hbody).of_enc_eq fun p => ?_
  congr 1
  rcases p with ⟨⟨⟨⟨⟨T, P⟩, ⟨N, parCode⟩⟩, ⟨⟨termCode, h1Code⟩, ⟨i, j⟩⟩⟩, terms⟩, ⟨a, k⟩⟩
  cases a <;> simp [edgeUpAtomB_eq1, edgeUpAtomB_eq2, cqAtomTag_eq1, cqAtomTag_eq2, cqAtomTag_eq3,
    cqAtomTag_eq4, cqAtomPred_eq1, cqAtomPred_eq2, cqAtomPred_eq3, cqAtomPred_eq4, cqAtomTerm1_eq1,
    cqAtomTerm1_eq2, cqAtomTerm1_eq3, cqAtomTerm1_eq4]

private theorem poly_edgeDnAtomB :
    ComputableInPolyTime
      (fun p : ((((HornSROIQTBox × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × List Term) ×
          (CQAtom × ℕ) =>
        edgeDnAtomB p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2.1.1 p.1.1.2.1.2 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2.1 p.2.2)
      (encPair
        (encPair
          (encPair
            (encPair (encPair encHornSROIQTBox encUnary) (encPair encUnary encUnary))
            (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
          (encList encTerm))
        (encPair encCQAtom encUnary))
      encBool := by
  let eL := encPair
    (encPair (encPair encHornSROIQTBox encUnary) (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hT := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hP := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hN := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hPar := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hTC := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hH2 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hI := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hJ := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary)))))
  have hTerms := (ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst (encPair eL (encList encTerm)) (encPair encCQAtom encUnary))
  have hA := (ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd (encPair eL (encList encTerm)) (encPair encCQAtom encUnary))
  have hK := (ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd (encPair eL (encList encTerm)) (encPair encCQAtom encUnary))
  have hisRole := ComputableInPolyTime.unary_beq (poly_cqAtomTag.comp hA)
    (ComputableInPolyTime.const 3)
  have hmem := poly_list_contains (poly_alchoiq_roles.comp (poly_sroiq_base.comp hT))
    (poly_cqAtomPred.comp hA)
  have ht2Idx := ComputableInPolyTime.optionGetDWithInput
    ((poly_list_idxOf? encTerm).comp (hTerms.prod (poly_cqAtomTerm2.comp hA)))
    (ComputableInPolyTime.const 0)
  have hnd2 := poly_vecGet.comp (((hP.prod hN).prod hTC).prod ht2Idx)
  have hh2k := poly_vecGet.comp (((hP.prod hN).prod hH2).prod hK)
  have hanc1 := poly_steinerAncIterB.comp (((hP.prod hN).prod hPar).prod (hI.prod hnd2))
  have hanc2 := poly_steinerAncIterB.comp (((hP.prod hN).prod hPar).prod (hh2k.prod hJ))
  have hbody := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hmem hanc1) hanc2
  refine (ComputableInPolyTime.bool_and' hisRole hbody).of_enc_eq fun p => ?_
  congr 1
  rcases p with ⟨⟨⟨⟨⟨T, P⟩, ⟨N, parCode⟩⟩, ⟨⟨termCode, h2Code⟩, ⟨i, j⟩⟩⟩, terms⟩, ⟨a, k⟩⟩
  cases a <;> simp [edgeDnAtomB_eq1, edgeDnAtomB_eq2, cqAtomTag_eq1, cqAtomTag_eq2, cqAtomTag_eq3,
    cqAtomTag_eq4, cqAtomPred_eq1, cqAtomPred_eq2, cqAtomPred_eq3, cqAtomPred_eq4, cqAtomTerm2_eq1,
    cqAtomTerm2_eq2, cqAtomTerm2_eq3, cqAtomTerm2_eq4]

/-! ### Context Types `EvalCQCtx` and `WitnessCheckCtx` -/

/-- Precomputed saturation and automaton context for `evalCQB` and `evalUCQB`:
`(((T, T'), (nfaTbl, s)), ((OList, P), (invTbl, (st, (roots, reach)))))`. -/
abbrev EvalCQCtx :=
  ((HornSROIQTBox × HornALCHOIQTBox) × (List RoleNFA × State)) ×
  ((List ℕ × ℕ) × (List ℕ × (List Bool × (List ℕ × List Bool))))

/-- Polynomial-time encoding of `EvalCQCtx`. -/
@[expose] def encEvalCQCtx : EvalCQCtx ↪ List Bool :=
  encPair
    (encPair (encPair encHornSROIQTBox encHornALCHOIQTBox) (encPair (encList encRoleNFA) encState))
    (encPair (encPair (encList encNat) encUnary)
      (encPair (encList encUnary) (encPair encBits (encPair (encList encUnary) encBits))))

/-- Precomputed per-atom NFA list, Markov-state count, and 4 reachability tables. -/
abbrev PrecompTables :=
  (List RoleNFA × ℕ) ×
    ((List (List Bool) × List (List Bool)) × (List (List Bool) × List (List Bool)))

/-- Polynomial-time encoding of `PrecompTables`. -/
@[expose] def encPrecompTables : PrecompTables ↪ List Bool :=
  encPair (encPair (encList encRoleNFA) encUnary)
    (encPair (encPair (encList encBits) (encList encBits))
      (encPair (encList encBits) (encList encBits)))

/-- Tuple of integer codes identifying a candidate Steiner-forest CQ witness. -/
abbrev WitnessCodes :=
  (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))

/-- Polynomial-time encoding of `WitnessCodes`. -/
@[expose] def encWitnessCodes : WitnessCodes ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary)))

/-- Combined input tuple for polynomial-time verification of a Steiner-forest CQ witness. -/
abbrev WitnessCheckCtx :=
  ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × WitnessCodes

/-- Polynomial-time encoding of `WitnessCheckCtx`. -/
@[expose] def encWitnessCheckCtx : WitnessCheckCtx ↪ List Bool :=
  encPair
    (encPair (encPair encEvalCQCtx (encPair encCQ (encList (encPair encNat encNat))))
      encPrecompTables)
    encWitnessCodes

theorem poly_ecT : ComputableInPolyTime (fun x : EvalCQCtx => x.1.1.1)
    encEvalCQCtx encHornSROIQTBox :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))
theorem poly_ecT' : ComputableInPolyTime (fun x : EvalCQCtx => x.1.1.2)
    encEvalCQCtx encHornALCHOIQTBox :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))
theorem poly_ecNfaTbl : ComputableInPolyTime (fun x : EvalCQCtx => x.1.2.1)
    encEvalCQCtx (encList encRoleNFA) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))
private theorem poly_ecS : ComputableInPolyTime (fun x : EvalCQCtx => x.1.2.2)
    encEvalCQCtx encState :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))
theorem poly_ecO : ComputableInPolyTime (fun x : EvalCQCtx => x.2.1.1)
    encEvalCQCtx (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))
theorem poly_ecP : ComputableInPolyTime (fun x : EvalCQCtx => x.2.1.2)
    encEvalCQCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))
private theorem poly_ecInv : ComputableInPolyTime (fun x : EvalCQCtx => x.2.2.1)
    encEvalCQCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))
theorem poly_ecSt : ComputableInPolyTime (fun x : EvalCQCtx => x.2.2.2.1)
    encEvalCQCtx encBits :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_ecRoots : ComputableInPolyTime (fun x : EvalCQCtx => x.2.2.2.2.1)
    encEvalCQCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))
theorem poly_ecReach : ComputableInPolyTime (fun x : EvalCQCtx => x.2.2.2.2.2)
    encEvalCQCtx encBits :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))

theorem poly_ecAutCtx :
    ComputableInPolyTime
      (fun x : EvalCQCtx =>
        ((x.1.1.2, (x.2.1.1.length, x.2.1.2)), (x.2.2.1, (x.2.2.2.1, x.2.2.2.2.1))))
      encEvalCQCtx encAutCtx :=
  (poly_ecT'.prod (((ComputableInPolyTime.length_list encNat).comp poly_ecO).prod poly_ecP)).prod
    (poly_ecInv.prod (poly_ecSt.prod poly_ecRoots))

private theorem poly_wcCtx : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.1.1)
    encWitnessCheckCtx encEvalCQCtx :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))
private theorem poly_wcCQ : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.1.2.1)
    encWitnessCheckCtx encCQ :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_wcEnv : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.1.2.2)
    encWitnessCheckCtx (encList (encPair encNat encNat)) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_wcNFAs : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.2.1.1)
    encWitnessCheckCtx (encList encRoleNFA) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_wcMaxQ : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.2.1.2)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
private theorem poly_wcDLs : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.2.2.1.1)
    encWitnessCheckCtx (encList encBits) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))))
private theorem poly_wcS2Rs : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.2.2.1.2)
    encWitnessCheckCtx (encList encBits) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))))
private theorem poly_wcR2Ss : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.2.2.2.1)
    encWitnessCheckCtx (encList encBits) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))))
private theorem poly_wcR2Rs : ComputableInPolyTime (fun x : WitnessCheckCtx => x.1.2.2.2.2)
    encWitnessCheckCtx (encList encBits) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))))
private theorem poly_wcN : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.1.1)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))
private theorem poly_wcPar : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.1.2.1)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_wcMs : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.1.2.2)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_wcTerm : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.2.1.1)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_wcH1 : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.2.1.2)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_wcH2 : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.2.2.1)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
private theorem poly_wcUSt : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.2.2.2.1)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))
private theorem poly_wcDSt : ComputableInPolyTime (fun x : WitnessCheckCtx => x.2.2.2.2.2)
    encWitnessCheckCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))))

private theorem poly_wcAut : ComputableInPolyTime
    (fun x : WitnessCheckCtx =>
      ((x.1.1.1.1.1.2, (x.1.1.1.2.1.1.length, x.1.1.1.2.1.2)),
       (x.1.1.1.2.2.1, (x.1.1.1.2.2.2.1, x.1.1.1.2.2.2.2.1))))
    encWitnessCheckCtx encAutCtx := poly_ecAutCtx.comp poly_wcCtx

private theorem poly_wcNumR : ComputableInPolyTime
    (fun x : WitnessCheckCtx => x.1.1.1.2.2.2.2.1.length)
    encWitnessCheckCtx encUnary := poly_autNumR.comp poly_wcAut
private theorem poly_wcTwoM : ComputableInPolyTime
    (fun x : WitnessCheckCtx => satTwoM x.1.1.1.1.1.2.concepts.length x.1.1.1.2.1.2)
    encWitnessCheckCtx encUnary := poly_autTwoM.comp poly_wcAut
private theorem poly_wcU : ComputableInPolyTime
    (fun x : WitnessCheckCtx =>
      satU x.1.1.1.2.1.1.length x.1.1.1.1.1.2.concepts.length x.1.1.1.2.1.2)
    encWitnessCheckCtx encUnary := poly_autU.comp poly_wcAut
private theorem poly_wcM : ComputableInPolyTime
    (fun x : WitnessCheckCtx =>
      numMS x.1.1.1.2.2.2.2.1.length
        (satTwoM x.1.1.1.1.1.2.concepts.length x.1.1.1.2.1.2)
        (satTwoN x.1.1.1.1.1.2.roles.length x.1.1.1.2.1.2))
    encWitnessCheckCtx encUnary := poly_autNumMS.comp poly_wcAut

/-! ### Poly-Time Proof for `checkSteinerWitnessB` (4 Conjuncts) -/

private theorem poly_wcOkParMs :
    ComputableInPolyTime
      (fun x : WitnessCheckCtx =>
        let P := x.1.1.1.2.1.2
        let numR := x.1.1.1.2.2.2.2.1.length
        let M := numMS numR (satTwoM x.1.1.1.1.1.2.concepts.length P)
          (satTwoN x.1.1.1.1.1.2.roles.length P)
        let N := x.2.1.1
        (List.range N).all fun i =>
          let p := vecGet P (N + 1) x.2.1.2.1 i
          let m := vecGet P M x.2.1.2.2 i
          decide (m < M) &&
          (if p == 0 then decide (m < numR) else decide (p ≤ i) && decide (numR ≤ m)))
      encWitnessCheckCtx encBool := by
  let eQ := encPair encWitnessCheckCtx encUnary
  have hx : ComputableInPolyTime (fun q : WitnessCheckCtx × ℕ => q.1) eQ encWitnessCheckCtx :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun q : WitnessCheckCtx × ℕ => q.2) eQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hP := (poly_ecP.comp poly_wcCtx).comp hx
  have hN := poly_wcN.comp hx
  have hM := poly_wcM.comp hx
  have hnumR := poly_wcNumR.comp hx
  have hp := poly_vecGet.comp
    (((hP.prod (ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1))).prod
      (poly_wcPar.comp hx)).prod hi)
  have hm := poly_vecGet.comp (((hP.prod hM).prod (poly_wcMs.comp hx)).prod hi)
  have hpred := ComputableInPolyTime.bool_and' (poly_unary_lt' hm hM)
    (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hp (ComputableInPolyTime.const 0))
      (poly_unary_lt' hm hnumR)
      (ComputableInPolyTime.bool_and' (poly_unary_le' hp hi) (poly_unary_le' hnumR hm)))
  exact ComputableInPolyTime.allWith hpred ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp poly_wcN)

private theorem poly_wcOkGround :
    ComputableInPolyTime
      (fun x : WitnessCheckCtx =>
        let P := x.1.1.1.2.1.2
        let OList := x.1.1.1.2.1.1
        let st := x.1.1.1.2.2.2.1
        let roots := x.1.1.1.2.2.2.2.1
        let U := satU OList.length x.1.1.1.1.1.2.concepts.length P
        let M := numMS roots.length (satTwoM x.1.1.1.1.1.2.concepts.length P)
          (satTwoN x.1.1.1.1.1.2.roles.length P)
        let cq := x.1.1.2.1
        let terms := cqTerms cq
        terms.all fun t =>
          match termGroundValB cq x.1.1.2.2 t with
          | none => true
          | some a =>
            match rootIdxOfInd OList U st roots a with
            | none => false
            | some r => vecGet P M x.2.1.2.2 (vecGet P x.2.1.1 x.2.2.1.1
                ((terms.idxOf? t).getD 0)) == r)
      encWitnessCheckCtx encBool := by
  let eQ := encPair encWitnessCheckCtx encTerm
  have hx : ComputableInPolyTime (fun q : WitnessCheckCtx × Term => q.1) eQ encWitnessCheckCtx :=
    ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun q : WitnessCheckCtx × Term => q.2) eQ encTerm :=
    ComputableInPolyTime.snd _ _
  have htg := poly_termGroundValB.comp (((poly_wcCQ.comp hx).prod (poly_wcEnv.comp hx)).prod ht)
  have ha := ComputableInPolyTime.optionGetDWithInput htg (ComputableInPolyTime.const 0)
  have hctx := poly_wcCtx.comp hx
  have hrOpt := poly_rootIdxOfInd.comp
    ((((poly_ecO.comp hctx).prod (poly_wcU.comp hx)).prod
      ((poly_ecSt.comp hctx).prod (poly_ecRoots.comp hctx))).prod ha)
  have hr := ComputableInPolyTime.optionGetDWithInput hrOpt (ComputableInPolyTime.const 0)
  have hterms := poly_cqTerms.comp (poly_wcCQ.comp hx)
  have htIdx := ComputableInPolyTime.optionGetDWithInput
    ((poly_list_idxOf? encTerm).comp (hterms.prod ht)) (ComputableInPolyTime.const 0)
  have hP := poly_ecP.comp hctx
  have hnd := poly_vecGet.comp
    (((hP.prod (poly_wcN.comp hx)).prod (poly_wcTerm.comp hx)).prod htIdx)
  have hms := poly_vecGet.comp (((hP.prod (poly_wcM.comp hx)).prod (poly_wcMs.comp hx)).prod hnd)
  have hsomeBranch := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hrOpt)
    (ComputableInPolyTime.unary_beq hms hr)
  have hpred : ComputableInPolyTime
      (fun q : WitnessCheckCtx × Term =>
        match termGroundValB q.1.1.1.2.1 q.1.1.1.2.2 q.2 with
        | none => true
        | some a =>
          match rootIdxOfInd q.1.1.1.1.2.1.1
              (satU q.1.1.1.1.2.1.1.length q.1.1.1.1.1.1.2.concepts.length q.1.1.1.1.2.1.2)
              q.1.1.1.1.2.2.2.1 q.1.1.1.1.2.2.2.2.1 a with
          | none => false
          | some r =>
            vecGet q.1.1.1.1.2.1.2
              (numMS q.1.1.1.1.2.2.2.2.1.length
                (satTwoM q.1.1.1.1.1.1.2.concepts.length q.1.1.1.1.2.1.2)
                (satTwoN q.1.1.1.1.1.1.2.roles.length q.1.1.1.1.2.1.2))
              q.1.2.1.2.2
              (vecGet q.1.1.1.1.2.1.2 q.1.2.1.1 q.1.2.2.1.1
                (((cqTerms q.1.1.1.2.1).idxOf? q.2).getD 0)) == r)
      eQ encBool := by
    refine (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome htg)
      hsomeBranch (ComputableInPolyTime.const true)).of_enc_eq fun q => ?_
    congr 1; dsimp only [Function.comp_apply]
    rcases Option.eq_none_or_eq_some (termGroundValB q.1.1.1.2.1 q.1.1.1.2.2 q.2) with h1 | ⟨a, h1⟩
    · simp only [h1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    · simp only [h1, Option.isSome_some, ↓reduceIte, Option.getD_some]
      rcases Option.eq_none_or_eq_some
          (rootIdxOfInd q.1.1.1.1.2.1.1
            (satU q.1.1.1.1.2.1.1.length q.1.1.1.1.1.1.2.concepts.length q.1.1.1.1.2.1.2)
            q.1.1.1.1.2.2.2.1 q.1.1.1.1.2.2.2.2.1 a) with h2 | ⟨r, h2⟩
      · simp only [h2, Option.isSome_none, Bool.false_and]
      · simp only [h2, Option.isSome_some, Option.getD_some, Bool.true_and]
  exact ComputableInPolyTime.allWith hpred ComputableInPolyTime.id'
    (poly_cqTerms.comp poly_wcCQ)

private theorem poly_wcAtomConcept :
    ComputableInPolyTime
      (fun q : WitnessCheckCtx × ℕ =>
        let x := q.1
        let P := x.1.1.1.2.1.2
        let OList := x.1.1.1.2.1.1
        let st := x.1.1.1.2.2.2.1
        let roots := x.1.1.1.2.2.2.2.1
        let twoM := satTwoM x.1.1.1.1.1.2.concepts.length P
        let U := satU OList.length x.1.1.1.1.1.2.concepts.length P
        let M := numMS roots.length twoM (satTwoN x.1.1.1.1.1.2.roles.length P)
        let cq := x.1.1.2.1
        let a := cq.atoms.getD q.2 (.top (.const 0))
        let c := cqAtomPred a
        let t := cqAtomTerm1 a
        let nd := vecGet P x.2.1.1 x.2.2.1.1 (((cqTerms cq).idxOf? t).getD 0)
        let m := vecGet P M x.2.1.2.2 nd
        match x.1.1.1.1.1.2.concepts.idxOf? c with
        | some jc => satGetCon U st jc (msNodeU OList.length twoM roots m)
        | none =>
          (List.range OList.length).any fun ia =>
            let ind := OList.getD ia 0
            x.1.1.1.1.2.2.contains ⟨conceptPred c, [ind]⟩ &&
            (rootIdxOfInd OList U st roots ind == some m))
      (encPair encWitnessCheckCtx encUnary) encBool := by
  let eQ := encPair encWitnessCheckCtx encUnary
  have hx : ComputableInPolyTime (fun q : WitnessCheckCtx × ℕ => q.1) eQ encWitnessCheckCtx :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun q : WitnessCheckCtx × ℕ => q.2) eQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hctx := poly_wcCtx.comp hx
  have hcq := poly_wcCQ.comp hx
  have hatom := ComputableInPolyTime.listGetDWithInput (poly_cq_atoms.comp hcq) hk (.top (.const 0))
  have hc := poly_cqAtomPred.comp hatom
  have ht := poly_cqAtomTerm1.comp hatom
  have htIdx := ComputableInPolyTime.optionGetDWithInput
    ((poly_list_idxOf? encTerm).comp ((poly_cqTerms.comp hcq).prod ht))
    (ComputableInPolyTime.const 0)
  have hP := poly_ecP.comp hctx
  have hnd := poly_vecGet.comp
    (((hP.prod (poly_wcN.comp hx)).prod (poly_wcTerm.comp hx)).prod htIdx)
  have hm := poly_vecGet.comp (((hP.prod (poly_wcM.comp hx)).prod (poly_wcMs.comp hx)).prod hnd)
  have hO := poly_ecO.comp hctx
  have hU := poly_wcU.comp hx
  have hst := poly_ecSt.comp hctx
  have hroots := poly_ecRoots.comp hctx
  have hjcOpt := (poly_list_idxOf? encNat).comp
    ((poly_alchoiq_concepts.comp (poly_ecT'.comp hctx)).prod hc)
  have hjc := ComputableInPolyTime.optionGetDWithInput hjcOpt (ComputableInPolyTime.const 0)
  have hsomeBr := poly_satGetCon hU hst hjc
    (poly_msNodeU ((ComputableInPolyTime.length_list encNat).comp hO)
      (poly_wcTwoM.comp hx) hroots hm)
  have hnoneInner : ComputableInPolyTime
      (fun r : (WitnessCheckCtx × ℕ) × ℕ =>
        let q := r.1
        let x := q.1
        let P := x.1.1.1.2.1.2
        let OList := x.1.1.1.2.1.1
        let st := x.1.1.1.2.2.2.1
        let roots := x.1.1.1.2.2.2.2.1
        let twoM := satTwoM x.1.1.1.1.1.2.concepts.length P
        let U := satU OList.length x.1.1.1.1.1.2.concepts.length P
        let M := numMS roots.length twoM (satTwoN x.1.1.1.1.1.2.roles.length P)
        let cq := x.1.1.2.1
        let a := cq.atoms.getD q.2 (.top (.const 0))
        let c := cqAtomPred a
        let t := cqAtomTerm1 a
        let nd := vecGet P x.2.1.1 x.2.2.1.1 (((cqTerms cq).idxOf? t).getD 0)
        let m := vecGet P M x.2.1.2.2 nd
        let ind := OList.getD r.2 0
        x.1.1.1.1.2.2.contains ⟨conceptPred c, [ind]⟩ &&
        (rootIdxOfInd OList U st roots ind == some m))
      (encPair eQ encUnary) encBool := by
    let eR := encPair eQ encUnary
    have hq : ComputableInPolyTime (fun r : (WitnessCheckCtx × ℕ) × ℕ => r.1) eR eQ :=
      ComputableInPolyTime.fst _ _
    have hia : ComputableInPolyTime (fun r : (WitnessCheckCtx × ℕ) × ℕ => r.2) eR encUnary :=
      ComputableInPolyTime.snd _ _
    have hind := ComputableInPolyTime.listGetDWithInput (hO.comp hq) hia 0
    have hga := poly_groundAtom_mk.comp ((poly_conceptPred.comp (hc.comp hq)).prod
      ((ComputableInPolyTime.cons encNat).comp
        (hind.prod (ComputableInPolyTime.const (encOut := encList encNat) []))))
    have hmem := poly_list_contains ((poly_ecS.comp hctx).comp hq) hga
    have hri := poly_rootIdxOfInd.comp
      ((((hO.comp hq).prod (hU.comp hq)).prod ((hst.comp hq).prod (hroots.comp hq))).prod hind)
    have hsm := (ComputableInPolyTime.optionSome encUnary).comp (hm.comp hq)
    exact ComputableInPolyTime.bool_and' hmem
      (poly_optUnary_beq hri hsm)
  have hnoneBr := ComputableInPolyTime.anyWith hnoneInner ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hO))
  refine (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hjcOpt)
    hsomeBr hnoneBr).of_enc_eq fun q => ?_
  congr 1; dsimp only [Function.comp_apply]
  rcases Option.eq_none_or_eq_some
      (q.1.1.1.1.1.1.2.concepts.idxOf?
        (cqAtomPred (q.1.1.1.2.1.atoms.getD q.2 (.top (.const 0))))) with h | ⟨jc, h⟩
  · simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, Option.isSome_some, ↓reduceIte, Option.getD_some]

private theorem poly_wcAtomRoleIn :
    ComputableInPolyTime
      (fun q : WitnessCheckCtx × ℕ =>
        let x := q.1
        let P := x.1.1.1.2.1.2
        let roots := x.1.1.1.2.2.2.2.1
        let numR := roots.length
        let M := numMS numR (satTwoM x.1.1.1.1.1.2.concepts.length P)
          (satTwoN x.1.1.1.1.1.2.roles.length P)
        let cq := x.1.1.2.1
        let a := cq.atoms.getD q.2 (.top (.const 0))
        let terms := cqTerms cq
        let N := x.2.1.1
        let maxQ := x.1.2.1.2
        let i₁ := vecGet P N x.2.2.1.1 ((terms.idxOf? (cqAtomTerm1 a)).getD 0)
        let i₂ := vecGet P N x.2.2.1.1 ((terms.idxOf? (cqAtomTerm2 a)).getD 0)
        let A := x.1.2.1.1.getD q.2 ⟨2, []⟩
        let qSt := A.numStates
        let dl := x.1.2.2.1.1.getD q.2 []
        let s2r := x.1.2.2.1.2.getD q.2 []
        let r2s := x.1.2.2.2.1.getD q.2 []
        let r2r := x.1.2.2.2.2.getD q.2 []
        let h1 := vecGet P N x.2.2.1.2 q.2
        let h2 := vecGet P N x.2.2.2.1 q.2
        steinerAncIterB P N x.2.1.2.1 h1 i₁ &&
        steinerAncIterB P N x.2.1.2.1 h2 i₂ &&
        ((List.range N).all fun i =>
          decide (vecGet P maxQ x.2.2.2.2.1 (q.2 * N + i) < qSt) &&
          decide (vecGet P maxQ x.2.2.2.2.2 (q.2 * N + i) < qSt)) &&
        dl.getD ((vecGet P M x.2.1.2.2 i₁ * qSt + 0) * qSt +
          vecGet P maxQ x.2.2.2.2.1 (q.2 * N + i₁)) false &&
        dl.getD ((vecGet P M x.2.1.2.2 i₂ * qSt +
          vecGet P maxQ x.2.2.2.2.2 (q.2 * N + i₂)) * qSt + 1) false &&
        (((h1 == h2) &&
          dl.getD ((vecGet P M x.2.1.2.2 h1 * qSt +
            vecGet P maxQ x.2.2.2.2.1 (q.2 * N + h1)) * qSt +
            vecGet P maxQ x.2.2.2.2.2 (q.2 * N + h2)) false) ||
         (List.range numR).any fun r₁ =>
           (List.range numR).any fun r₂ =>
             (List.range qSt).any fun pm₁ =>
               (List.range qSt).any fun pm₂ =>
                 s2r.getD (((vecGet P M x.2.1.2.2 h1 * qSt +
                   vecGet P maxQ x.2.2.2.2.1 (q.2 * N + h1)) * numR + r₁) * qSt + pm₁) false &&
                 r2r.getD (((r₁ * qSt + pm₁) * numR + r₂) * qSt + pm₂) false &&
                 r2s.getD (((r₂ * qSt + pm₂) * M + vecGet P M x.2.1.2.2 h2) * qSt +
                   vecGet P maxQ x.2.2.2.2.2 (q.2 * N + h2)) false))
      (encPair encWitnessCheckCtx encUnary) encBool := by
  let eQ := encPair encWitnessCheckCtx encUnary
  have hx : ComputableInPolyTime (fun q : WitnessCheckCtx × ℕ => q.1) eQ encWitnessCheckCtx :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun q : WitnessCheckCtx × ℕ => q.2) eQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hctx := poly_wcCtx.comp hx
  have hP := poly_ecP.comp hctx
  have hN := poly_wcN.comp hx
  have hM := poly_wcM.comp hx
  have hnumR := poly_wcNumR.comp hx
  have hmaxQ := poly_wcMaxQ.comp hx
  have hpar := poly_wcPar.comp hx
  have hmsC := poly_wcMs.comp hx
  have htc := poly_wcTerm.comp hx
  have huSt := poly_wcUSt.comp hx
  have hdSt := poly_wcDSt.comp hx
  have hcq := poly_wcCQ.comp hx
  have hatom := ComputableInPolyTime.listGetDWithInput (poly_cq_atoms.comp hcq) hk (.top (.const 0))
  have hterms := poly_cqTerms.comp hcq
  have hi1 := poly_vecGet.comp (((hP.prod hN).prod htc).prod
    (ComputableInPolyTime.optionGetDWithInput
      ((poly_list_idxOf? encTerm).comp (hterms.prod (poly_cqAtomTerm1.comp hatom)))
      (ComputableInPolyTime.const 0)))
  have hi2 := poly_vecGet.comp (((hP.prod hN).prod htc).prod
    (ComputableInPolyTime.optionGetDWithInput
      ((poly_list_idxOf? encTerm).comp (hterms.prod (poly_cqAtomTerm2.comp hatom)))
      (ComputableInPolyTime.const 0)))
  have hA := ComputableInPolyTime.listGetDWithInput (poly_wcNFAs.comp hx) hk ⟨2, []⟩
  have hqSt := poly_nfa_numStates.comp hA
  have hdl := ComputableInPolyTime.listGetDWithInput (poly_wcDLs.comp hx) hk []
  have hs2r := ComputableInPolyTime.listGetDWithInput (poly_wcS2Rs.comp hx) hk []
  have hr2s := ComputableInPolyTime.listGetDWithInput (poly_wcR2Ss.comp hx) hk []
  have hr2r := ComputableInPolyTime.listGetDWithInput (poly_wcR2Rs.comp hx) hk []
  have hh1 := poly_vecGet.comp (((hP.prod hN).prod (poly_wcH1.comp hx)).prod hk)
  have hh2 := poly_vecGet.comp (((hP.prod hN).prod (poly_wcH2.comp hx)).prod hk)
  have hanc1 := poly_steinerAncIterB.comp (((hP.prod hN).prod hpar).prod (hh1.prod hi1))
  have hanc2 := poly_steinerAncIterB.comp (((hP.prod hN).prod hpar).prod (hh2.prod hi2))
  have hstRange : ComputableInPolyTime
      (fun r : (WitnessCheckCtx × ℕ) × ℕ =>
        let q := r.1; let x := q.1; let N := x.2.1.1; let maxQ := x.1.2.1.2
        let qSt := (x.1.2.1.1.getD q.2 ⟨2, []⟩).numStates
        decide (vecGet x.1.1.1.2.1.2 maxQ x.2.2.2.2.1 (q.2 * N + r.2) < qSt) &&
        decide (vecGet x.1.1.1.2.1.2 maxQ x.2.2.2.2.2 (q.2 * N + r.2) < qSt))
      (encPair eQ encUnary) encBool := by
    have hq := ComputableInPolyTime.fst eQ encUnary
    have hi := ComputableInPolyTime.snd eQ encUnary
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (hk.comp hq) (hN.comp hq)) hi
    have hu := poly_vecGet.comp
      ((((hP.comp hq).prod (hmaxQ.comp hq)).prod (huSt.comp hq)).prod hidx)
    have hd := poly_vecGet.comp
      ((((hP.comp hq).prod (hmaxQ.comp hq)).prod (hdSt.comp hq)).prod hidx)
    exact ComputableInPolyTime.bool_and' (poly_unary_lt' hu (hqSt.comp hq))
      (poly_unary_lt' hd (hqSt.comp hq))
  have hstAll := ComputableInPolyTime.allWith hstRange ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hN)
  have hmi1 := poly_vecGet.comp (((hP.prod hM).prod hmsC).prod hi1)
  have hmi2 := poly_vecGet.comp (((hP.prod hM).prod hmsC).prod hi2)
  have hmh1 := poly_vecGet.comp (((hP.prod hM).prod hmsC).prod hh1)
  have hmh2 := poly_vecGet.comp (((hP.prod hM).prod hmsC).prod hh2)
  have hu_i1 := poly_vecGet.comp (((hP.prod hmaxQ).prod huSt).prod
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hN) hi1))
  have hd_i2 := poly_vecGet.comp (((hP.prod hmaxQ).prod hdSt).prod
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hN) hi2))
  have hu_h1 := poly_vecGet.comp (((hP.prod hmaxQ).prod huSt).prod
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hN) hh1))
  have hd_h2 := poly_vecGet.comp (((hP.prod hmaxQ).prod hdSt).prod
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hN) hh2))
  have hdl1 := ComputableInPolyTime.bitsGetDWithInput hdl
    (poly_triIdx hmi1 hqSt (ComputableInPolyTime.const 0) hqSt hu_i1) false
  have hdl2 := ComputableInPolyTime.bitsGetDWithInput hdl
    (poly_triIdx hmi2 hqSt hd_i2 hqSt (ComputableInPolyTime.const 1)) false
  have hsame := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hh1 hh2)
    (ComputableInPolyTime.bitsGetDWithInput hdl (poly_triIdx hmh1 hqSt hu_h1 hqSt hd_h2) false)
  -- 4-nested root-bridge loop via pre-extracted flat tuple
  let eB := encPair (encPair (encPair encBits encBits) (encPair encBits encUnary))
    (encPair (encPair encUnary encUnary)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
  have hBridgePar : ComputableInPolyTime
      (fun q : WitnessCheckCtx × ℕ =>
        let x := q.1; let P := x.1.1.1.2.1.2; let numR := x.1.1.1.2.2.2.2.1.length
        let M := numMS numR (satTwoM x.1.1.1.1.1.2.concepts.length P)
          (satTwoN x.1.1.1.1.1.2.roles.length P)
        let N := x.2.1.1; let maxQ := x.1.2.1.2
        let qSt := (x.1.2.1.1.getD q.2 ⟨2, []⟩).numStates
        let h1 := vecGet P N x.2.2.1.2 q.2; let h2 := vecGet P N x.2.2.2.1 q.2
        (((x.1.2.2.1.2.getD q.2 [], x.1.2.2.2.2.getD q.2 []),
          (x.1.2.2.2.1.getD q.2 [], numR)),
         ((qSt, M),
          ((vecGet P M x.2.1.2.2 h1, vecGet P maxQ x.2.2.2.2.1 (q.2 * N + h1)),
           (vecGet P M x.2.1.2.2 h2, vecGet P maxQ x.2.2.2.2.2 (q.2 * N + h2))))))
      eQ eB :=
    ((hs2r.prod hr2r).prod (hr2s.prod hnumR)).prod
      ((hqSt.prod hM).prod ((hmh1.prod hu_h1).prod (hmh2.prod hd_h2)))
  have hBridgeCheck : ComputableInPolyTime
      (fun b : (((List Bool × List Bool) × (List Bool × ℕ)) ×
          ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) =>
        let s2r := b.1.1.1; let r2r := b.1.1.2; let r2s := b.1.2.1; let numR := b.1.2.2
        let qSt := b.2.1.1; let M := b.2.1.2
        let mh1 := b.2.2.1.1; let uh1 := b.2.2.1.2; let mh2 := b.2.2.2.1; let dh2 := b.2.2.2.2
        (List.range numR).any fun r₁ =>
          (List.range numR).any fun r₂ =>
            (List.range qSt).any fun pm₁ =>
              (List.range qSt).any fun pm₂ =>
                s2r.getD (((mh1 * qSt + uh1) * numR + r₁) * qSt + pm₁) false &&
                r2r.getD (((r₁ * qSt + pm₁) * numR + r₂) * qSt + pm₂) false &&
                r2s.getD (((r₂ * qSt + pm₂) * M + mh2) * qSt + dh2) false)
      eB encBool := by
    let e1 := encPair eB encUnary
    let e2 := encPair e1 encUnary
    let e3 := encPair e2 encUnary
    let e4 := encPair e3 encUnary
    have hb4 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e3 encUnary)))
    have hr1 := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e3 encUnary)))
    have hr2 := (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e3 encUnary))
    have hp1 := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst e3 encUnary)
    have hp2 := ComputableInPolyTime.snd e3 encUnary
    have bs2r := ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb4
    have br2r := ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb4
    have br2s := ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb4
    have bnumR := ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb4
    have bq := ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))).comp hb4
    have bM := ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))).comp hb4
    have bmh1 := ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp hb4
    have buh1 := ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp hb4
    have bmh2 := ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp hb4
    have bdh2 := ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp hb4
    have h4 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput bs2r
          (poly_quadIdx bmh1 bq buh1 bnumR hr1 bq hp1) false)
        (ComputableInPolyTime.bitsGetDWithInput br2r
          (poly_quadIdx hr1 bq hp1 bnumR hr2 bq hp2) false))
      (ComputableInPolyTime.bitsGetDWithInput br2s
        (poly_quadIdx hr2 bq hp2 bM bmh2 bq bdh2) false)
    have h3 := ComputableInPolyTime.anyWith h4 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.snd _ _))).comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            (ComputableInPolyTime.fst e2 encUnary)))))
    have h2 := ComputableInPolyTime.anyWith h3 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.snd _ _))).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e1 encUnary))))
    have h1 := ComputableInPolyTime.anyWith h2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.fst _ _))).comp (ComputableInPolyTime.fst eB encUnary)))
    exact ComputableInPolyTime.anyWith h1 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.fst _ _))))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hanc1 hanc2) hstAll)
        hdl1) hdl2)
    (ComputableInPolyTime.bool_or' hsame (hBridgeCheck.comp hBridgePar))

private theorem poly_wcAtomRoleOut :
    ComputableInPolyTime
      (fun q : WitnessCheckCtx × ℕ =>
        let x := q.1; let P := x.1.1.1.2.1.2; let OList := x.1.1.1.2.1.1
        let st := x.1.1.1.2.2.2.1; let roots := x.1.1.1.2.2.2.2.1
        let U := satU OList.length x.1.1.1.1.1.2.concepts.length P
        let M := numMS roots.length (satTwoM x.1.1.1.1.1.2.concepts.length P)
          (satTwoN x.1.1.1.1.1.2.roles.length P)
        let cq := x.1.1.2.1; let a := cq.atoms.getD q.2 (.top (.const 0))
        let terms := cqTerms cq; let N := x.2.1.1
        let i₁ := vecGet P N x.2.2.1.1 ((terms.idxOf? (cqAtomTerm1 a)).getD 0)
        let i₂ := vecGet P N x.2.2.1.1 ((terms.idxOf? (cqAtomTerm2 a)).getD 0)
        let m₁ := vecGet P M x.2.1.2.2 i₁; let m₂ := vecGet P M x.2.1.2.2 i₂
        (List.range OList.length).any fun ia₁ =>
          (List.range OList.length).any fun ia₂ =>
            let a₁ := OList.getD ia₁ 0; let a₂ := OList.getD ia₂ 0
            x.1.1.1.1.2.2.contains ⟨rolePred (cqAtomPred a), [a₁, a₂]⟩ &&
            (rootIdxOfInd OList U st roots a₁ == some m₁) &&
            (rootIdxOfInd OList U st roots a₂ == some m₂))
      (encPair encWitnessCheckCtx encUnary) encBool := by
  let eQ := encPair encWitnessCheckCtx encUnary
  let e1 := encPair eQ encUnary
  let e2 := encPair e1 encUnary
  have hq2 := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e1 encUnary)
  have hia1 := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst e1 encUnary)
  have hia2 := ComputableInPolyTime.snd e1 encUnary
  have hx := (ComputableInPolyTime.fst _ _).comp hq2
  have hk := (ComputableInPolyTime.snd _ _).comp hq2
  have hctx := poly_wcCtx.comp hx
  have hP := poly_ecP.comp hctx
  have hO := poly_ecO.comp hctx
  have hU := poly_wcU.comp hx
  have hst := poly_ecSt.comp hctx
  have hroots := poly_ecRoots.comp hctx
  have hcq := poly_wcCQ.comp hx
  have hatom := ComputableInPolyTime.listGetDWithInput (poly_cq_atoms.comp hcq) hk (.top (.const 0))
  have hterms := poly_cqTerms.comp hcq
  have hi1 := poly_vecGet.comp (((hP.prod (poly_wcN.comp hx)).prod (poly_wcTerm.comp hx)).prod
    (ComputableInPolyTime.optionGetDWithInput
      ((poly_list_idxOf? encTerm).comp (hterms.prod (poly_cqAtomTerm1.comp hatom)))
      (ComputableInPolyTime.const 0)))
  have hi2 := poly_vecGet.comp (((hP.prod (poly_wcN.comp hx)).prod (poly_wcTerm.comp hx)).prod
    (ComputableInPolyTime.optionGetDWithInput
      ((poly_list_idxOf? encTerm).comp (hterms.prod (poly_cqAtomTerm2.comp hatom)))
      (ComputableInPolyTime.const 0)))
  have hm1 := poly_vecGet.comp (((hP.prod (poly_wcM.comp hx)).prod (poly_wcMs.comp hx)).prod hi1)
  have hm2 := poly_vecGet.comp (((hP.prod (poly_wcM.comp hx)).prod (poly_wcMs.comp hx)).prod hi2)
  have ha1 := ComputableInPolyTime.listGetDWithInput hO hia1 0
  have ha2 := ComputableInPolyTime.listGetDWithInput hO hia2 0
  have hga := poly_groundAtom_mk.comp ((poly_rolePred.comp (poly_cqAtomPred.comp hatom)).prod
    ((ComputableInPolyTime.cons encNat).comp
      (ha1.prod ((ComputableInPolyTime.cons encNat).comp
        (ha2.prod (ComputableInPolyTime.const (encOut := encList encNat) []))))))
  have hmem := poly_list_contains (poly_ecS.comp hctx) hga
  have hri1 := poly_rootIdxOfInd.comp (((hO.prod hU).prod (hst.prod hroots)).prod ha1)
  have hri2 := poly_rootIdxOfInd.comp (((hO.prod hU).prod (hst.prod hroots)).prod ha2)
  have hinner := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hmem
      (poly_optUnary_beq hri1
        ((ComputableInPolyTime.optionSome encUnary).comp hm1)))
    (poly_optUnary_beq hri2
      ((ComputableInPolyTime.optionSome encUnary).comp hm2))
  have hOLen := (ComputableInPolyTime.length_list encNat).comp
    (poly_ecO.comp (poly_wcCtx.comp (ComputableInPolyTime.fst encWitnessCheckCtx encUnary)))
  have h1 := ComputableInPolyTime.anyWith hinner ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hOLen.comp (ComputableInPolyTime.fst eQ encUnary)))
  exact ComputableInPolyTime.anyWith h1 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hOLen)

private theorem poly_wcOkAtoms :
    ComputableInPolyTime
      (fun x : WitnessCheckCtx =>
        let P := x.1.1.1.2.1.2; let OList := x.1.1.1.2.1.1; let st := x.1.1.1.2.2.2.1
        let roots := x.1.1.1.2.2.2.2.1; let numR := roots.length
        let twoM := satTwoM x.1.1.1.1.1.2.concepts.length P
        let U := satU OList.length x.1.1.1.1.1.2.concepts.length P
        let M := numMS numR twoM (satTwoN x.1.1.1.1.1.2.roles.length P)
        let cq := x.1.1.2.1; let terms := cqTerms cq; let N := x.2.1.1; let maxQ := x.1.2.1.2
        (List.range cq.atoms.length).all fun k =>
          match cq.atoms.getD k (.top (.const 0)) with
          | .top _ => true
          | .bot _ => false
          | .concept c t =>
            let nd := vecGet P N x.2.2.1.1 ((terms.idxOf? t).getD 0)
            let m := vecGet P M x.2.1.2.2 nd
            match x.1.1.1.1.1.2.concepts.idxOf? c with
            | some jc => satGetCon U st jc (msNodeU OList.length twoM roots m)
            | none =>
              (List.range OList.length).any fun ia =>
                let a := OList.getD ia 0
                x.1.1.1.1.2.2.contains ⟨conceptPred c, [a]⟩ &&
                (rootIdxOfInd OList U st roots a == some m)
          | .role r t₁ t₂ =>
            let i₁ := vecGet P N x.2.2.1.1 ((terms.idxOf? t₁).getD 0)
            let i₂ := vecGet P N x.2.2.1.1 ((terms.idxOf? t₂).getD 0)
            if x.1.1.1.1.1.1.base.roles.contains r then
              let A := x.1.2.1.1.getD k ⟨2, []⟩; let q := A.numStates
              let dl := x.1.2.2.1.1.getD k []; let s2r := x.1.2.2.1.2.getD k []
              let r2s := x.1.2.2.2.1.getD k []; let r2r := x.1.2.2.2.2.getD k []
              let h1 := vecGet P N x.2.2.1.2 k; let h2 := vecGet P N x.2.2.2.1 k
              steinerAncIterB P N x.2.1.2.1 h1 i₁ &&
              steinerAncIterB P N x.2.1.2.1 h2 i₂ &&
              ((List.range N).all fun i =>
                decide (vecGet P maxQ x.2.2.2.2.1 (k * N + i) < q) &&
                decide (vecGet P maxQ x.2.2.2.2.2 (k * N + i) < q)) &&
              dl.getD ((vecGet P M x.2.1.2.2 i₁ * q + 0) * q +
                vecGet P maxQ x.2.2.2.2.1 (k * N + i₁)) false &&
              dl.getD ((vecGet P M x.2.1.2.2 i₂ * q +
                vecGet P maxQ x.2.2.2.2.2 (k * N + i₂)) * q + 1) false &&
              (((h1 == h2) &&
                dl.getD ((vecGet P M x.2.1.2.2 h1 * q +
                  vecGet P maxQ x.2.2.2.2.1 (k * N + h1)) * q +
                  vecGet P maxQ x.2.2.2.2.2 (k * N + h2)) false) ||
               (List.range numR).any fun r₁ =>
                 (List.range numR).any fun r₂ =>
                   (List.range q).any fun pm₁ =>
                     (List.range q).any fun pm₂ =>
                       s2r.getD (((vecGet P M x.2.1.2.2 h1 * q +
                         vecGet P maxQ x.2.2.2.2.1 (k * N + h1)) * numR + r₁) * q + pm₁) false &&
                       r2r.getD (((r₁ * q + pm₁) * numR + r₂) * q + pm₂) false &&
                       r2s.getD (((r₂ * q + pm₂) * M + vecGet P M x.2.1.2.2 h2) * q +
                         vecGet P maxQ x.2.2.2.2.2 (k * N + h2)) false)
            else
              let m₁ := vecGet P M x.2.1.2.2 i₁; let m₂ := vecGet P M x.2.1.2.2 i₂
              (List.range OList.length).any fun ia₁ =>
                (List.range OList.length).any fun ia₂ =>
                  let a₁ := OList.getD ia₁ 0; let a₂ := OList.getD ia₂ 0
                  x.1.1.1.1.2.2.contains ⟨rolePred r, [a₁, a₂]⟩ &&
                  (rootIdxOfInd OList U st roots a₁ == some m₁) &&
                  (rootIdxOfInd OList U st roots a₂ == some m₂))
      encWitnessCheckCtx encBool := by
  let eQ := encPair encWitnessCheckCtx encUnary
  have hx := ComputableInPolyTime.fst encWitnessCheckCtx encUnary
  have hk := ComputableInPolyTime.snd encWitnessCheckCtx encUnary
  have hatom := ComputableInPolyTime.listGetDWithInput
    (poly_cq_atoms.comp (poly_wcCQ.comp hx)) hk (.top (.const 0))
  have htag := poly_cqAtomTag.comp hatom
  have hroles := poly_alchoiq_roles.comp (poly_sroiq_base.comp (poly_ecT.comp (poly_wcCtx.comp hx)))
  have hroleBr := ComputableInPolyTime.ite
    (poly_list_contains hroles (poly_cqAtomPred.comp hatom))
    poly_wcAtomRoleIn poly_wcAtomRoleOut
  have hpred :=
    ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const false)
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 2))
          poly_wcAtomConcept hroleBr))
  refine (ComputableInPolyTime.allWith hpred ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encCQAtom).comp (poly_cq_atoms.comp poly_wcCQ)))).of_enc_eq
    fun x => ?_
  congr 1; dsimp only [Function.comp_apply]; congr 1; funext k
  have hcases : (∃ t, x.1.1.2.1.atoms.getD k (.top (.const 0)) = .top t) ∨
      (∃ t, x.1.1.2.1.atoms.getD k (.top (.const 0)) = .bot t) ∨
      (∃ c t, x.1.1.2.1.atoms.getD k (.top (.const 0)) = .concept c t) ∨
      (∃ r t₁ t₂, x.1.1.2.1.atoms.getD k (.top (.const 0)) = .role r t₁ t₂) := by
    cases x.1.1.2.1.atoms.getD k (.top (.const 0)) <;> simp
  rcases hcases with ⟨t, h⟩ | ⟨t, h⟩ | ⟨c, t, h⟩ | ⟨r, t₁, t₂, h⟩ <;>
    simp only [h, cqAtomTag_eq1, cqAtomTag_eq2, cqAtomTag_eq3, cqAtomTag_eq4, cqAtomPred_eq1,
      cqAtomPred_eq2, cqAtomPred_eq3, cqAtomPred_eq4, cqAtomTerm1_eq1, cqAtomTerm1_eq2,
      cqAtomTerm1_eq3, cqAtomTerm1_eq4, cqAtomTerm2_eq1, cqAtomTerm2_eq2, cqAtomTerm2_eq3,
      cqAtomTerm2_eq4] <;> simp

private theorem poly_wcOkEdges :
    ComputableInPolyTime
      (fun x : WitnessCheckCtx =>
        let T := x.1.1.1.1.1.1; let T' := x.1.1.1.1.1.2
        let OList := x.1.1.1.2.1.1; let P := x.1.1.1.2.1.2
        let invTbl := x.1.1.1.2.2.1; let st := x.1.1.1.2.2.2.1; let roots := x.1.1.1.2.2.2.2.1
        let M := numMS roots.length (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
        let cq := x.1.1.2.1; let terms := cqTerms cq; let K := cq.atoms.length
        let atomNFAs := x.1.2.1.1; let maxQ := x.1.2.1.2; let atomDLs := x.1.2.2.1.1
        let N := x.2.1.1; let parCode := x.2.1.2.1; let msCode := x.2.1.2.2
        let termCode := x.2.2.1.1; let h1Code := x.2.2.1.2; let h2Code := x.2.2.2.1
        let uStCode := x.2.2.2.2.1; let dStCode := x.2.2.2.2.2
        (List.range N).all fun i =>
          let p := vecGet P (N + 1) parCode i
          if p == 0 then true
          else
            let j := p - 1
            let uKs := (List.range K).filter fun k =>
              edgeUpAtomB T P N parCode termCode h1Code i j terms
                (cq.atoms.getD k (.top (.const 0))) k
            let dKs := (List.range K).filter fun k =>
              edgeDnAtomB T P N parCode termCode h2Code i j terms
                (cq.atoms.getD k (.top (.const 0))) k
            chainEdgeCheckB T' OList.length P maxQ invTbl st roots
              (uKs.map fun k => atomNFAs.getD k ⟨2, []⟩)
              (dKs.map fun k => atomNFAs.getD k ⟨2, []⟩)
              (uKs.map fun k => atomDLs.getD k [])
              (dKs.map fun k => atomDLs.getD k [])
              (vecGet P M msCode j) (vecGet P M msCode i)
              (uKs.map fun k => vecGet P maxQ uStCode (k * N + j))
              (dKs.map fun k => vecGet P maxQ dStCode (k * N + j))
              (uKs.map fun k => vecGet P maxQ uStCode (k * N + i))
              (dKs.map fun k => vecGet P maxQ dStCode (k * N + i)))
      encWitnessCheckCtx encBool := by
  let eQ := encPair encWitnessCheckCtx encUnary
  have hx := ComputableInPolyTime.fst encWitnessCheckCtx encUnary
  have hi := ComputableInPolyTime.snd encWitnessCheckCtx encUnary
  have hctx := poly_wcCtx.comp hx
  have hP := poly_ecP.comp hctx
  have hN := poly_wcN.comp hx
  have hM := poly_wcM.comp hx
  have hpar := poly_wcPar.comp hx
  have hms := poly_wcMs.comp hx
  have hmaxQ := poly_wcMaxQ.comp hx
  have hp := poly_vecGet.comp
    (((hP.prod (ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1))).prod
      hpar).prod hi)
  have hj := ComputableInPolyTime.unary_sub' hp (ComputableInPolyTime.const 1)
  have hK := (ComputableInPolyTime.length_list encCQAtom).comp
    (poly_cq_atoms.comp (poly_wcCQ.comp hx))
  have hRangeK := ComputableInPolyTime.range.comp hK
  have hUpPred : ComputableInPolyTime
      (fun r : (WitnessCheckCtx × ℕ) × ℕ =>
        let x := r.1.1; let i := r.1.2; let k := r.2
        let P := x.1.1.1.2.1.2; let N := x.2.1.1
        let j := vecGet P (N + 1) x.2.1.2.1 i - 1
        edgeUpAtomB x.1.1.1.1.1.1 P N x.2.1.2.1 x.2.2.1.1 x.2.2.1.2 i j (cqTerms x.1.1.2.1)
          (x.1.1.2.1.atoms.getD k (.top (.const 0))) k)
      (encPair eQ encUnary) encBool := by
    have hq := ComputableInPolyTime.fst eQ encUnary
    have hk := ComputableInPolyTime.snd eQ encUnary
    have hxq := hx.comp hq
    have hT := poly_ecT.comp (poly_wcCtx.comp hxq)
    have hPq := hP.comp hq; have hNq := hN.comp hq; have hParq := hpar.comp hq
    have hTCq := poly_wcTerm.comp hxq; have hH1q := poly_wcH1.comp hxq
    have hIq := hi.comp hq; have hJq := hj.comp hq
    have hTermsq := poly_cqTerms.comp (poly_wcCQ.comp hxq)
    have hAq := ComputableInPolyTime.listGetDWithInput
      (poly_cq_atoms.comp (poly_wcCQ.comp hxq)) hk (.top (.const 0))
    exact poly_edgeUpAtomB.comp
      (((((hT.prod hPq).prod (hNq.prod hParq)).prod ((hTCq.prod hH1q).prod (hIq.prod hJq))).prod
        hTermsq).prod (hAq.prod hk))
  have hDnPred : ComputableInPolyTime
      (fun r : (WitnessCheckCtx × ℕ) × ℕ =>
        let x := r.1.1; let i := r.1.2; let k := r.2
        let P := x.1.1.1.2.1.2; let N := x.2.1.1
        let j := vecGet P (N + 1) x.2.1.2.1 i - 1
        edgeDnAtomB x.1.1.1.1.1.1 P N x.2.1.2.1 x.2.2.1.1 x.2.2.2.1 i j (cqTerms x.1.1.2.1)
          (x.1.1.2.1.atoms.getD k (.top (.const 0))) k)
      (encPair eQ encUnary) encBool := by
    have hq := ComputableInPolyTime.fst eQ encUnary
    have hk := ComputableInPolyTime.snd eQ encUnary
    have hxq := hx.comp hq
    have hT := poly_ecT.comp (poly_wcCtx.comp hxq)
    have hPq := hP.comp hq; have hNq := hN.comp hq; have hParq := hpar.comp hq
    have hTCq := poly_wcTerm.comp hxq; have hH2q := poly_wcH2.comp hxq
    have hIq := hi.comp hq; have hJq := hj.comp hq
    have hTermsq := poly_cqTerms.comp (poly_wcCQ.comp hxq)
    have hAq := ComputableInPolyTime.listGetDWithInput
      (poly_cq_atoms.comp (poly_wcCQ.comp hxq)) hk (.top (.const 0))
    exact poly_edgeDnAtomB.comp
      (((((hT.prod hPq).prod (hNq.prod hParq)).prod ((hTCq.prod hH2q).prod (hIq.prod hJq))).prod
        hTermsq).prod (hAq.prod hk))
  have huKs := ComputableInPolyTime.filterWith hUpPred ComputableInPolyTime.id' hRangeK
  have hdKs := ComputableInPolyTime.filterWith hDnPred ComputableInPolyTime.id' hRangeK
  have hMapNFA := ComputableInPolyTime.listGetDWithInput
    (poly_wcNFAs.comp (hx.comp (ComputableInPolyTime.fst eQ encUnary)))
    (ComputableInPolyTime.snd eQ encUnary) ⟨2, []⟩
  have hMapDL := ComputableInPolyTime.listGetDWithInput
    (poly_wcDLs.comp (hx.comp (ComputableInPolyTime.fst eQ encUnary)))
    (ComputableInPolyTime.snd eQ encUnary) []
  have hMapUStJ := poly_vecGet.comp
    ((((hP.comp (ComputableInPolyTime.fst eQ encUnary)).prod
       (hmaxQ.comp (ComputableInPolyTime.fst eQ encUnary))).prod
      (poly_wcUSt.comp (hx.comp (ComputableInPolyTime.fst eQ encUnary)))).prod
     (ComputableInPolyTime.unary_add'
       (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd eQ encUnary)
         (hN.comp (ComputableInPolyTime.fst eQ encUnary)))
       (hj.comp (ComputableInPolyTime.fst eQ encUnary))))
  have hMapDStJ := poly_vecGet.comp
    ((((hP.comp (ComputableInPolyTime.fst eQ encUnary)).prod
       (hmaxQ.comp (ComputableInPolyTime.fst eQ encUnary))).prod
      (poly_wcDSt.comp (hx.comp (ComputableInPolyTime.fst eQ encUnary)))).prod
     (ComputableInPolyTime.unary_add'
       (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd eQ encUnary)
         (hN.comp (ComputableInPolyTime.fst eQ encUnary)))
       (hj.comp (ComputableInPolyTime.fst eQ encUnary))))
  have hMapUStI := poly_vecGet.comp
    ((((hP.comp (ComputableInPolyTime.fst eQ encUnary)).prod
       (hmaxQ.comp (ComputableInPolyTime.fst eQ encUnary))).prod
      (poly_wcUSt.comp (hx.comp (ComputableInPolyTime.fst eQ encUnary)))).prod
     (ComputableInPolyTime.unary_add'
       (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd eQ encUnary)
         (hN.comp (ComputableInPolyTime.fst eQ encUnary)))
       (hi.comp (ComputableInPolyTime.fst eQ encUnary))))
  have hMapDStI := poly_vecGet.comp
    ((((hP.comp (ComputableInPolyTime.fst eQ encUnary)).prod
       (hmaxQ.comp (ComputableInPolyTime.fst eQ encUnary))).prod
      (poly_wcDSt.comp (hx.comp (ComputableInPolyTime.fst eQ encUnary)))).prod
     (ComputableInPolyTime.unary_add'
       (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.snd eQ encUnary)
         (hN.comp (ComputableInPolyTime.fst eQ encUnary)))
       (hi.comp (ComputableInPolyTime.fst eQ encUnary))))
  have huNFAs := ComputableInPolyTime.mapWith hMapNFA ComputableInPolyTime.id' huKs
  have hdNFAs := ComputableInPolyTime.mapWith hMapNFA ComputableInPolyTime.id' hdKs
  have huDLs := ComputableInPolyTime.mapWith hMapDL ComputableInPolyTime.id' huKs
  have hdDLs := ComputableInPolyTime.mapWith hMapDL ComputableInPolyTime.id' hdKs
  have huTop := ComputableInPolyTime.mapWith hMapUStJ ComputableInPolyTime.id' huKs
  have hdTop := ComputableInPolyTime.mapWith hMapDStJ ComputableInPolyTime.id' hdKs
  have huBot := ComputableInPolyTime.mapWith hMapUStI ComputableInPolyTime.id' huKs
  have hdBot := ComputableInPolyTime.mapWith hMapDStI ComputableInPolyTime.id' hdKs
  have hidxJ := poly_vecGet.comp (((hP.prod hM).prod hms).prod hj)
  have hidxI := poly_vecGet.comp (((hP.prod hM).prod hms).prod hi)
  have hChCtx :=
    (((poly_wcAut.comp hx).prod hmaxQ).prod ((huNFAs.prod hdNFAs).prod (huDLs.prod hdDLs))).prod
      ((hidxJ.prod hidxI).prod ((huTop.prod hdTop).prod (huBot.prod hdBot)))
  have hpred := ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_beq hp (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const true) (poly_chainEdgeCheckB.comp hChCtx)
  refine (ComputableInPolyTime.allWith hpred ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp poly_wcN)).of_enc_eq fun x => ?_
  congr 1

theorem poly_checkSteinerWitnessB :
    ComputableInPolyTime
      (fun x : WitnessCheckCtx =>
        checkSteinerWitnessB x.1.1.1.1.1.1 x.1.1.1.1.1.2 x.1.1.1.1.2.2 x.1.1.1.2.1.1
          x.1.1.1.2.1.2 x.1.1.1.2.2.1 x.1.1.1.2.2.2.1 x.1.1.1.2.2.2.2.1
          x.1.1.2.1 x.1.1.2.2 x.1.2.1.1 x.1.2.1.2
          x.1.2.2.1.1 x.1.2.2.1.2 x.1.2.2.2.1 x.1.2.2.2.2
          x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      encWitnessCheckCtx encBool :=
  (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' poly_wcOkParMs poly_wcOkGround)
      poly_wcOkAtoms)
    poly_wcOkEdges).of_enc_eq fun _ => rfl


end Papers.arxiv_2203_09361
