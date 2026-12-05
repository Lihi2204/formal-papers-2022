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

public import Papers.arxiv_2203_09361.HornSROIQUpperEvalCQPolyBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Computability for `evalCQB` and `evalUCQB`

Proves `ComputableInPolyTime` for `evalCQB` and `evalUCQB` in the unary padding parameter `P`
and the precomputed saturation/automaton context `EvalCQCtx`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private lemma nfa_numStates_le_encList_len :
    ∀ {l : List RoleNFA} {A : RoleNFA}, A ∈ l → A.numStates ≤ (encList encRoleNFA l).length
  | [], _, h => by cases h
  | x :: xs, A, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp h with rfl | htl
    · have hA : (encRoleNFA A).length = 2 * A.numStates + 1 +
          (encList (encPair encUnary (encPair (encOption encNat) encUnary)) A.edges).length := by
        simp [encRoleNFA_def, mkEnc_def, encUnary_apply]
      omega
    · have := nfa_numStates_le_encList_len htl; omega

private theorem poly_maxQ :
    ComputableInPolyTime
      (fun l : List RoleNFA => l.foldl (fun acc A => max acc A.numStates) 2)
      (encList encRoleNFA) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (Unit × ℕ) × RoleNFA => max q.1.2 q.2.numStates)
      (encPair (encPair encUnit encUnary) encRoleNFA) encUnary :=
    ComputableInPolyTime.unary_max'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (poly_nfa_numStates.comp (ComputableInPolyTime.snd _ _))
  have hsz : ComputableInPolyTime
      (fun l : List RoleNFA => (encList encRoleNFA l).length + 2)
      (encList encRoleNFA) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.of_eq (encIn := encList encRoleNFA) (encOut := encBits)
          fun _ => rfl))
      (ComputableInPolyTime.const 2)
  have hpb := hsz.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hpb
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encList encRoleNFA) (encP := encUnit) (encA := encRoleNFA) (encB := encUnary)
    (par := fun _ => ()) (list := id) (init := fun _ => 2)
    (step := fun _ acc A => max acc A.numStates)
    (ComputableInPolyTime.const (encOut := encUnit) ()) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2) hstep
    (invariant := fun l _ acc => acc ≤ (encList encRoleNFA l).length + 2)
    (fun _ => Nat.le_add_left _ _)
    (fun l _ acc A hpref hacc => by
      have hmem : A ∈ l := hpref.subset (by simp)
      exact max_le hacc (le_trans (nfa_numStates_le_encList_len hmem) (Nat.le_add_right _ _)))
    (size := fun l => (encList encRoleNFA l).length + 2)
    hpb
    (fun _ _ _ _ hacc => by simp only [encUnary_apply, List.length_replicate]; exact hacc)
  exact hfold.1

theorem poly_evalCQB :
    ComputableInPolyTime
      (fun p : EvalCQCtx × (CQ × List (ℕ × ℕ)) =>
        evalCQB p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2
          p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2.1 p.2.2)
      (encPair encEvalCQCtx (encPair encCQ (encList (encPair encNat encNat)))) encBool := by
  let eIn := encPair encEvalCQCtx (encPair encCQ (encList (encPair encNat encNat)))
  have hctx : ComputableInPolyTime (fun p : EvalCQCtx × (CQ × List (ℕ × ℕ)) => p.1)
      eIn encEvalCQCtx := ComputableInPolyTime.fst _ _
  have hcq : ComputableInPolyTime (fun p : EvalCQCtx × (CQ × List (ℕ × ℕ)) => p.2.1)
      eIn encCQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hAut := poly_ecAutCtx.comp hctx
  have hAtoms := poly_cq_atoms.comp hcq
  have hK := (ComputableInPolyTime.length_list encCQAtom).comp hAtoms
  have hAtomNFAs := ComputableInPolyTime.mapWith poly_atomRoleNFAB
    ((poly_ecT.comp hctx).prod (poly_ecNfaTbl.comp hctx)) hAtoms
  have hMaxQ := poly_maxQ.comp hAtomNFAs
  have hAtomDLs := ComputableInPolyTime.mapWith poly_downLoopB hAut hAtomNFAs
  have hAtomS2Rs := ComputableInPolyTime.mapWith
    (poly_subToRootB.comp
      ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
            (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _) ⟨2, []⟩)).prod
       (ComputableInPolyTime.listGetDWithInput
         ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
           (ComputableInPolyTime.fst _ _)))
         (ComputableInPolyTime.snd _ _) [])))
    (hAut.prod (hAtomNFAs.prod hAtomDLs)) (ComputableInPolyTime.range.comp hK)
  have hAtomR2Ss := ComputableInPolyTime.mapWith
    (poly_rootToSubB.comp
      ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
            (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _) ⟨2, []⟩)).prod
       (ComputableInPolyTime.listGetDWithInput
         ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
           (ComputableInPolyTime.fst _ _)))
         (ComputableInPolyTime.snd _ _) [])))
    (hAut.prod (hAtomNFAs.prod hAtomDLs)) (ComputableInPolyTime.range.comp hK)
  have hAtomR2Rs := ComputableInPolyTime.mapWith
    (poly_rootToRootB.comp
      ((((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
          (ComputableInPolyTime.snd _ _) ⟨2, []⟩)).prod
       (((ComputableInPolyTime.listGetDWithInput
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
            (ComputableInPolyTime.snd _ _) []).prod
          (ComputableInPolyTime.listGetDWithInput
            ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
            (ComputableInPolyTime.snd _ _) [])).prod
        ((ComputableInPolyTime.listGetDWithInput
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
            (ComputableInPolyTime.snd _ _) []).prod
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))))))
    ((hAut.prod (hAtomNFAs.prod (ComputableInPolyTime.const (encOut := encUnit) ()))).prod
      ((hAtomDLs.prod hAtomS2Rs).prod (hAtomR2Ss.prod (poly_ecReach.comp hctx))))
    (ComputableInPolyTime.range.comp hK)
  have hBase := ComputableInPolyTime.id'.prod
    ((hAtomNFAs.prod hMaxQ).prod ((hAtomDLs.prod hAtomS2Rs).prod (hAtomR2Ss.prod hAtomR2Rs)))
  let eBase := encPair eIn encPrecompTables
  let e1 := encPair eBase encUnary
  let e2 := encPair e1 encUnary
  let e3 := encPair e2 encUnary
  let e4 := encPair e3 encUnary
  let e5 := encPair e4 encUnary
  let e6 := encPair e5 encUnary
  let e7 := encPair e6 encUnary
  have p7 := ComputableInPolyTime.fst e7 encUnary
  have p6 := (ComputableInPolyTime.fst e6 encUnary).comp p7
  have p5 := (ComputableInPolyTime.fst e5 encUnary).comp p6
  have p4 := (ComputableInPolyTime.fst e4 encUnary).comp p5
  have p3 := (ComputableInPolyTime.fst e3 encUnary).comp p4
  have p2 := (ComputableInPolyTime.fst e2 encUnary).comp p3
  have p1 := (ComputableInPolyTime.fst e1 encUnary).comp p2
  have hb8 := (ComputableInPolyTime.fst eBase encUnary).comp p1
  have hN0_8 := (ComputableInPolyTime.snd eBase encUnary).comp p1
  have hPar8 := (ComputableInPolyTime.snd e1 encUnary).comp p2
  have hMs8 := (ComputableInPolyTime.snd e2 encUnary).comp p3
  have hTm8 := (ComputableInPolyTime.snd e3 encUnary).comp p4
  have hH1_8 := (ComputableInPolyTime.snd e4 encUnary).comp p5
  have hH2_8 := (ComputableInPolyTime.snd e5 encUnary).comp p6
  have hUSt8 := (ComputableInPolyTime.snd e6 encUnary).comp p7
  have hDSt8 := ComputableInPolyTime.snd e7 encUnary
  -- 8th loop: dStCode
  have hN8 := ComputableInPolyTime.unary_add' hN0_8 (ComputableInPolyTime.const 1)
  have hPack := hb8.prod ((hN8.prod (hPar8.prod hMs8)).prod
    ((hTm8.prod hH1_8).prod (hH2_8.prod (hUSt8.prod hDSt8))))
  have h8 := poly_checkSteinerWitnessB.comp hPack
  -- Helper projections on eBase
  have bP : ComputableInPolyTime (fun b : (EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables =>
      b.1.1.2.1.2) eBase encUnary := poly_ecP.comp (hctx.comp (ComputableInPolyTime.fst _ _))
  have bM : ComputableInPolyTime (fun b : (EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables =>
      numMS b.1.1.2.2.2.2.1.length (satTwoM b.1.1.1.1.2.concepts.length b.1.1.2.1.2)
        (satTwoN b.1.1.1.1.2.roles.length b.1.1.2.1.2)) eBase encUnary :=
    poly_autNumMS.comp (hAut.comp (ComputableInPolyTime.fst _ _))
  have bK : ComputableInPolyTime (fun b : (EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables =>
      b.1.2.1.atoms.length) eBase encUnary := hK.comp (ComputableInPolyTime.fst _ _)
  have bTermsLen : ComputableInPolyTime
      (fun b : (EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables => (cqTerms b.1.2.1).length)
      eBase encUnary :=
    (ComputableInPolyTime.length_list encTerm).comp
      (poly_cqTerms.comp (hcq.comp (ComputableInPolyTime.fst _ _)))
  have bMaxQ : ComputableInPolyTime (fun b : (EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables =>
      b.2.1.2) eBase encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))
  -- Unwind the 8 nested `anyWith` loops from inside out
  have hN1 : ComputableInPolyTime
      (fun q : ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × ℕ => q.2 + 1)
      e1 encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 1)
  have hStCap1 : ComputableInPolyTime
      (fun q : ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × ℕ =>
        powCapP q.1.1.1.2.1.2 q.1.2.1.2 (q.1.1.2.1.atoms.length * (q.2 + 1))) e1 encUnary :=
    poly_powCapP.comp (((bP.comp (ComputableInPolyTime.fst _ _)).prod
      (bMaxQ.comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.unary_mul' (bK.comp (ComputableInPolyTime.fst _ _)) hN1))
  have h7 := ComputableInPolyTime.anyWith h8 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hStCap1.comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e6 encUnary))))))))
  have h6 := ComputableInPolyTime.anyWith h7 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hStCap1.comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst e5 encUnary)))))))
  have hHCap1 : ComputableInPolyTime
      (fun q : ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × ℕ =>
        powCapP q.1.1.1.2.1.2 (q.2 + 1) q.1.1.2.1.atoms.length) e1 encUnary :=
    poly_powCapP.comp (((bP.comp (ComputableInPolyTime.fst _ _)).prod hN1).prod
      (bK.comp (ComputableInPolyTime.fst _ _)))
  have h5 := ComputableInPolyTime.anyWith h6 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hHCap1.comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e4 encUnary))))))
  have h4 := ComputableInPolyTime.anyWith h5 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hHCap1.comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst e3 encUnary)))))
  have hTermCap1 : ComputableInPolyTime
      (fun q : ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × ℕ =>
        powCapP q.1.1.1.2.1.2 (q.2 + 1) (cqTerms q.1.1.2.1).length) e1 encUnary :=
    poly_powCapP.comp (((bP.comp (ComputableInPolyTime.fst _ _)).prod hN1).prod
      (bTermsLen.comp (ComputableInPolyTime.fst _ _)))
  have h3 := ComputableInPolyTime.anyWith h4 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hTermCap1.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst e2 encUnary))))
  have hMsCap1 : ComputableInPolyTime
      (fun q : ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × ℕ =>
        powCapP q.1.1.1.2.1.2
          (numMS q.1.1.1.2.2.2.2.1.length (satTwoM q.1.1.1.1.1.2.concepts.length q.1.1.1.2.1.2)
            (satTwoN q.1.1.1.1.1.2.roles.length q.1.1.1.2.1.2))
          (q.2 + 1)) e1 encUnary :=
    poly_powCapP.comp (((bP.comp (ComputableInPolyTime.fst _ _)).prod
      (bM.comp (ComputableInPolyTime.fst _ _))).prod hN1)
  have h2 := ComputableInPolyTime.anyWith h3 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hMsCap1.comp (ComputableInPolyTime.fst e1 encUnary)))
  have hParCap1 : ComputableInPolyTime
      (fun q : ((EvalCQCtx × (CQ × List (ℕ × ℕ))) × PrecompTables) × ℕ =>
        powCapP q.1.1.1.2.1.2 (q.2 + 1 + 1) (q.2 + 1)) e1 encUnary :=
    poly_powCapP.comp (((bP.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.unary_add' hN1 (ComputableInPolyTime.const 1))).prod hN1)
  have h1 := ComputableInPolyTime.anyWith h2 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hParCap1)
  have h0 := ComputableInPolyTime.anyWith h1 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) bK)
        (ComputableInPolyTime.const 1)))
  exact (h0.comp hBase).of_enc_eq fun _ => rfl

theorem poly_evalUCQB :
    ComputableInPolyTime
      (fun p : EvalCQCtx × (UCQ × List (ℕ × ℕ)) =>
        evalUCQB p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2
          p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2.1 p.2.2)
      (encPair encEvalCQCtx (encPair encUCQ (encList (encPair encNat encNat)))) encBool := by
  let eIn := encPair encEvalCQCtx (encPair encUCQ (encList (encPair encNat encNat)))
  have hctx : ComputableInPolyTime (fun p : EvalCQCtx × (UCQ × List (ℕ × ℕ)) => p.1)
      eIn encEvalCQCtx := ComputableInPolyTime.fst _ _
  have huq : ComputableInPolyTime (fun p : EvalCQCtx × (UCQ × List (ℕ × ℕ)) => p.2.1)
      eIn encUCQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have henv : ComputableInPolyTime (fun p : EvalCQCtx × (UCQ × List (ℕ × ℕ)) => p.2.2)
      eIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hbot := ComputableInPolyTime.bitsGetDWithInput (poly_ecSt.comp hctx)
    (ComputableInPolyTime.const 0) false
  have hinner : ComputableInPolyTime
      (fun q : (EvalCQCtx × List (ℕ × ℕ)) × CQ =>
        evalCQB q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.1.1 q.1.1.2.1.2
          q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2 q.2 q.1.2)
      (encPair (encPair encEvalCQCtx (encList (encPair encNat encNat))) encCQ) encBool :=
    poly_evalCQB.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.snd _ _).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
  have hany := ComputableInPolyTime.anyWith hinner (hctx.prod henv) huq
  exact (ComputableInPolyTime.bool_or' hbot hany).of_enc_eq fun _ => rfl

end Papers.arxiv_2203_09361
