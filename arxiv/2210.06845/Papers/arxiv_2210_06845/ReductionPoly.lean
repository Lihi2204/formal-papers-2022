/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.Reduction

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Tactic.Linarith

/-!
# Section 5.2 Polynomial-Time Construction of `qcspToHomExt`

This module proves the polynomial-time computability part of Claim `claim:cw-bound`
(`main-homocliquewidth.tex:818-861`) of Ganian, Hamm, Korchemna, Okrasa, and Simonov
(`arXiv:2210.06845`):

* **`RedSetup.computableInPolyTime_qcspToHomExt`**: for fixed target data `S : RedSetup F i q` and
  enumeration `eV : V ≃ Fin rV`, `S.qcspToHomExt` is computable in polynomial time on deterministic
  multi-tape Turing machines (`ComputableInPolyTime S.qcspToHomExt encTableCSP
  (encHomExtInst V (encOfEquivFin eV))`).
-/

public section

open Cslib.Complexity Cslib.Logic.PL Function PaperLib PaperLib.Computability
open PaperLib.SimpleGraph Set Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

private lemma computableInPolyTime_unary_decide_le {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (a x ≤ b x)) encIn encBool := by
  open ComputableInPolyTime in
  refine (unary_beq (unary_sub' ha hb) (const 0)).of_enc_eq fun x ↦ ?_
  by_cases h : a x ≤ b x
  · simp [h, Nat.sub_eq_zero_of_le h]
  · have hne : a x - b x ≠ 0 := by omega
    simp [h, hne]

private lemma computableInPolyTime_unary_decide_lt {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (a x < b x)) encIn encBool := by
  open ComputableInPolyTime in
  refine (computableInPolyTime_unary_decide_le (unary_add' ha (const 1)) hb).of_enc_eq fun x ↦ ?_
  by_cases h : a x < b x <;> simp [h]

private lemma computableInPolyTime_clauseVars :
    ComputableInPolyTime clauseVars
      (encConstraint (encList (encList encNat)) encNat) (encList encNat) := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  have hSing : ComputableInPolyTime (fun c : Constraint (List (List ℕ)) ℕ ↦ [c])
      encC encTableCSP :=
    (id' (encIn := encC)).cons' (const [] : ComputableInPolyTime _ encC encTableCSP)
  exact (SAT.computableInPolyTime_distinctVars.comp
    ((CSP.computableInPolyTime_varCNF encRel encNat).comp hSing)).of_enc_eq fun c ↦ by
    dsimp only [Function.comp_apply]
    rw [CSP.distinctVars_varCNF]
    simp [CSP.distinctVars, CSP.vars, clauseVars_eq_selectDistinct]

private lemma computableInPolyTime_satTuplesAt (B len : ℕ) :
    ComputableInPolyTime (fun c ↦ satTuplesAt B len (clauseVars c) c)
      (encConstraint (encList (encList encNat)) encNat)
      (encList (encList encNat)) := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  have hc_vars := computableInPolyTime_clauseVars
  have hc_scope : ComputableInPolyTime Constraint.scope encC (encList encNat) :=
    encConstraint_scope_polyTime id'
  have hc_rel : ComputableInPolyTime Constraint.rel encC encRel :=
    encConstraint_rel_polyTime id'
  have hmf := @mapFilterConst (List ℕ) (Constraint (List (List ℕ)) ℕ)
    (encList encNat) encC (List ℕ) (tupleList B len)
    (fun c ds ↦ decide ((c.scope.map fun x ↦ ds.getD ((clauseVars c).idxOf x) 0) ∈ c.rel))
    (fun _ ds ↦ ds)
    (fun ds _ ↦ by
      have hproj : ComputableInPolyTime
          (fun c : Constraint (List (List ℕ)) ℕ ↦
            c.scope.map fun x ↦ ds.getD ((clauseVars c).idxOf x) 0)
          encC (encList encNat) :=
        mapWith
          (listGetDWithInput (const ds) (idxOfWithInput (fst _ _) (snd _ _)) 0)
          hc_vars hc_scope
      exact decide_mem hc_rel hproj)
    (fun ds _ ↦ const ds)
  exact hmf.of_enc_eq fun c ↦
    congrArg (encList (encList encNat)) (by simp [satTuplesAt_eq_filter])

private lemma computableInPolyTime_satTuplesBounded (B : ℕ) :
    ∀ r : ℕ,
      ComputableInPolyTime (satTuplesBounded B r)
        (encConstraint (encList (encList encNat)) encNat)
        (encList (encList encNat))
  | 0 => by
      open ComputableInPolyTime in
      exact ((unary_beq ((length_list encNat).comp computableInPolyTime_clauseVars) (const 0)).ite'
        (computableInPolyTime_satTuplesAt B 0) (const [])).of_enc_eq fun _ ↦ rfl
  | r + 1 => by
      open ComputableInPolyTime in
      exact ((unary_beq ((length_list encNat).comp computableInPolyTime_clauseVars)
          (const (r + 1))).ite'
        (computableInPolyTime_satTuplesAt B (r + 1))
        (computableInPolyTime_satTuplesBounded B r)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_distinctVars_csp :
    ComputableInPolyTime (CSP.distinctVars (Rel := List (List ℕ)) (V := ℕ))
      encTableCSP (encList encNat) := by
  open ComputableInPolyTime in
  exact (SAT.computableInPolyTime_distinctVars.comp
    (CSP.computableInPolyTime_varCNF (encList (encList encNat)) encNat)).of_enc_eq fun _ ↦ by
    simp

private lemma computableInPolyTime_denseRelabel :
    ComputableInPolyTime (CSP.denseRelabel (Rel := List (List ℕ)) (V := ℕ))
      encTableCSP encTableCSP := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  have hdvars := computableInPolyTime_distinctVars_csp
  have hbody : ComputableInPolyTime
      (fun p : List ℕ × Constraint (List (List ℕ)) ℕ ↦
        (⟨p.2.rel, p.2.scope.map fun a ↦ p.1.idxOf a⟩ : Constraint (List (List ℕ)) ℕ))
      (encPair (encList encNat) encC) (encConstraint encRel encUnary) :=
    encConstraint_mk_polyTime
      (encConstraint_rel_polyTime (snd _ _))
      (mapWith (idxOfWithInput (fst _ _) (snd _ _)) (fst _ _)
        (encConstraint_scope_polyTime (snd _ _)))
  have hunary : ComputableInPolyTime (CSP.denseRelabel (Rel := List (List ℕ)) (V := ℕ))
      encTableCSP (encCSP encRel encUnary) :=
    (mapWith hbody hdvars (id' (encIn := encTableCSP))).of_enc_eq fun F ↦
      congrArg (encCSP encRel encUnary) (by
        dsimp [CSP.denseRelabel, CSP.relabel]
        exact List.map_congr_left fun c _ ↦ by cases c; rfl)
  exact ((CSP.computableInPolyTime_unary_to_binary encRel).comp hunary).of_enc_eq fun _ ↦ rfl

namespace RedSetup

section PolyTime

variable {V : Type} {H : _root_.SimpleGraph V}
  {F : SymmFactorization (ofSimpleGraph H)} {i : Fin F.m} {q : ℕ}
  (S : RedSetup F i q)

private lemma computableInPolyTime_actVB (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) :
    ComputableInPolyTime (S.actVB s k d)
      (encConstraint (encList (encList encNat)) encNat) encBool := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  have hxc_len := (length_list encNat).comp computableInPolyTime_clauseVars
  have hst := computableInPolyTime_satTuplesBounded S.B q
  have hp_len := (length_list (encList encNat)).comp hst
  have hc1 := computableInPolyTime_unary_decide_lt (const s.1) hxc_len
  have hc2 := computableInPolyTime_unary_decide_lt (const k.1) hp_len
  have hc3 := computableInPolyTime_unary_decide_le hp_len (const (S.B ^ q))
  have hent := listGetDWithInput (listGetDWithInput hst (const k.1) ([] : List ℕ))
    (const s.1) (0 : ℕ)
  have hc4 : ComputableInPolyTime
      (fun c : Constraint (List (List ℕ)) ℕ ↦
        (List.finRange S.B).any fun y ↦
          ((((satTuplesBounded S.B q c).getD k.1 []).getD s.1 0) == y.1) &&
            @decide (S.eI d ∈ (S.sigEquiv y).1) (Classical.propDecidable _))
      encC encBool :=
    anyConst (List.finRange S.B) fun y _ ↦
      bool_and.comp ((ComputableInPolyTime.beq hent (const y.1)).prod
        (const (@decide (S.eI d ∈ (S.sigEquiv y).1) (Classical.propDecidable _))))
  exact (bool_and.comp
    ((bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_actUB (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI) :
    ComputableInPolyTime (S.actUB s k d)
      (encConstraint (encList (encList encNat)) encNat) encBool := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  have hxc_len := (length_list encNat).comp computableInPolyTime_clauseVars
  have hst := computableInPolyTime_satTuplesBounded S.B q
  have hp_len := (length_list (encList encNat)).comp hst
  have hc1 := computableInPolyTime_unary_decide_lt (const s.1) hxc_len
  have hc2 := computableInPolyTime_unary_decide_lt (const k.1) hp_len
  have hc3 := computableInPolyTime_unary_decide_le hp_len (const (S.B ^ q))
  have hent := listGetDWithInput (listGetDWithInput hst (const k.1) ([] : List ℕ))
    (const s.1) (0 : ℕ)
  have hc4 : ComputableInPolyTime
      (fun c : Constraint (List (List ℕ)) ℕ ↦
        (List.finRange S.B).any fun y ↦
          ((((satTuplesBounded S.B q c).getD k.1 []).getD s.1 0) == y.1) &&
            @decide (S.eI d ∈ sigSet S.Hi (S.sigEquiv y).1) (Classical.propDecidable _))
      encC encBool :=
    anyConst (List.finRange S.B) fun y _ ↦
      bool_and.comp ((ComputableInPolyTime.beq hent (const y.1)).prod
        (const (@decide (S.eI d ∈ sigSet S.Hi (S.sigEquiv y).1) (Classical.propDecidable _))))
  exact (bool_and.comp
    ((bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_iterEdges0B :
    ComputableInPolyTime S.iterEdges0B
      (encConstraint (encList (encList encNat)) encNat)
      (encList (encPair encNat encNat)) := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  let encE := encPair encNat encNat
  have hpVal : ComputableInPolyTime
      (fun c : Constraint (List (List ℕ)) ℕ ↦
        min (satTuplesBounded S.B q c).length (S.B ^ q))
      encC encUnary :=
    unary_min.comp (((length_list (encList encNat)).comp
      (computableInPolyTime_satTuplesBounded S.B q)).prod (const (S.B ^ q)))
  have hor : ComputableInPolyTime _ encC (encList encE) :=
    flatMapConst (List.finRange (S.B ^ q + 1)) fun p₀ _ ↦
      (unary_beq hpVal (const p₀.1)).ite'
        (const ((List.finRange (S.nOr p₀)).flatMap fun u₁ ↦
          (List.finRange (S.nOr p₀)).filterMap fun u₂ ↦
            if @decide ((S.orGad p₀).graph.Adj (S.eOr p₀ u₁) (S.eOr p₀ u₂))
              (Classical.propDecidable _) then
              some (0 * S.stride + u₁.1, 0 * S.stride + u₂.1)
            else none))
        (const [])
  have himp : ComputableInPolyTime _ encC (encList encE) :=
    flatMapConst (List.finRange (S.B ^ q + 1)) fun p₀ _ ↦
    (unary_beq hpVal (const p₀.1)).ite'
      (flatMapConst (List.finRange q) fun s _ ↦
        flatMapConst (List.finRange (S.B ^ q)) fun k _ ↦
          flatMapConst (List.finRange S.rI) fun d _ ↦ by
            let t := S.tripleIdx s k d
            have hvPart : ComputableInPolyTime
                (fun c : Constraint (List (List ℕ)) ℕ ↦
                  if hkp : k.1 < p₀.1 then
                    if S.actVB s k d c then
                      (List.finRange (S.nAllV d)).flatMap fun x ↦
                        (List.finRange (S.nAllV d)).filterMap fun y ↦
                          if @decide ((S.impV d).graph.Adj (S.eAllV d x) (S.eAllV d y))
                            (Classical.propDecidable _) then
                            some (S.embedImpV 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllV d x),
                                  S.embedImpV 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllV d y))
                          else none
                    else []
                  else [])
                encC (encList encE) := by
              by_cases hkp : k.1 < p₀.1
              · simp only [hkp, ↓reduceDIte]
                exact (S.computableInPolyTime_actVB s k d).ite'
                  (const _) (const [])
              · simp only [hkp, ↓reduceDIte]
                exact const []
            have huPart : ComputableInPolyTime
                (fun c : Constraint (List (List ℕ)) ℕ ↦
                  if hkp : k.1 < p₀.1 then
                    if S.actUB s k d c then
                      (List.finRange (S.nAllU d)).flatMap fun x ↦
                        (List.finRange (S.nAllU d)).filterMap fun y ↦
                          if @decide ((S.impU d).graph.Adj (S.eAllU d x) (S.eAllU d y))
                            (Classical.propDecidable _) then
                            some (S.embedImpU 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllU d x),
                                  S.embedImpU 0 p₀ ⟨k.1, hkp⟩ t d (S.eAllU d y))
                          else none
                    else []
                  else [])
                encC (encList encE) := by
              by_cases hkp : k.1 < p₀.1
              · simp only [hkp, ↓reduceDIte]
                exact (S.computableInPolyTime_actUB s k d).ite'
                  (const _) (const [])
              · simp only [hkp, ↓reduceDIte]
                exact const []
            exact (listAppend encE).comp (hvPart.prod huPart))
      (const [])
  exact ((listAppend encE).comp (hor.prod himp)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_iterPre0B {rV : ℕ} (eV : V ≃ Fin rV) :
    ComputableInPolyTime S.iterPre0B
      (encConstraint (encList (encList encNat)) encNat)
      (encList (encPair encNat (encOfEquivFin eV))) := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  let encP := encPair encNat (encOfEquivFin eV)
  have hpVal : ComputableInPolyTime
      (fun c : Constraint (List (List ℕ)) ℕ ↦
        min (satTuplesBounded S.B q c).length (S.B ^ q))
      encC encUnary :=
    unary_min.comp (((length_list (encList encNat)).comp
      (computableInPolyTime_satTuplesBounded S.B q)).prod (const (S.B ^ q)))
  have hor : ComputableInPolyTime _ encC (encList encP) :=
    flatMapConst (List.finRange (S.B ^ q + 1)) fun p₀ _ ↦
      (unary_beq hpVal (const p₀.1)).ite'
        (const ((List.finRange (S.nOr p₀)).filterMap fun u ↦
          ((S.orGad p₀).precolor (S.eOr p₀ u)).map fun col ↦ (0 * S.stride + u.1, col)))
        (const [])
  have himp : ComputableInPolyTime _ encC (encList encP) :=
    flatMapConst (List.finRange (S.B ^ q + 1)) fun p₀ _ ↦
    (unary_beq hpVal (const p₀.1)).ite'
      (flatMapConst (List.finRange q) fun s _ ↦
        flatMapConst (List.finRange (S.B ^ q)) fun k _ ↦
          flatMapConst (List.finRange S.rI) fun d _ ↦
            let t := S.tripleIdx s k d
            let vList : List (ℕ × V) :=
              (List.finRange (S.nIntV d)).filterMap fun u ↦
                ((S.impV d).precolor (S.eIntV d u).1).map fun col ↦
                  (0 * S.stride + S.intVOff t u.1, col)
            let uList : List (ℕ × V) :=
              (List.finRange (S.nIntU d)).filterMap fun u ↦
                ((S.impU d).precolor (S.eIntU d u).1).map fun col ↦
                  (0 * S.stride + S.intUOff t u.1, col)
            let hvCond := bool_and.comp
              ((ComputableInPolyTime.const (decide (k.1 < p₀.1))).prod
                (S.computableInPolyTime_actVB s k d))
            let huCond := bool_and.comp
              ((ComputableInPolyTime.const (decide (k.1 < p₀.1))).prod
                (S.computableInPolyTime_actUB s k d))
            (listAppend encP).comp
              ((hvCond.ite' (ComputableInPolyTime.const vList)
                  (ComputableInPolyTime.const [])).prod
                (huCond.ite' (ComputableInPolyTime.const uList)
                  (ComputableInPolyTime.const []))))
      (ComputableInPolyTime.const [])
  exact ((listAppend encP).comp (hor.prod himp)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_buildMainHomExtB {rV : ℕ} (eV : V ≃ Fin rV) :
    ComputableInPolyTime S.buildMainHomExtB encTableCSP
      (encHomExtInst V (encOfEquivFin eV)) := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  let encE := encPair encNat encNat
  let encV := encOfEquivFin eV
  let encP := encPair encNat encV
  have hm_u : ComputableInPolyTime (fun φ' : CSP (List (List ℕ)) ℕ ↦ φ'.length)
      encTableCSP encUnary :=
    length_list encC
  have hn_u : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦ φ'.distinctVars.length)
      encTableCSP encUnary :=
    (length_list encNat).comp computableInPolyTime_distinctVars_csp
  have hL_u : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦
        φ'.length * (φ'.distinctVars.length * S.rI + 1))
      encTableCSP encUnary :=
    unary_mul' hm_u (unary_add' (unary_mul' hn_u (const S.rI)) (const 1))
  have hLstr_u : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦
        φ'.length * (φ'.distinctVars.length * S.rI + 1) * S.stride)
      encTableCSP encUnary :=
    unary_mul' hL_u (const S.stride)
  have hverts : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦
        List.range (φ'.length * (φ'.distinctVars.length * S.rI + 1) * S.stride))
      encTableCSP (encList encNat) :=
    (mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true)
      (range.comp hLstr_u)).of_enc_eq fun φ' ↦ by
      dsimp only [Function.comp_apply]
      rw [List.map_id']
  have hcAt : ComputableInPolyTime
      (fun p : CSP (List (List ℕ)) ℕ × ℕ ↦ p.1.getD (p.2 % p.1.length) ⟨[], []⟩)
      (encPair encTableCSP encUnary) encC :=
    listGetDWithInput (fst _ _)
      (unary_mod' (snd _ _) (hm_u.comp (fst _ _))) (⟨[], []⟩ : Constraint (List (List ℕ)) ℕ)
  have hjShift : ComputableInPolyTime
      (fun p : CSP (List (List ℕ)) ℕ × ℕ ↦ p.2 * S.stride)
      (encPair encTableCSP encUnary) encNat :=
    unary_to_binary.comp (unary_mul' (snd _ _) (const S.stride))
  have hintraE : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦
        (List.range (φ'.length * (φ'.distinctVars.length * S.rI + 1))).flatMap fun j ↦
          (S.iterEdges0B (φ'.getD (j % φ'.length) ⟨[], []⟩)).map fun e ↦
            (j * S.stride + e.1, j * S.stride + e.2))
      encTableCSP (encList encE) := by
    refine flatMapWithInput (range.comp hL_u) ?_
    have he0 := S.computableInPolyTime_iterEdges0B.comp hcAt
    exact mapWith
      ((binary_add.comp ((fst encNat encE).prod ((snd encNat encE).fst'))).prod
        (binary_add.comp ((fst encNat encE).prod ((snd encNat encE).snd'))))
      hjShift he0
  have hcrossE : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦
        S.crossEdgesB φ' (φ'.length * (φ'.distinctVars.length * S.rI + 1)))
      encTableCSP (encList encE) := by
    refine (flatMapWithInput (range.comp hL_u) ?_).of_enc_eq fun _ ↦ rfl
    let encIn1 := encPair encTableCSP encUnary
    refine flatMapWithInput (range.comp (hL_u.comp (fst encTableCSP encUnary))) ?_
    let encIn2 := encPair encIn1 encUnary
    have hφ : ComputableInPolyTime (fun p : (CSP (List (List ℕ)) ℕ × ℕ) × ℕ ↦ p.1.1)
        encIn2 encTableCSP := (fst _ _).fst'
    have hj1 : ComputableInPolyTime (fun p : (CSP (List (List ℕ)) ℕ × ℕ) × ℕ ↦ p.1.2)
        encIn2 encUnary := (fst _ _).snd'
    have hj2 : ComputableInPolyTime (fun p : (CSP (List (List ℕ)) ℕ × ℕ) × ℕ ↦ p.2)
        encIn2 encUnary := snd _ _
    have hc1 := hcAt.comp (hφ.prod hj1)
    have hc2 := hcAt.comp (hφ.prod hj2)
    have hcv1 := computableInPolyTime_clauseVars.comp hc1
    have hcv2 := computableInPolyTime_clauseVars.comp hc2
    refine (computableInPolyTime_unary_decide_lt hj1 hj2).ite' ?_ (const [])
    refine flatMapConst (List.finRange q) fun s₁ _ ↦
      flatMapConst (List.finRange (S.B ^ q)) fun k₁ _ ↦
        flatMapConst (List.finRange S.rI) fun d₁ _ ↦ ?_
    refine ((S.computableInPolyTime_actVB s₁ k₁ d₁).comp hc1).ite' ?_ (const [])
    refine flatMapConst (List.finRange q) fun s₂ _ ↦
      flatMapConst (List.finRange (S.B ^ q)) fun k₂ _ ↦
        flatMapConst (List.finRange S.rI) fun d₂ _ ↦ ?_
    have hcond := bool_and.comp
      (((S.computableInPolyTime_actUB s₂ k₂ d₂).comp hc2).prod
        (ComputableInPolyTime.beq
          (listGetDWithInput hcv1 (const s₁.1) (0 : ℕ))
          (listGetDWithInput hcv2 (const s₂.1) (0 : ℕ))))
    have hv1 := unary_to_binary.comp
      (unary_add' (unary_mul' hj1 (const S.stride))
        (const (S.vOff (S.tripleIdx s₁ k₁ d₁))))
    have hv2 := unary_to_binary.comp
      (unary_add' (unary_mul' hj2 (const S.stride))
        (const (S.uOff (S.tripleIdx s₂ k₂ d₂))))
    have hnilE :
        ComputableInPolyTime (fun _ : (CSP (List (List ℕ)) ℕ × ℕ) × ℕ ↦ ([] : List (ℕ × ℕ)))
          encIn2 (encList encE) := const []
    exact hcond.ite' ((hv1.prod hv2).cons' hnilE) hnilE
  have hpre : ComputableInPolyTime
      (fun φ' : CSP (List (List ℕ)) ℕ ↦
        (List.range (φ'.length * (φ'.distinctVars.length * S.rI + 1))).flatMap fun j ↦
          (S.iterPre0B (φ'.getD (j % φ'.length) ⟨[], []⟩)).map fun p ↦
            (j * S.stride + p.1, p.2))
      encTableCSP (encList encP) := by
    refine flatMapWithInput (range.comp hL_u) ?_
    have hp0 := (S.computableInPolyTime_iterPre0B eV).comp hcAt
    exact mapWith
      ((binary_add.comp ((fst encNat encP).prod ((snd encNat encP).fst'))).prod
        ((snd encNat encP).snd'))
      hjShift hp0
  have hgraph := encGraph_mk_polyTime hverts ((listAppend encE).comp (hintraE.prod hcrossE))
  exact (encHomExtInst_mk_polyTime V encV hgraph hpre).of_enc_eq fun _ ↦
    congrArg (encHomExtInst V encV) rfl

/-- **Polynomial-Time Computability of `qcspToHomExt`**: for fixed target data `S` and finite
enumeration `eV : V ≃ Fin rV`, `S.qcspToHomExt` runs in polynomial time on multi-tape Turing
machines. -/
theorem computableInPolyTime_qcspToHomExt {rV : ℕ} (eV : V ≃ Fin rV) :
    ComputableInPolyTime S.qcspToHomExt encTableCSP (encHomExtInst V (encOfEquivFin eV)) := by
  open ComputableInPolyTime in
  let encRel := encList (encList encNat)
  let encC := encConstraint encRel encNat
  let encOut := encHomExtInst V (encOfEquivFin eV)
  have hGuardLen : ComputableInPolyTime
      (fun φ : CSP (List (List ℕ)) ℕ ↦ !(φ.all fun c ↦ decide (c.scope.length ≤ q)))
      encTableCSP encBool :=
    bool_not.comp (allWith
      (computableInPolyTime_unary_decide_le
        ((length_list encNat).comp (encConstraint_scope_polyTime (snd encBool encC)))
        (const q))
      (const true) id')
  have hEmpty : ComputableInPolyTime (fun φ : CSP (List (List ℕ)) ℕ ↦ φ.isEmpty)
      encTableCSP encBool :=
    listIsEmpty' encC
  have hNumVars : ComputableInPolyTime
      (fun φ : CSP (List (List ℕ)) ℕ ↦ φ.distinctVars.length == 0)
      encTableCSP encBool :=
    unary_beq ((length_list encNat).comp computableInPolyTime_distinctVars_csp) (const 0)
  have hAllNil : ComputableInPolyTime
      (fun φ : CSP (List (List ℕ)) ℕ ↦ φ.all fun c ↦ decide ([] ∈ c.rel))
      encTableCSP encBool :=
    allWith
      (decide_mem (encConstraint_rel_polyTime (snd encBool encC)) (const ([] : List ℕ)))
      (const true) id'
  have hdense := computableInPolyTime_denseRelabel
  have hSatGuardB : ComputableInPolyTime
      (fun φ : CSP (List (List ℕ)) ℕ ↦
        !(φ.denseRelabel.all fun c ↦ !(satTuplesBounded S.B q c).isEmpty))
      encTableCSP encBool :=
    bool_not.comp ((allWith
      (bool_not.comp ((listIsEmpty' (encList encNat)).comp
        ((computableInPolyTime_satTuplesBounded S.B q).comp (snd encBool encC))))
      (const true) id').comp hdense)
  have hMain := (S.computableInPolyTime_buildMainHomExtB eV).comp hdense
  let fB (φ : CSP (List (List ℕ)) ℕ) : HomExtInst V :=
    if !(φ.all fun c ↦ decide (c.scope.length ≤ q)) then
      S.noInst
    else if φ.isEmpty then
      emptyHomExtInst V
    else if φ.distinctVars.length == 0 then
      if φ.all fun c ↦ decide ([] ∈ c.rel) then emptyHomExtInst V else S.noInst
    else if !(φ.denseRelabel.all fun c ↦ !(satTuplesBounded S.B q c).isEmpty) then
      S.noInst
    else
      S.buildMainHomExtB φ.denseRelabel
  have hfB : ComputableInPolyTime fB encTableCSP encOut :=
    hGuardLen.ite' (const S.noInst)
      (hEmpty.ite' (const (emptyHomExtInst V))
        (hNumVars.ite'
          (hAllNil.ite' (const (emptyHomExtInst V)) (const S.noInst))
          (hSatGuardB.ite' (const S.noInst) hMain)))
  refine hfB.of_enc_eq fun φ ↦ congrArg encOut ?_
  have hn : φ.distinctVars.length = φ.numVars := CSP.length_distinctVars φ
  dsimp only [fB]
  rw [hn]
  by_cases hlen : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true
  · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : φ.isEmpty = true
    · simp [hemp, S.qcspToHomExt_of_isEmpty hlen hemp]
    · rw [Bool.not_eq_true] at hemp
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      by_cases hnv : (φ.numVars == 0) = true
      · simp only [hnv, ↓reduceIte]
        by_cases hnil : (φ.all fun c ↦ decide ([] ∈ c.rel)) = true
        · simp [hnil, S.qcspToHomExt_of_numVars_zero_sat hlen hemp hnv hnil]
        · rw [Bool.not_eq_true] at hnil
          simp [hnil, S.qcspToHomExt_of_numVars_zero_unsat hlen hemp hnv hnil]
      · rw [Bool.not_eq_true] at hnv
        simp only [hnv, Bool.false_eq_true, ↓reduceIte]
        have hall' : ∀ c ∈ φ.denseRelabel, c.scope.length ≤ q := by
          rw [CSP.all_length_le_denseRelabel]
          rw [List.all_eq_true] at hlen
          exact fun c hc ↦ of_decide_eq_true (hlen c hc)
        have hall_sat : (φ.denseRelabel.all fun c ↦ !(satTuplesBounded S.B q c).isEmpty) =
            (φ.denseRelabel.all fun c ↦ !(satTuples S.B c).isEmpty) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          exact forall₂_congr fun c hc ↦ by rw [satTuplesBounded_eq_satTuples (hall' c hc)]
        rw [hall_sat]
        by_cases hsat : (φ.denseRelabel.all fun c ↦ !(satTuples S.B c).isEmpty) = true
        · simp [hsat, S.qcspToHomExt_of_main hlen hemp hnv hsat, S.buildMainHomExtB_eq hall']
        · rw [Bool.not_eq_true] at hsat
          simp [hsat, S.qcspToHomExt_of_unsat_clause hlen hemp hnv hsat]
  · rw [Bool.not_eq_true] at hlen
    simp [hlen, S.qcspToHomExt_of_not_all_le hlen]

end PolyTime

end RedSetup

end Papers.arxiv_2210_06845
