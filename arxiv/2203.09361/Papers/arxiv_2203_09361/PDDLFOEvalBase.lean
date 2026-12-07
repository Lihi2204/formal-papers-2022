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

public import Papers.arxiv_2203_09361.PDDLDatalogEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Full FO-Rule Stratified Evaluator and Well-Formedness

This module provides the polynomial-time (in the padded universe budget `P`) building blocks used
by `PDDLFOUpper.lean` to place polynomial-step full FO-rule PDDL planning (`polyStepPDDLFOPlan`) in
`EXP`:
- field projections for `PDDLFORule`, `PDDLFODomain`, and `PDDLFOTask`,
- `foFreeVarsSubB` and `foPredsAndStrataOkB` via linear-step bit-level formula traversals,
- `pddlFOWellFormedB` with `pddlFOWellFormedB_iff` and `poly_pddlFOWellFormedB`,
- `pddlFOGroundUniverse` and `evalFODatalogB` with `poly_evalFODatalogB` and
  `evalFODatalogB_iff_derivedModel`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Polynomial-Time Projections for `PDDLFORule`, `PDDLFODomain`, `PDDLFOTask` -/

private theorem poly_forule_unpack :
    ComputableInPolyTime (fun r : PDDLFORule => (r.headPred, (r.headVars, r.body)))
      encPDDLFORule (encPair encPredSym (encPair (encList encNat) encFOFormula)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_forule_headPred :
    ComputableInPolyTime PDDLFORule.headPred encPDDLFORule encPredSym :=
  ((ComputableInPolyTime.fst _ _).comp poly_forule_unpack).of_enc_eq fun _ => rfl

theorem poly_forule_headVars :
    ComputableInPolyTime PDDLFORule.headVars encPDDLFORule (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp poly_forule_unpack)).of_enc_eq fun _ => rfl

theorem poly_forule_body :
    ComputableInPolyTime PDDLFORule.body encPDDLFORule encFOFormula :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp poly_forule_unpack)).of_enc_eq fun _ => rfl

private theorem poly_fodom_unpack :
    ComputableInPolyTime
      (fun d : PDDLFODomain =>
        (d.basePreds, (d.derPreds, (d.actions, (d.rules, (d.numStrata, d.strataTable))))))
      encPDDLFODomain
      (encPair (encList encPredSym)
        (encPair (encList encPredSym)
          (encPair (encList encPDDLAction)
            (encPair (encList encPDDLFORule)
              (encPair encNat (encList (encPair encPredSym encNat))))))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_fodom_basePreds :
    ComputableInPolyTime PDDLFODomain.basePreds encPDDLFODomain (encList encPredSym) :=
  ((ComputableInPolyTime.fst _ _).comp poly_fodom_unpack).of_enc_eq fun _ => rfl

theorem poly_fodom_derPreds :
    ComputableInPolyTime PDDLFODomain.derPreds encPDDLFODomain (encList encPredSym) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp poly_fodom_unpack)).of_enc_eq fun _ => rfl

theorem poly_fodom_actions :
    ComputableInPolyTime PDDLFODomain.actions encPDDLFODomain (encList encPDDLAction) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp poly_fodom_unpack))).of_enc_eq fun _ => rfl

theorem poly_fodom_rules :
    ComputableInPolyTime PDDLFODomain.rules encPDDLFODomain (encList encPDDLFORule) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp poly_fodom_unpack)))).of_enc_eq fun _ => rfl

theorem poly_fodom_numStrata :
    ComputableInPolyTime PDDLFODomain.numStrata encPDDLFODomain encNat :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp poly_fodom_unpack))))).of_enc_eq fun _ => rfl

theorem poly_fodom_strataTable :
    ComputableInPolyTime PDDLFODomain.strataTable encPDDLFODomain
      (encList (encPair encPredSym encNat)) :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp poly_fodom_unpack))))).of_enc_eq fun _ => rfl

theorem poly_fodom_stratum :
    ComputableInPolyTime (fun p : PDDLFODomain × PredSym => p.1.stratum p.2)
      (encPair encPDDLFODomain encPredSym) encNat := by
  let eIn := encPair encPDDLFODomain encPredSym
  have htab : ComputableInPolyTime (fun p : PDDLFODomain × PredSym => p.1.strataTable)
      eIn (encList (encPair encPredSym encNat)) :=
    poly_fodom_strataTable.comp (ComputableInPolyTime.fst encPDDLFODomain encPredSym)
  have hfind : ComputableInPolyTime
      (fun p : PDDLFODomain × PredSym => p.1.strataTable.find? fun entry => entry.1 == p.2)
      eIn (encOption (encPair encPredSym encNat)) :=
    ComputableInPolyTime.findWithInput (test := fun p entry => entry.1 == p.2) htab
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encPredSym encNat).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd encPDDLFODomain encPredSym).comp (ComputableInPolyTime.fst _ _)))
  have hmap : ComputableInPolyTime
      (fun p : PDDLFODomain × PredSym =>
        (p.1.strataTable.find? fun entry => entry.1 == p.2).map Prod.snd)
      eIn (encOption encNat) :=
    ComputableInPolyTime.optionMapWithInput (f := fun _ entry => entry.2) hfind
      ((ComputableInPolyTime.snd encPredSym encNat).comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.optionGetDWithInput hmap
    (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun p => by
      congr 1
      dsimp only [PDDLFODomain.stratum_def]
      cases p.1.strataTable.find? fun entry => entry.1 == p.2 <;> rfl

private theorem poly_fotask_unpack :
    ComputableInPolyTime
      (fun t : PDDLFOTask => (t.domain, (t.objs, (t.init, t.goal))))
      encPDDLFOTask
      (encPair encPDDLFODomain (encPair (encList encNat) (encPair encState encFOFormula))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_fotask_domain : ComputableInPolyTime PDDLFOTask.domain encPDDLFOTask encPDDLFODomain :=
  (ComputableInPolyTime.fst _ _).comp poly_fotask_unpack

theorem poly_fotask_objs : ComputableInPolyTime PDDLFOTask.objs encPDDLFOTask (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp poly_fotask_unpack

theorem poly_fotask_init : ComputableInPolyTime PDDLFOTask.init encPDDLFOTask encState :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp poly_fotask_unpack

theorem poly_fotask_goal : ComputableInPolyTime PDDLFOTask.goal encPDDLFOTask encFOFormula :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp poly_fotask_unpack

/-! ### Bit-Level Free-Variable Check `foFreeVarsSubB` -/

private theorem length_encList_cons_sum {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = 2 * (l.map fun x => (enc x).length).sum + l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, ih, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

/-- Check at bit level whether an encoded `Term` has no free variables outside `hvBits ∪ bv`. -/
@[expose]
def termVarOkBits (par : List (List Bool) × List (List Bool)) (tb : List Bool) : Bool :=
  if tb.getD 0 false then true
  else
    let vb := tb.drop 1
    par.1.contains vb || par.2.contains vb

/-- One step of the bit-level stack checker for `φ.freeVars ⊆ headVars.toFinset`. -/
@[expose]
def foFreeVarsStep (hvBits : List (List Bool))
    (st : Bool × List (List (List Bool) × List Bool)) :
    Bool × List (List (List Bool) × List Bool) :=
  match st.2 with
  | [] => st
  | (bv, fb) :: rest =>
    let hd4 := fb.take 4
    let body := fb.drop 4
    if hd4 == [false, false, false, false] || hd4 == [false, false, false, true] then (st.1, rest)
    else if hd4 == [false, false, true, false] then
      (st.1 && (splitFrames (dropFrame body)).all (fun a => termVarOkBits (hvBits, bv) a), rest)
    else if hd4 == [false, false, true, true] then
      (st.1 && termVarOkBits (hvBits, bv) (unframe body) &&
        termVarOkBits (hvBits, bv) (dropFrame body), rest)
    else if hd4 == [false, true, false, false] then
      (st.1, (bv, body) :: rest)
    else if hd4 == [false, true, false, true] || hd4 == [false, true, true, false] then
      (st.1, (bv, unframe body) :: (bv, dropFrame body) :: rest)
    else if hd4 == [false, true, true, true] || hd4 == [true, false, false, false] then
      (st.1, (unframe body :: bv, dropFrame body) :: rest)
    else (false, rest)

/-- Check in polynomial time whether `φ.freeVars ⊆ headVars.toFinset`. -/
@[expose]
def foFreeVarsSubB (headVars : List ℕ) (φ : FOFormula) : Bool :=
  ((foFreeVarsStep (headVars.map encNat))^[(encFOFormula φ).length]
    (true, [([], encFOFormula φ)])).1

private theorem termVarOkBits_eq (hv bv : List ℕ) (t : Term) :
    termVarOkBits (hv.map encNat, bv.map encNat) (encTerm t) = true ↔
      t.vars ⊆ hv.toFinset ∪ bv.toFinset := by
  cases t with
  | const c =>
    have htc : encTerm (.const c) = true :: encNat c := rfl
    rw [htc]; simp [termVarOkBits, Term.vars_eq2]
  | var v =>
    have htv : encTerm (.var v) = false :: encNat v := rfl
    rw [htv]
    simp only [termVarOkBits, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, Bool.or_eq_true, List.contains_iff_mem, List.mem_map,
      Term.vars_eq1, Finset.singleton_subset_iff, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · left; rwa [encNat.injective h] at hx
      · right; rwa [encNat.injective h] at hx
    · rintro (h | h)
      · exact Or.inl ⟨v, h, rfl⟩
      · exact Or.inr ⟨v, h, rfl⟩

private theorem foFreeVarsStep_nil (hvBits : List (List Bool)) (b : Bool) (n : ℕ) :
    (foFreeVarsStep hvBits)^[n] (b, []) = (b, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa [foFreeVarsStep] using ih

private theorem foFreeVarsStep_spec (hv : List ℕ) (φ : FOFormula) (b : Bool)
    (bv : List ℕ) (rest : List (List (List Bool) × List Bool)) :
    (foFreeVarsStep (hv.map encNat))^[foSize φ] (b, (bv.map encNat, encFOFormula φ) :: rest) =
      (b && decide (φ.freeVars ⊆ hv.toFinset ∪ bv.toFinset), rest) := by
  induction φ generalizing b bv rest with
  | top =>
    simp [foSize_eq1, foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq1,
      FOFormula.freeVars_eq1]
  | bot =>
    simp [foSize_eq2, foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq2,
      FOFormula.freeVars_eq2]
  | atom a =>
    have ha : encFOFormula (.atom a) = false :: false :: true :: false :: encAtom a := rfl
    rw [ha]
    simp only [foSize_eq3, Function.iterate_one, foFreeVarsStep, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
    have hd : dropFrame (encAtom a) = encList encBits (a.args.map encTerm) := by
      have h1 : dropFrame (encAtom a) = encList encTerm a.args := dropFrame_frame_append _ _
      rw [h1]
      induction a.args with
      | nil => rfl
      | cons t ts ih => simp [encList_cons, ih]
    change (b && (splitFrames (dropFrame (encAtom a))).all
      (fun x => termVarOkBits (hv.map encNat, bv.map encNat) x), rest) = _
    rw [hd, splitFrames_encList]
    congr 2
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    rw [FOFormula.freeVars_eq3]
    constructor
    · intro h v hvMem
      rw [Atom.mem_vars_iff] at hvMem
      have htv := h (encTerm (.var v)) (List.mem_map_of_mem hvMem)
      exact (termVarOkBits_eq hv bv (.var v)).mp htv (by simp [Term.vars_eq1])
    · intro h tb htb
      rcases List.mem_map.mp htb with ⟨t, ht, rfl⟩
      rw [termVarOkBits_eq]
      intro v hvMem
      apply h
      cases t with
      | const _ => simp [Term.vars_eq2] at hvMem
      | var w =>
        simp only [Term.vars_eq1, Finset.mem_singleton] at hvMem
        subst hvMem
        exact (Atom.mem_vars_iff a v).mpr ht
  | eq t₁ t₂ =>
    have he : encFOFormula (.eq t₁ t₂) =
        false :: false :: true :: true :: encPair encTerm encTerm (t₁, t₂) := rfl
    rw [he]
    simp only [foSize_eq4, Function.iterate_one, foFreeVarsStep, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
    change (b && termVarOkBits (hv.map encNat, bv.map encNat)
        (unframe (encPair encTerm encTerm (t₁, t₂))) &&
      termVarOkBits (hv.map encNat, bv.map encNat)
        (dropFrame (encPair encTerm encTerm (t₁, t₂))), rest) = _
    have hu : unframe (encPair encTerm encTerm (t₁, t₂)) = encTerm t₁ := unframe_frame_append _ _
    have hd : dropFrame (encPair encTerm encTerm (t₁, t₂)) = encTerm t₂ :=
      dropFrame_frame_append _ _
    rw [hu, hd, Bool.and_assoc]
    congr 2
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
    simp only [FOFormula.freeVars_eq4, Finset.union_subset_iff, termVarOkBits_eq]
  | not φ ih =>
    simp only [foSize_eq5, Function.iterate_succ_apply]
    have h0 : foFreeVarsStep (hv.map encNat) (b, (bv.map encNat, encFOFormula (.not φ)) :: rest) =
        (b, (bv.map encNat, encFOFormula φ) :: rest) := by
      simp [foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq5]
    rw [h0, ih, FOFormula.freeVars_eq5]
  | and φ ψ ih1 ih2 =>
    simp only [foSize_eq6, show foSize φ + foSize ψ + 1 = foSize ψ + (foSize φ + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0 : foFreeVarsStep (hv.map encNat)
        (b, (bv.map encNat, encFOFormula (.and φ ψ)) :: rest) =
        (b, (bv.map encNat, encFOFormula φ) :: (bv.map encNat, encFOFormula ψ) :: rest) := by
      simp [foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq6]
    rw [h0, ih1, ih2]
    congr 1; rw [Bool.and_assoc]; congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq]
    simp only [FOFormula.freeVars_eq6, Finset.union_subset_iff]
  | or φ ψ ih1 ih2 =>
    simp only [foSize_eq7, show foSize φ + foSize ψ + 1 = foSize ψ + (foSize φ + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0 : foFreeVarsStep (hv.map encNat)
        (b, (bv.map encNat, encFOFormula (.or φ ψ)) :: rest) =
        (b, (bv.map encNat, encFOFormula φ) :: (bv.map encNat, encFOFormula ψ) :: rest) := by
      simp [foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq7]
    rw [h0, ih1, ih2]
    congr 1; rw [Bool.and_assoc]; congr 1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq]
    simp only [FOFormula.freeVars_eq7, Finset.union_subset_iff]
  | ex v φ ih =>
    simp only [foSize_eq8, Function.iterate_succ_apply]
    have h0 : foFreeVarsStep (hv.map encNat)
        (b, (bv.map encNat, encFOFormula (.ex v φ)) :: rest) =
        (b, ((v :: bv).map encNat, encFOFormula φ) :: rest) := by
      simp [foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq8]
    rw [h0, ih (bv := v :: bv)]
    congr 2; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    rw [FOFormula.freeVars_eq8]
    simp only [List.toFinset_cons, Finset.subset_iff, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, List.mem_toFinset]
    constructor
    · intro h x ⟨hxv, hx⟩
      rcases h hx with hx' | rfl | hx'
      · exact Or.inl hx'
      · exact False.elim (hxv rfl)
      · exact Or.inr hx'
    · intro h x hx
      by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · rcases h ⟨hxv, hx⟩ with hx' | hx'
        · exact Or.inl hx'
        · exact Or.inr (Or.inr hx')
  | all v φ ih =>
    simp only [foSize_eq9, Function.iterate_succ_apply]
    have h0 : foFreeVarsStep (hv.map encNat)
        (b, (bv.map encNat, encFOFormula (.all v φ)) :: rest) =
        (b, ((v :: bv).map encNat, encFOFormula φ) :: rest) := by
      simp [foFreeVarsStep, encFOFormula_def, mkEnc_def, serializeFO_eq9]
    rw [h0, ih (bv := v :: bv)]
    congr 2; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    rw [FOFormula.freeVars_eq9]
    simp only [List.toFinset_cons, Finset.subset_iff, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, List.mem_toFinset]
    constructor
    · intro h x ⟨hxv, hx⟩
      rcases h hx with hx' | rfl | hx'
      · exact Or.inl hx'
      · exact False.elim (hxv rfl)
      · exact Or.inr hx'
    · intro h x hx
      by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · rcases h ⟨hxv, hx⟩ with hx' | hx'
        · exact Or.inl hx'
        · exact Or.inr (Or.inr hx')

theorem foFreeVarsSubB_iff (hv : List ℕ) (φ : FOFormula) :
    foFreeVarsSubB hv φ = true ↔ φ.freeVars ⊆ hv.toFinset := by
  unfold foFreeVarsSubB
  have hle := foSize_le_encLen φ
  have hsp := foFreeVarsStep_spec hv φ true [] []
  rw [List.map_nil] at hsp
  rw [show (encFOFormula φ).length = ((encFOFormula φ).length - foSize φ) + foSize φ by omega,
    Function.iterate_add_apply, hsp, foFreeVarsStep_nil]
  simp

private theorem poly_termVarOkBits :
    ComputableInPolyTime
      (fun q : (List (List Bool) × List (List Bool)) × List Bool => termVarOkBits q.1 q.2)
      (encPair (encPair (encList encBits) (encList encBits)) encBits) encBool := by
  have hpar := ComputableInPolyTime.fst (encPair (encList encBits) (encList encBits)) encBits
  have htb := ComputableInPolyTime.snd (encPair (encList encBits) (encList encBits)) encBits
  have hh := ComputableInPolyTime.bitsGetDWithInput htb
    (ComputableInPolyTime.const (encOut := encUnary) 0) false
  have hvb := ComputableInPolyTime.bitsDropWithInput htb
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have h1 := poly_list_contains
    ((ComputableInPolyTime.fst (encList encBits) (encList encBits)).comp hpar) hvb
  have h2 := poly_list_contains
    ((ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp hpar) hvb
  exact (ComputableInPolyTime.ite hh (ComputableInPolyTime.const (encOut := encBool) true)
    (ComputableInPolyTime.bool_or' h1 h2)).of_enc_eq fun q => by
      congr 1

private theorem poly_foFreeVarsStep :
    ComputableInPolyTime
      (fun q : List (List Bool) × (Bool × List (List (List Bool) × List Bool)) =>
        foFreeVarsStep q.1 q.2)
      (encPair (encList encBits) (encPair encBool (encList (encPair (encList encBits) encBits))))
      (encPair encBool (encList (encPair (encList encBits) encBits))) := by
  let eFr := encPair (encList encBits) encBits
  let eSt := encPair encBool (encList eFr)
  have hhv := ComputableInPolyTime.fst (encList encBits) eSt
  have hst := ComputableInPolyTime.snd (encList encBits) eSt
  have hb := (ComputableInPolyTime.fst encBool (encList eFr)).comp hst
  have hstk := (ComputableInPolyTime.snd encBool (encList eFr)).comp hst
  have hemp := (ComputableInPolyTime.listIsEmpty' eFr).comp hstk
  have hfr := ComputableInPolyTime.listHeadDWithInput hstk
    (ComputableInPolyTime.const (([] : List (List Bool)), ([] : List Bool)))
  have hrest := (ComputableInPolyTime.listTail eFr).comp hstk
  have hbv := (ComputableInPolyTime.fst (encList encBits) encBits).comp hfr
  have hfb := (ComputableInPolyTime.snd (encList encBits) encBits).comp hfr
  have hhd4 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 4)
  have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 4)
  have hu := ComputableInPolyTime.unframe.comp hbody
  have hd := ComputableInPolyTime.dropFrame.comp hbody
  have hPar := hhv.prod hbv
  have hAtomOk := ComputableInPolyTime.allWith
    (test := fun q : (List (List Bool) × List (List Bool)) × List Bool => termVarOkBits q.1 q.2)
    poly_termVarOkBits hPar (computableInPolyTime_splitFrames.comp hd)
  have hEqOk := ComputableInPolyTime.bool_and'
    (poly_termVarOkBits.comp (hPar.prod hu)) (poly_termVarOkBits.comp (hPar.prod hd))
  have hconsFr := ComputableInPolyTime.cons eFr
  have hconsBits := ComputableInPolyTime.cons encBits
  have hbv' := hconsBits.comp (hu.prod hbv)
  have hDis :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, false, false]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, false, true])))
      (hb.prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, true, false]))
      ((ComputableInPolyTime.bool_and' hb hAtomOk).prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, true, true]))
      ((ComputableInPolyTime.bool_and' hb hEqOk).prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, false, false]))
      (hb.prod (hconsFr.comp ((hbv.prod hbody).prod hrest))) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, false, true]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, true, false])))
      (hb.prod (hconsFr.comp
        ((hbv.prod hu).prod (hconsFr.comp ((hbv.prod hd).prod hrest))))) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, true, true]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [true, false, false, false])))
      (hb.prod (hconsFr.comp ((hbv'.prod hd).prod hrest))) <|
    (ComputableInPolyTime.const false).prod hrest
  exact (ComputableInPolyTime.ite hemp hst hDis).of_enc_eq fun q => by
    congr 1
    rcases q with ⟨hv, ⟨b, stk⟩⟩
    cases stk with
    | nil => rfl
    | cons fr rest =>
      rcases fr with ⟨bv, fb⟩
      simp only [Function.comp_apply, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons]
      unfold foFreeVarsStep
      by_cases h1 :
          (fb.take 4 == [false, false, false, false] ||
            fb.take 4 == [false, false, false, true]) = true
      · simp [h1]
      by_cases h2 : (fb.take 4 == [false, false, true, false]) = true
      · simp [h1, h2]
      by_cases h3 : (fb.take 4 == [false, false, true, true]) = true
      · simp [h1, h2, h3, Bool.and_assoc]
      by_cases h4 : (fb.take 4 == [false, true, false, false]) = true
      · simp [h1, h2, h3, h4]
      by_cases h5 :
          (fb.take 4 == [false, true, false, true] ||
            fb.take 4 == [false, true, true, false]) = true
      · simp [h1, h2, h3, h4, h5]
      by_cases h6 :
          (fb.take 4 == [false, true, true, true] ||
            fb.take 4 == [true, false, false, false]) = true
      · simp [h1, h2, h3, h4, h5, h6]
      simp [h1, h2, h3, h4, h5, h6]

theorem poly_foFreeVarsSubB :
    ComputableInPolyTime (fun p : List ℕ × FOFormula => foFreeVarsSubB p.1 p.2)
      (encPair (encList encNat) encFOFormula) encBool := by
  let eIn := encPair (encList encNat) encFOFormula
  let eFr := encPair (encList encBits) encBits
  let eSt := encPair encBool (encList eFr)
  have hhvBits : ComputableInPolyTime (fun p : List ℕ × FOFormula => p.1.map encNat)
      eIn (encList encBits) :=
    (ComputableInPolyTime.of_eq (f := fun l : List ℕ => l.map encNat)
      (encIn := encList encNat) (encOut := encList encBits) fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp [encList_cons, ih]).comp
      (ComputableInPolyTime.fst (encList encNat) encFOFormula)
  have hφBits : ComputableInPolyTime (fun p : List ℕ × FOFormula => encFOFormula p.2)
      eIn encBits :=
    (ComputableInPolyTime.of_eq (f := fun φ : FOFormula => encFOFormula φ)
      (encIn := encFOFormula) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd (encList encNat) encFOFormula)
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := eIn) (encPar := encList encBits) (encState := eSt)
    (par := fun p => p.1.map encNat)
    (count := fun p => (encFOFormula p.2).length)
    (init := fun p => (true, [(([] : List (List Bool)), encFOFormula p.2)]))
    (step := foFreeVarsStep)
    hhvBits (ComputableInPolyTime.length_bits.comp hφBits)
    ((ComputableInPolyTime.const true).prod
      ((ComputableInPolyTime.cons eFr).comp
        (((ComputableInPolyTime.const ([] : List (List Bool))).prod hφBits).prod
          (ComputableInPolyTime.const ([] : List (List (List Bool) × List Bool))))))
    poly_foFreeVarsStep
    (invariant := fun p i st =>
      st.2.length ≤ i + 1 ∧
      ∀ fr ∈ st.2, (fr.1.map List.length).sum + fr.1.length + fr.2.length ≤
        (encFOFormula p.2).length)
    (fun p => by simp)
    (fun p i st _ ⟨hlen, hfr⟩ => by
      rcases st with ⟨b, stk⟩
      cases stk with
      | nil => exact ⟨by simp [foFreeVarsStep], fun _ h => nomatch h⟩
      | cons fr rest =>
        rcases fr with ⟨bv, fb⟩
        have hcur := hfr (bv, fb) List.mem_cons_self
        dsimp only at hcur
        have hrest : ∀ x ∈ rest,
            (x.1.map List.length).sum + x.1.length + x.2.length ≤ (encFOFormula p.2).length :=
          fun x hx => hfr x (List.mem_cons_of_mem _ hx)
        have hud := unframe_dropFrame_len (fb.drop 4)
        have hdrop : (fb.drop 4).length ≤ fb.length := by simp
        simp only [foFreeVarsStep, List.length_cons] at hlen ⊢
        split_ifs with h1 h2 h3 h4 h5 h6
        all_goals simp only [List.length_cons, List.mem_cons]
        · exact ⟨by omega, hrest⟩
        · exact ⟨by omega, hrest⟩
        · exact ⟨by omega, hrest⟩
        · refine ⟨by omega, ?_⟩
          rintro x (rfl | hx)
          · simp only; omega
          · exact hrest x hx
        · refine ⟨by omega, ?_⟩
          rintro x (rfl | rfl | hx)
          · simp only; omega
          · simp only; omega
          · exact hrest x hx
        · refine ⟨by omega, ?_⟩
          have hfb4 : 4 ≤ fb.length := by
            rcases Bool.or_eq_true_iff.mp h6 with hq | hq <;>
            · have htk : (fb.take 4).length = 4 := by
                have := congrArg List.length (beq_iff_eq.mp hq); simpa using this
              rw [List.length_take] at htk; omega
          have hdrop4 : (fb.drop 4).length = fb.length - 4 := List.length_drop
          rw [hdrop4] at hud
          rintro x (rfl | hx)
          · simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
          · exact hrest x hx
        · exact ⟨by omega, hrest⟩)
    (size := fun p => 16 * ((encFOFormula p.2).length + 2) ^ 2)
    (by
      refine ⟨fun N => 16 * (N + 2) ^ 2, by fun_prop, fun p => ?_⟩
      simp only [eIn, length_encPair]
      have hsub : (encFOFormula p.2).length ≤
          2 * (encList encNat p.1).length + 1 + (encFOFormula p.2).length := by omega
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
    (fun p i st hi ⟨hlen, hfr⟩ => by
      let M := (encFOFormula p.2).length
      have hsum : (st.2.map fun fr => (eFr fr).length).sum ≤ st.2.length * (4 * M + 2) := by
        have hle : ∀ fr ∈ st.2, (eFr fr).length ≤ 4 * M + 2 := by
          intro fr hmem
          have h1 := hfr fr hmem
          have h2 : (eFr fr).length =
              2 * (2 * (fr.1.map List.length).sum + fr.1.length) + 1 + fr.2.length := by
            simp only [eFr, length_encPair, encBits_apply, encList_bits_length]
          omega
        suffices hgen : ∀ l : List (List (List Bool) × List Bool),
            (∀ fr ∈ l, (eFr fr).length ≤ 4 * M + 2) →
            (l.map fun fr => (eFr fr).length).sum ≤ l.length * (4 * M + 2) from
          hgen st.2 hle
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hl a List.mem_cons_self
          have has := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          nlinarith
      have hlenM : st.2.length ≤ M + 1 := by omega
      have hmul : st.2.length * (4 * M + 2) ≤ (M + 1) * (4 * M + 2) :=
        Nat.mul_le_mul_right _ hlenM
      simp only [eSt, length_encPair, encBool_apply, List.length_singleton,
        length_encList_cons_sum (enc := eFr)]
      nlinarith)
  exact (ComputableInPolyTime.fst encBool (encList eFr)).comp hiter.1

/-! ### Bit-Level Predicate Signature and NNF-Polarity Stratification Check -/

/-- Bit-level stratum table lookup returning `0` when absent. -/
@[expose]
def stratumBits (tab : List (List Bool × ℕ)) (pb : List Bool) : ℕ :=
  ((tab.find? fun entry => entry.1 == pb).map Prod.snd).getD 0

private theorem stratumBits_eq (tab : List (PredSym × ℕ)) (p : PredSym) :
    stratumBits (tab.map fun e => (encPredSym e.1, e.2)) (encPredSym p) =
      match tab.find? (fun e => e.1 == p) with
      | some (_, k) => k
      | none => 0 := by
  unfold stratumBits
  induction tab with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    have hbeq : (encPredSym e.1 == encPredSym p) = (e.1 == p) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun h => encPredSym.injective h, congrArg encPredSym⟩
    rw [hbeq]
    cases h : (e.1 == p)
    · simpa using ih
    · simp

/-- One step of the bit-level checker for `φ.preds ⊆ allPreds` and NNF stratification. -/
@[expose]
def foPredsStrataStep (par : List (List Bool) × (ℕ × List (List Bool × ℕ)))
    (st : Bool × List (Bool × List Bool)) : Bool × List (Bool × List Bool) :=
  match st.2 with
  | [] => st
  | (pol, fb) :: rest =>
    let hd4 := fb.take 4
    let body := fb.drop 4
    if hd4 == [false, false, false, false] || hd4 == [false, false, false, true] ||
        hd4 == [false, false, true, true] then
      (st.1, rest)
    else if hd4 == [false, false, true, false] then
      let pb := unframe body
      let s := stratumBits par.2.2 pb
      let sOk := if pol then decide (s ≤ par.2.1) else decide (s < par.2.1)
      (st.1 && par.1.contains pb && sOk, rest)
    else if hd4 == [false, true, false, false] then
      (st.1, (!pol, body) :: rest)
    else if hd4 == [false, true, false, true] || hd4 == [false, true, true, false] then
      (st.1, (pol, unframe body) :: (pol, dropFrame body) :: rest)
    else if hd4 == [false, true, true, true] || hd4 == [true, false, false, false] then
      (st.1, (pol, dropFrame body) :: rest)
    else (false, rest)

/-- Check in polynomial time both `φ.preds ⊆ allPreds.toFinset` and NNF stratification against
`headStratum` using `strataTable`. -/
@[expose]
def foPredsAndStrataOkB (allPreds : List PredSym) (headStratum : ℕ)
    (strataTable : List (PredSym × ℕ)) (φ : FOFormula) : Bool :=
  let par := (allPreds.map encPredSym,
    (headStratum, strataTable.map fun e => (encPredSym e.1, e.2)))
  ((foPredsStrataStep par)^[(encFOFormula φ).length] (true, [(true, encFOFormula φ)])).1

private theorem foPredsStrataStep_nil
    (par : List (List Bool) × (ℕ × List (List Bool × ℕ))) (b : Bool) (n : ℕ) :
    (foPredsStrataStep par)^[n] (b, []) = (b, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa [foPredsStrataStep] using ih

private theorem foPredsStrataStep_spec (allPreds : List PredSym) (hs : ℕ)
    (tab : List (PredSym × ℕ)) (φ : FOFormula) (b pol : Bool)
    (rest : List (Bool × List Bool)) :
    let strat := fun p => match tab.find? (fun e => e.1 == p) with
      | some (_, k) => k | none => 0
    let par := (allPreds.map encPredSym, (hs, tab.map fun e => (encPredSym e.1, e.2)))
    (foPredsStrataStep par)^[foSize φ] (b, (pol, encFOFormula φ) :: rest) =
      (b && decide (φ.preds ⊆ allPreds.toFinset) &&
        decide (∀ qb ∈ φ.nnfPredOccs pol, if qb.2 then strat qb.1 ≤ hs else strat qb.1 < hs),
       rest) := by
  intro strat par
  induction φ generalizing b pol rest with
  | top =>
    simp [foSize_eq1, foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq1,
      FOFormula.preds_eq1, FOFormula.nnfPredOccs_eq1]
  | bot =>
    simp [foSize_eq2, foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq2,
      FOFormula.preds_eq2, FOFormula.nnfPredOccs_eq2]
  | eq t₁ t₂ =>
    have he : encFOFormula (.eq t₁ t₂) =
        false :: false :: true :: true :: encPair encTerm encTerm (t₁, t₂) := rfl
    rw [he]
    simp [foSize_eq4, foPredsStrataStep, FOFormula.preds_eq4, FOFormula.nnfPredOccs_eq4]
  | atom a =>
    have ha : encFOFormula (.atom a) = false :: false :: true :: false :: encAtom a := rfl
    rw [ha]
    simp only [foSize_eq3, Function.iterate_one, foPredsStrataStep, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
    have hu : unframe (encAtom a) = encPredSym a.pred := unframe_frame_append _ _
    change (b && (allPreds.map encPredSym).contains (unframe (encAtom a)) &&
      (if pol then decide (stratumBits par.2.2 (unframe (encAtom a)) ≤ hs)
       else decide (stratumBits par.2.2 (unframe (encAtom a)) < hs)), rest) = _
    rw [hu, stratumBits_eq]
    congr 3
    · rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map, decide_eq_true_eq]
      simp only [FOFormula.preds_eq3, Finset.singleton_subset_iff, List.mem_toFinset]
      exact ⟨fun ⟨x, hx, h⟩ => by rwa [encPredSym.injective h] at hx, fun h => ⟨a.pred, h, rfl⟩⟩
    · rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [FOFormula.nnfPredOccs_eq3, List.mem_singleton, forall_eq]
      cases pol <;> simp [strat]
  | not φ ih =>
    simp only [foSize_eq5, Function.iterate_succ_apply]
    have h0 : foPredsStrataStep par (b, (pol, encFOFormula (.not φ)) :: rest) =
        (b, (!pol, encFOFormula φ) :: rest) := by
      simp [foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq5]
    rw [h0, ih, FOFormula.preds_eq5, FOFormula.nnfPredOccs_eq5]
  | and φ ψ ih1 ih2 =>
    simp only [foSize_eq6, show foSize φ + foSize ψ + 1 = foSize ψ + (foSize φ + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0 : foPredsStrataStep par (b, (pol, encFOFormula (.and φ ψ)) :: rest) =
        (b, (pol, encFOFormula φ) :: (pol, encFOFormula ψ) :: rest) := by
      simp [foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq6]
    rw [h0, ih1, ih2]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [FOFormula.preds_eq6, FOFormula.nnfPredOccs_eq6, Finset.union_subset_iff,
      List.mem_append, or_imp, forall_and]
    tauto
  | or φ ψ ih1 ih2 =>
    simp only [foSize_eq7, show foSize φ + foSize ψ + 1 = foSize ψ + (foSize φ + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    have h0 : foPredsStrataStep par (b, (pol, encFOFormula (.or φ ψ)) :: rest) =
        (b, (pol, encFOFormula φ) :: (pol, encFOFormula ψ) :: rest) := by
      simp [foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq7]
    rw [h0, ih1, ih2]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [FOFormula.preds_eq7, FOFormula.nnfPredOccs_eq7, Finset.union_subset_iff,
      List.mem_append, or_imp, forall_and]
    tauto
  | ex v φ ih =>
    simp only [foSize_eq8, Function.iterate_succ_apply]
    have h0 : foPredsStrataStep par (b, (pol, encFOFormula (.ex v φ)) :: rest) =
        (b, (pol, encFOFormula φ) :: rest) := by
      simp [foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq8]
    rw [h0, ih, FOFormula.preds_eq8, FOFormula.nnfPredOccs_eq8]
  | all v φ ih =>
    simp only [foSize_eq9, Function.iterate_succ_apply]
    have h0 : foPredsStrataStep par (b, (pol, encFOFormula (.all v φ)) :: rest) =
        (b, (pol, encFOFormula φ) :: rest) := by
      simp [foPredsStrataStep, encFOFormula_def, mkEnc_def, serializeFO_eq9]
    rw [h0, ih, FOFormula.preds_eq9, FOFormula.nnfPredOccs_eq9]

theorem foPredsAndStrataOkB_iff (allPreds : List PredSym) (hs : ℕ)
    (tab : List (PredSym × ℕ)) (φ : FOFormula) :
    let strat := fun p => match tab.find? (fun e => e.1 == p) with
      | some (_, k) => k | none => 0
    foPredsAndStrataOkB allPreds hs tab φ = true ↔
      (φ.preds ⊆ allPreds.toFinset ∧
        ∀ qb ∈ φ.nnfPredOccs true, if qb.2 then strat qb.1 ≤ hs else strat qb.1 < hs) := by
  unfold foPredsAndStrataOkB
  dsimp only
  have hle := foSize_le_encLen φ
  rw [show (encFOFormula φ).length = ((encFOFormula φ).length - foSize φ) + foSize φ by omega,
    Function.iterate_add_apply, foPredsStrataStep_spec, foPredsStrataStep_nil]
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

private theorem poly_stratumBits :
    ComputableInPolyTime (fun q : List (List Bool × ℕ) × List Bool => stratumBits q.1 q.2)
      (encPair (encList (encPair encBits encNat)) encBits) encNat := by
  have htab := ComputableInPolyTime.fst (encList (encPair encBits encNat)) encBits
  have hpb := ComputableInPolyTime.snd (encList (encPair encBits encNat)) encBits
  have hfind : ComputableInPolyTime
      (fun q : List (List Bool × ℕ) × List Bool => q.1.find? fun entry => entry.1 == q.2)
      (encPair (encList (encPair encBits encNat)) encBits) (encOption (encPair encBits encNat)) :=
    ComputableInPolyTime.findWithInput (test := fun q entry => entry.1 == q.2) htab
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encBits encNat).comp (ComputableInPolyTime.snd _ _))
        (hpb.comp (ComputableInPolyTime.fst _ _)))
  have hmap : ComputableInPolyTime
      (fun q : List (List Bool × ℕ) × List Bool =>
        (q.1.find? fun entry => entry.1 == q.2).map Prod.snd)
      (encPair (encList (encPair encBits encNat)) encBits) (encOption encNat) :=
    ComputableInPolyTime.optionMapWithInput (f := fun _ entry => entry.2) hfind
      ((ComputableInPolyTime.snd encBits encNat).comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.optionGetDWithInput hmap
    (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun _ => rfl

private theorem poly_foPredsStrataStep :
    ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × List (List Bool × ℕ))) × (Bool × List (Bool × List Bool)) =>
        foPredsStrataStep q.1 q.2)
      (encPair (encPair (encList encBits) (encPair encNat (encList (encPair encBits encNat))))
        (encPair encBool (encList (encPair encBool encBits))))
      (encPair encBool (encList (encPair encBool encBits))) := by
  let ePar := encPair (encList encBits) (encPair encNat (encList (encPair encBits encNat)))
  let eFr := encPair encBool encBits
  let eSt := encPair encBool (encList eFr)
  have hpar := ComputableInPolyTime.fst ePar eSt
  have hst := ComputableInPolyTime.snd ePar eSt
  have hallP := (ComputableInPolyTime.fst _ _).comp hpar
  have hhs := (ComputableInPolyTime.fst encNat _).comp ((ComputableInPolyTime.snd _ _).comp hpar)
  have htab := (ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hpar)
  have hb := (ComputableInPolyTime.fst encBool (encList eFr)).comp hst
  have hstk := (ComputableInPolyTime.snd encBool (encList eFr)).comp hst
  have hemp := (ComputableInPolyTime.listIsEmpty' eFr).comp hstk
  have hfr := ComputableInPolyTime.listHeadDWithInput hstk
    (ComputableInPolyTime.const (false, ([] : List Bool)))
  have hrest := (ComputableInPolyTime.listTail eFr).comp hstk
  have hpol := (ComputableInPolyTime.fst encBool encBits).comp hfr
  have hfb := (ComputableInPolyTime.snd encBool encBits).comp hfr
  have hhd4 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 4)
  have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 4)
  have hu := ComputableInPolyTime.unframe.comp hbody
  have hd := ComputableInPolyTime.dropFrame.comp hbody
  have hPB := poly_list_contains hallP hu
  have hs := poly_stratumBits.comp (htab.prod hu)
  have hsLe : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × List (List Bool × ℕ))) × (Bool × List (Bool × List Bool)) =>
        decide
          (stratumBits q.1.2.2 (unframe ((q.2.2.headD (false, [])).2.drop 4)) ≤ q.1.2.1))
      (encPair ePar eSt) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hhs hs)).of_enc_eq
      fun _ => by
        congr 1; rw [Bool.eq_iff_iff]; simp
  have hsLt : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × List (List Bool × ℕ))) × (Bool × List (Bool × List Bool)) =>
        decide
          (stratumBits q.1.2.2 (unframe ((q.2.2.headD (false, [])).2.drop 4)) < q.1.2.1))
      (encPair ePar eSt) encBool :=
    (ComputableInPolyTime.binary_lt' hs hhs).of_enc_eq fun _ => rfl
  have hsOk := ComputableInPolyTime.ite hpol hsLe hsLt
  have hAtomOk := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hb hPB) hsOk
  have hconsFr := ComputableInPolyTime.cons eFr
  have hDis :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, false, false]))
          (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, false, true])))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, true, true])))
      (hb.prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, false, true, false]))
      (hAtomOk.prod hrest) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, false, false]))
      (hb.prod
        (hconsFr.comp (((ComputableInPolyTime.bool_not.comp hpol).prod hbody).prod hrest))) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, false, true]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, true, false])))
      (hb.prod (hconsFr.comp
        ((hpol.prod hu).prod (hconsFr.comp ((hpol.prod hd).prod hrest))))) <|
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [false, true, true, true]))
        (ComputableInPolyTime.beq hhd4 (ComputableInPolyTime.const [true, false, false, false])))
      (hb.prod (hconsFr.comp ((hpol.prod hd).prod hrest))) <|
    (ComputableInPolyTime.const false).prod hrest
  exact (ComputableInPolyTime.ite hemp hst hDis).of_enc_eq fun q => by
    congr 1
    rcases q with ⟨par, ⟨b, stk⟩⟩
    cases stk with
    | nil => rfl
    | cons fr rest =>
      rcases fr with ⟨pol, fb⟩
      simp only [Function.comp_apply, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons]
      unfold foPredsStrataStep
      by_cases h1 :
          (fb.take 4 == [false, false, false, false] ||
            fb.take 4 == [false, false, false, true] ||
            fb.take 4 == [false, false, true, true]) = true
      · simp [h1]
      by_cases h2 : (fb.take 4 == [false, false, true, false]) = true
      · simp [h1, h2]; rfl
      by_cases h3 : (fb.take 4 == [false, true, false, false]) = true
      · simp [h1, h2, h3]
      by_cases h4 :
          (fb.take 4 == [false, true, false, true] ||
            fb.take 4 == [false, true, true, false]) = true
      · simp [h1, h2, h3, h4]
      by_cases h5 :
          (fb.take 4 == [false, true, true, true] ||
            fb.take 4 == [true, false, false, false]) = true
      · simp [h1, h2, h3, h4, h5]
      simp [h1, h2, h3, h4, h5]

private theorem poly_encPredSymBits :
    ComputableInPolyTime (fun p : PredSym => encPredSym p) encPredSym encBits :=
  ComputableInPolyTime.of_eq (f := fun p : PredSym => encPredSym p)
    (encIn := encPredSym) (encOut := encBits) fun _ => rfl

theorem poly_foPredsAndStrataOkB :
    ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula =>
        foPredsAndStrataOkB q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encPredSym) encNat)
        (encList (encPair encPredSym encNat))) encFOFormula) encBool := by
  let eArg1 := encPair (encList encPredSym) encNat
  let eArg := encPair eArg1 (encList (encPair encPredSym encNat))
  let eIn := encPair eArg encFOFormula
  let ePar := encPair (encList encBits) (encPair encNat (encList (encPair encBits encNat)))
  let eFr := encPair encBool encBits
  let eSt := encPair encBool (encList eFr)
  have h1 : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula => q.1)
      eIn eArg :=
    ComputableInPolyTime.fst eArg encFOFormula
  have hallP : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula =>
        q.1.1.1.map encPredSym)
      eIn (encList encBits) :=
    ComputableInPolyTime.mapWith (encP := encUnit) (encA := encPredSym) (encB := encBits)
      (f := fun q : Unit × PredSym => encPredSym q.2)
      (poly_encPredSymBits.comp (ComputableInPolyTime.snd encUnit encPredSym))
      (ComputableInPolyTime.const (encOut := encUnit) ())
      ((ComputableInPolyTime.fst (encList encPredSym) encNat).comp
        ((ComputableInPolyTime.fst eArg1 (encList (encPair encPredSym encNat))).comp h1))
  have hhs : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula => q.1.1.2)
      eIn encNat :=
    (ComputableInPolyTime.snd (encList encPredSym) encNat).comp
      ((ComputableInPolyTime.fst eArg1 (encList (encPair encPredSym encNat))).comp h1)
  have hpairMap : ComputableInPolyTime
      (fun q : Unit × (PredSym × ℕ) => (encPredSym q.2.1, q.2.2))
      (encPair encUnit (encPair encPredSym encNat)) (encPair encBits encNat) :=
    (poly_encPredSymBits.comp
      ((ComputableInPolyTime.fst encPredSym encNat).comp
        (ComputableInPolyTime.snd encUnit (encPair encPredSym encNat)))).prod
      ((ComputableInPolyTime.snd encPredSym encNat).comp
        (ComputableInPolyTime.snd encUnit (encPair encPredSym encNat)))
  have htab : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula =>
        q.1.2.map fun e => (encPredSym e.1, e.2))
      eIn (encList (encPair encBits encNat)) :=
    ComputableInPolyTime.mapWith (encP := encUnit) (encA := encPair encPredSym encNat)
      (encB := encPair encBits encNat)
      (f := fun q : Unit × (PredSym × ℕ) => (encPredSym q.2.1, q.2.2))
      hpairMap (ComputableInPolyTime.const (encOut := encUnit) ())
      ((ComputableInPolyTime.snd eArg1 (encList (encPair encPredSym encNat))).comp h1)
  have hφBits : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula => encFOFormula q.2)
      eIn encBits :=
    (ComputableInPolyTime.of_eq (f := fun φ : FOFormula => encFOFormula φ)
      (encIn := encFOFormula) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd eArg encFOFormula)
  have hPar : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula =>
        (q.1.1.1.map encPredSym, (q.1.1.2, q.1.2.map fun e => (encPredSym e.1, e.2))))
      eIn ePar :=
    hallP.prod (hhs.prod htab)
  have hInit : ComputableInPolyTime
      (fun q : ((List PredSym × ℕ) × List (PredSym × ℕ)) × FOFormula =>
        (true, [(true, encFOFormula q.2)]))
      eIn eSt :=
    (ComputableInPolyTime.const (encOut := encBool) true).prod
      ((ComputableInPolyTime.cons eFr).comp
        (((ComputableInPolyTime.const (encOut := encBool) true).prod hφBits).prod
          (ComputableInPolyTime.const (encOut := encList eFr) [])))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := eIn) (encPar := ePar) (encState := eSt)
    (par := fun q => (q.1.1.1.map encPredSym, (q.1.1.2, q.1.2.map fun e => (encPredSym e.1, e.2))))
    (count := fun q => (encFOFormula q.2).length)
    (init := fun q => (true, [(true, encFOFormula q.2)]))
    (step := foPredsStrataStep)
    hPar (ComputableInPolyTime.length_bits.comp hφBits) hInit poly_foPredsStrataStep
    (invariant := fun q i st =>
      st.2.length ≤ i + 1 ∧ ∀ fr ∈ st.2, fr.2.length ≤ (encFOFormula q.2).length)
    (fun q => by simp)
    (fun q i st _ ⟨hlen, hfr⟩ => by
      rcases st with ⟨b, stk⟩
      cases stk with
      | nil => exact ⟨by simp [foPredsStrataStep], fun _ h => nomatch h⟩
      | cons fr rest =>
        rcases fr with ⟨pol, fb⟩
        have hcur := hfr (pol, fb) List.mem_cons_self
        dsimp only at hcur
        have hrest : ∀ x ∈ rest, x.2.length ≤ (encFOFormula q.2).length :=
          fun x hx => hfr x (List.mem_cons_of_mem _ hx)
        have hud := unframe_dropFrame_len (fb.drop 4)
        have hdrop : (fb.drop 4).length ≤ fb.length := by simp
        dsimp only [foPredsStrataStep]
        simp only [List.length_cons] at hlen
        by_cases h1 :
            (fb.take 4 == [false, false, false, false] ||
              fb.take 4 == [false, false, false, true] ||
              fb.take 4 == [false, false, true, true]) = true
        · simp only [h1, ↓reduceIte]; exact ⟨by omega, hrest⟩
        by_cases h2 : (fb.take 4 == [false, false, true, false]) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]; exact ⟨by omega, hrest⟩
        by_cases h3 : (fb.take 4 == [false, true, false, false]) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, List.length_cons, List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro x (rfl | hx)
          · simp only; omega
          · exact hrest x hx
        by_cases h4 :
            (fb.take 4 == [false, true, false, true] ||
              fb.take 4 == [false, true, true, false]) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4, List.length_cons,
            List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro x (rfl | rfl | hx)
          · simp only; omega
          · simp only; omega
          · exact hrest x hx
        by_cases h5 :
            (fb.take 4 == [false, true, true, true] ||
              fb.take 4 == [true, false, false, false]) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4, h5, List.length_cons,
            List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro x (rfl | hx)
          · simp only; omega
          · exact hrest x hx
        simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4, h5]
        exact ⟨by omega, hrest⟩)
    (size := fun q => 8 * ((encFOFormula q.2).length + 2) ^ 2)
    (by
      refine ⟨fun N => 8 * (N + 2) ^ 2, by fun_prop, fun q => ?_⟩
      simp only [eIn, length_encPair]
      exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2))
    (fun q i st hi ⟨hlen, hfr⟩ => by
      let M := (encFOFormula q.2).length
      have hsum : (st.2.map fun fr => (eFr fr).length).sum ≤ st.2.length * (M + 3) := by
        have hle : ∀ fr ∈ st.2, (eFr fr).length ≤ M + 3 := by
          intro fr hmem
          have h1 := hfr fr hmem
          have h2 : (eFr fr).length = 2 * 1 + 1 + fr.2.length := by
            simp only [eFr, length_encPair, encBool_apply, List.length_singleton, encBits_apply]
          omega
        suffices hgen : ∀ l : List (Bool × List Bool),
            (∀ fr ∈ l, (eFr fr).length ≤ M + 3) →
            (l.map fun fr => (eFr fr).length).sum ≤ l.length * (M + 3) from
          hgen st.2 hle
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hl a List.mem_cons_self
          have has := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          nlinarith
      have hlenM : st.2.length ≤ M + 1 := by omega
      have hmul : st.2.length * (M + 3) ≤ (M + 1) * (M + 3) :=
        Nat.mul_le_mul_right _ hlenM
      simp only [eSt, length_encPair, encBool_apply, List.length_singleton,
        length_encList_cons_sum (enc := eFr)]
      nlinarith)
  exact (ComputableInPolyTime.fst encBool (encList eFr)).comp hiter.1

/-! ### Boolean Well-Formedness Checker `pddlFOWellFormedB` -/

/-- Boolean checker for `PDDLFOTask.WellFormed`. -/
@[expose]
def pddlFOWellFormedB (t : PDDLFOTask) : Bool :=
  let Δ := t.domain
  (Δ.basePreds.all fun p => !Δ.derPreds.contains p) &&
  (Δ.actions.all fun a => a.effs.all fun e =>
    (e.add.all fun at_ => Δ.basePreds.contains at_.pred) &&
    (e.del.all fun at_ => Δ.basePreds.contains at_.pred)) &&
  (Δ.rules.all fun r => Δ.derPreds.contains r.headPred) &&
  (Δ.rules.all fun r => decide (r.headVars.length = r.headPred.arity)) &&
  (Δ.rules.all fun r => decide ((eraseDupsEq r.headVars).length = r.headVars.length)) &&
  (Δ.rules.all fun r => foFreeVarsSubB r.headVars r.body) &&
  (Δ.rules.all fun r =>
    foPredsAndStrataOkB (Δ.basePreds ++ Δ.derPreds) (Δ.stratum r.headPred) Δ.strataTable r.body) &&
  (Δ.rules.all fun r => decide (Δ.stratum r.headPred < Δ.numStrata)) &&
  (Δ.rules.all fun r => foConstsIn t.objs r.body) &&
  (t.init.all fun a => a.args.all fun c => t.objs.contains c) &&
  foConstsIn t.objs t.goal &&
  (t.init.all fun a => Δ.basePreds.contains a.pred)

private theorem eraseDupsEq_def (l : List ℕ) :
    eraseDupsEq l = l.eraseDupsBy (· == ·) := rfl

private theorem sublist_eraseDupsEq {l : List ℕ} : (eraseDupsEq l).Sublist l := by
  rw [eraseDupsEq_def]
  suffices ∀ n (l : List ℕ), l.length ≤ n → (l.eraseDupsBy (· == ·)).Sublist l from
    this l.length l le_rfl
  intro n; induction n with
  | zero => intro l hl; cases l <;> simp_all
  | succ m ih =>
    intro l hl; cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDupsBy_cons]
      have hlen : (as.filter fun b => decide ((b == a) = false)).length ≤ m := by
        have := List.length_filter_le (fun b => decide ((b == a) = false)) as
        simp only [List.length_cons] at hl; omega
      exact List.Sublist.cons_cons a ((ih _ hlen).trans List.filter_sublist)

private theorem nodup_iff_length_eraseDupsEq {l : List ℕ} :
    (eraseDupsEq l).length = l.length ↔ l.Nodup := by
  constructor
  · intro h
    rw [← List.Sublist.eq_of_length sublist_eraseDupsEq h]
    exact nodup_eraseDupsEq l
  · intro h
    have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup h
    have h2 : (eraseDupsEq l).toFinset = l.toFinset := by
      ext x; simp [mem_eraseDupsEq]
    have h3 : (eraseDupsEq l).toFinset.card = (eraseDupsEq l).length :=
      List.toFinset_card_of_nodup (nodup_eraseDupsEq l)
    rw [h2] at h3
    omega

theorem pddlFOWellFormedB_iff (t : PDDLFOTask) : pddlFOWellFormedB t = true ↔ t.WellFormed := by
  rw [PDDLFOTask.WellFormed_def, PDDLFODomain.WellFormed_def]
  unfold pddlFOWellFormedB
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, foConstsIn_iff, foFreeVarsSubB_iff,
    foPredsAndStrataOkB_iff, PDDLFODomain.stratum_def, PDDLFORule.consts_def,
    nodup_iff_length_eraseDupsEq, State.adom_def, Finset.subset_iff, List.mem_toFinset]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    refine ⟨⟨h1, h2, fun r hr => ⟨h3 r hr, h4 r hr, h5 r hr, ?_, ?_, ?_, ?_⟩⟩,
        fun r hr c hc => h9 r hr hc, ?_, fun c hc => h11 hc, h12⟩
    · intro v hv; exact h6 r hr hv
    · intro p hp; exact (h7 r hr).1 hp
    · exact decide_eq_true_eq.mp (h8 r hr)
    · exact (h7 r hr).2
    · intro c hc
      suffices hgen : ∀ l : List GroundAtom,
          (∀ a ∈ l, ∀ x ∈ a.args, x ∈ t.objs) →
          c ∈ l.foldr (fun a acc => a.args.toFinset ∪ acc) ∅ → c ∈ t.objs from
        hgen t.init h10 hc
      intro l hl hcL
      induction l with
      | nil => simp only [List.foldr_nil, Finset.notMem_empty] at hcL
      | cons a as ih =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset] at hcL
        rcases hcL with h | h
        · exact hl a List.mem_cons_self c h
        · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, fun r hr => (h3 r hr).1⟩, fun r hr => (h3 r hr).2.1⟩,
      fun r hr => (h3 r hr).2.2.1⟩, fun r hr v hv => (h3 r hr).2.2.2.1 hv⟩,
      fun r hr => ⟨fun p hp => (h3 r hr).2.2.2.2.1 hp, (h3 r hr).2.2.2.2.2.2⟩⟩,
      fun r hr => decide_eq_true_eq.mpr (h3 r hr).2.2.2.2.2.1⟩, fun r hr c hc => h4 r hr hc⟩,
      fun a ha c hc => ?_⟩, fun c hc => h6 hc⟩, h7⟩
    apply h5
    suffices hgen : ∀ l : List GroundAtom, ∀ a ∈ l, ∀ x ∈ a.args,
        x ∈ l.foldr (fun b acc => b.args.toFinset ∪ acc) ∅ from
      hgen t.init a ha c hc
    intro l
    induction l with
    | nil => intro _ hm; nomatch hm
    | cons b bs ih =>
      intro a hm x hx
      simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset]
      rcases List.mem_cons.mp hm with rfl | hb
      · exact Or.inl hx
      · exact Or.inr (ih a hb x hx)

private theorem poly_pddlFOWF_1_5 :
    ComputableInPolyTime
      (fun t : PDDLFOTask =>
        (t.domain.basePreds.all fun p => !t.domain.derPreds.contains p) &&
        (t.domain.actions.all fun a => a.effs.all fun e =>
          (e.add.all fun at_ => t.domain.basePreds.contains at_.pred) &&
          (e.del.all fun at_ => t.domain.basePreds.contains at_.pred)) &&
        (t.domain.rules.all fun r => t.domain.derPreds.contains r.headPred) &&
        (t.domain.rules.all fun r => decide (r.headVars.length = r.headPred.arity)) &&
        (t.domain.rules.all fun r => decide ((eraseDupsEq r.headVars).length = r.headVars.length)))
      encPDDLFOTask encBool := by
  have hDom : ComputableInPolyTime PDDLFOTask.domain encPDDLFOTask encPDDLFODomain :=
    poly_fotask_domain
  have hBase := poly_fodom_basePreds.comp hDom
  have hDer := poly_fodom_derPreds.comp hDom
  have hActs := poly_fodom_actions.comp hDom
  have hRules := poly_fodom_rules.comp hDom
  have h1 : ComputableInPolyTime
      (fun t : PDDLFOTask => t.domain.basePreds.all fun p => !t.domain.derPreds.contains p)
      encPDDLFOTask encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List PredSym × PredSym => !q.1.contains q.2)
      (ComputableInPolyTime.bool_not.comp
        (poly_list_contains (ComputableInPolyTime.fst (encList encPredSym) encPredSym)
          (ComputableInPolyTime.snd (encList encPredSym) encPredSym)))
      hDer hBase
  have hAddDel : ComputableInPolyTime
      (fun q : List PredSym × PDDLEffect =>
        (q.2.add.all fun at_ => q.1.contains at_.pred) &&
        (q.2.del.all fun at_ => q.1.contains at_.pred))
      (encPair (encList encPredSym) encPDDLEffect) encBool := by
    have hB := ComputableInPolyTime.fst (encList encPredSym) encPDDLEffect
    have hE := ComputableInPolyTime.snd (encList encPredSym) encPDDLEffect
    have hAt : ComputableInPolyTime
        (fun q : List PredSym × List Atom => q.2.all fun at_ => q.1.contains at_.pred)
        (encPair (encList encPredSym) (encList encAtom)) encBool :=
      ComputableInPolyTime.allWith (test := fun q : List PredSym × Atom => q.1.contains q.2.pred)
        (poly_list_contains (ComputableInPolyTime.fst (encList encPredSym) encAtom)
          (poly_atom_pred.comp (ComputableInPolyTime.snd (encList encPredSym) encAtom)))
        (ComputableInPolyTime.fst (encList encPredSym) (encList encAtom))
        (ComputableInPolyTime.snd (encList encPredSym) (encList encAtom))
    exact ComputableInPolyTime.bool_and'
      (hAt.comp (hB.prod (poly_eff_add.comp hE)))
      (hAt.comp (hB.prod (poly_eff_del.comp hE)))
  have hActOk : ComputableInPolyTime
      (fun q : List PredSym × PDDLAction => q.2.effs.all fun e =>
        (e.add.all fun at_ => q.1.contains at_.pred) &&
        (e.del.all fun at_ => q.1.contains at_.pred))
      (encPair (encList encPredSym) encPDDLAction) encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List PredSym × PDDLEffect =>
        (q.2.add.all fun at_ => q.1.contains at_.pred) &&
        (q.2.del.all fun at_ => q.1.contains at_.pred))
      hAddDel (ComputableInPolyTime.fst (encList encPredSym) encPDDLAction)
      (poly_action_effs.comp (ComputableInPolyTime.snd (encList encPredSym) encPDDLAction))
  have h2 : ComputableInPolyTime
      (fun t : PDDLFOTask => t.domain.actions.all fun a => a.effs.all fun e =>
        (e.add.all fun at_ => t.domain.basePreds.contains at_.pred) &&
        (e.del.all fun at_ => t.domain.basePreds.contains at_.pred))
      encPDDLFOTask encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List PredSym × PDDLAction => q.2.effs.all fun e =>
        (e.add.all fun at_ => q.1.contains at_.pred) &&
        (e.del.all fun at_ => q.1.contains at_.pred))
      hActOk hBase hActs
  have h3 : ComputableInPolyTime
      (fun t : PDDLFOTask => t.domain.rules.all fun r => t.domain.derPreds.contains r.headPred)
      encPDDLFOTask encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List PredSym × PDDLFORule => q.1.contains q.2.headPred)
      (poly_list_contains (ComputableInPolyTime.fst (encList encPredSym) encPDDLFORule)
        (poly_forule_headPred.comp (ComputableInPolyTime.snd (encList encPredSym) encPDDLFORule)))
      hDer hRules
  have hPredArity : ComputableInPolyTime PredSym.arity encPredSym encNat :=
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.of_eq (f := fun p : PredSym => (p.id, p.arity))
        (encIn := encPredSym) (encOut := encPair encNat encNat) fun _ => rfl)).of_enc_eq
      fun _ => rfl
  have hArEq : ComputableInPolyTime
      (fun q : Unit × PDDLFORule => decide (q.2.headVars.length = q.2.headPred.arity))
      (encPair encUnit encPDDLFORule) encBool :=
    (ComputableInPolyTime.beq
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          (poly_forule_headVars.comp (ComputableInPolyTime.snd encUnit encPDDLFORule))))
      (hPredArity.comp
        (poly_forule_headPred.comp (ComputableInPolyTime.snd encUnit encPDDLFORule)))).of_enc_eq
      fun _ => by congr 1
  have h4 := ComputableInPolyTime.allWith
    (test := fun q : Unit × PDDLFORule => decide (q.2.headVars.length = q.2.headPred.arity))
    hArEq (ComputableInPolyTime.const (encOut := encUnit) ()) hRules
  have hNodup : ComputableInPolyTime
      (fun q : Unit × PDDLFORule =>
        decide ((eraseDupsEq q.2.headVars).length = q.2.headVars.length))
      (encPair encUnit encPDDLFORule) encBool :=
    (ComputableInPolyTime.beq
      ((ComputableInPolyTime.length_list encNat).comp
        (poly_eraseDupsEq
          (poly_forule_headVars.comp (ComputableInPolyTime.snd encUnit encPDDLFORule))))
      ((ComputableInPolyTime.length_list encNat).comp
        (poly_forule_headVars.comp (ComputableInPolyTime.snd encUnit encPDDLFORule)))).of_enc_eq
      fun _ => by congr 1
  have h5 := ComputableInPolyTime.allWith
    (test := fun q : Unit × PDDLFORule =>
      decide ((eraseDupsEq q.2.headVars).length = q.2.headVars.length))
    hNodup (ComputableInPolyTime.const (encOut := encUnit) ()) hRules
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5

private theorem poly_pddlFOWF_6_12 :
    ComputableInPolyTime
      (fun t : PDDLFOTask =>
        (t.domain.rules.all fun r => foFreeVarsSubB r.headVars r.body) &&
        (t.domain.rules.all fun r =>
          foPredsAndStrataOkB (t.domain.basePreds ++ t.domain.derPreds)
            (t.domain.stratum r.headPred) t.domain.strataTable r.body) &&
        (t.domain.rules.all fun r => decide (t.domain.stratum r.headPred < t.domain.numStrata)) &&
        (t.domain.rules.all fun r => foConstsIn t.objs r.body) &&
        (t.init.all fun a => a.args.all fun c => t.objs.contains c) &&
        foConstsIn t.objs t.goal &&
        (t.init.all fun a => t.domain.basePreds.contains a.pred))
      encPDDLFOTask encBool := by
  have hDom := poly_fotask_domain
  have hRules := poly_fodom_rules.comp hDom
  let hR6 := poly_foFreeVarsSubB.comp
    ((poly_forule_headVars.comp (ComputableInPolyTime.snd encUnit encPDDLFORule)).prod
      (poly_forule_body.comp (ComputableInPolyTime.snd encUnit encPDDLFORule)))
  have h6 := ComputableInPolyTime.allWith
    hR6 (ComputableInPolyTime.const (encOut := encUnit) ()) hRules
  let hR7 := poly_foPredsAndStrataOkB.comp
    (((((ComputableInPolyTime.listAppend encPredSym).comp
        ((poly_fodom_basePreds.comp (ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule)).prod
          (poly_fodom_derPreds.comp (ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule)))).prod
      (poly_fodom_stratum.comp
        ((ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule).prod
          (poly_forule_headPred.comp
            (ComputableInPolyTime.snd encPDDLFODomain encPDDLFORule))))).prod
      (poly_fodom_strataTable.comp (ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule))).prod
      (poly_forule_body.comp (ComputableInPolyTime.snd encPDDLFODomain encPDDLFORule)))
  have h7 := ComputableInPolyTime.allWith hR7 hDom hRules
  let hR8 := ComputableInPolyTime.binary_lt'
    (poly_fodom_stratum.comp
      ((ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule).prod
        (poly_forule_headPred.comp (ComputableInPolyTime.snd encPDDLFODomain encPDDLFORule))))
    (poly_fodom_numStrata.comp (ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule))
  have h8 := ComputableInPolyTime.allWith hR8 hDom hRules
  let hR9 := computableInPolyTime_foConstsIn.comp
    ((ComputableInPolyTime.fst (encList encNat) encPDDLFORule).prod
      (poly_forule_body.comp (ComputableInPolyTime.snd (encList encNat) encPDDLFORule)))
  have h9 := ComputableInPolyTime.allWith hR9 poly_fotask_objs hRules
  let hR10 := ComputableInPolyTime.allWith
    (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encNat)
      (ComputableInPolyTime.snd (encList encNat) encNat))
    (ComputableInPolyTime.fst (encList encNat) encGroundAtom)
    (poly_groundAtom_args.comp (ComputableInPolyTime.snd (encList encNat) encGroundAtom))
  have h10 := ComputableInPolyTime.allWith hR10 poly_fotask_objs poly_fotask_init
  let h11 := computableInPolyTime_foConstsIn.comp (poly_fotask_objs.prod poly_fotask_goal)
  let hR12 := poly_list_contains (ComputableInPolyTime.fst (encList encPredSym) encGroundAtom)
    (poly_groundAtom_pred.comp (ComputableInPolyTime.snd (encList encPredSym) encGroundAtom))
  have h12 := ComputableInPolyTime.allWith hR12 (poly_fodom_basePreds.comp hDom) poly_fotask_init
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h6 h7) h8) h9) h10) h11)
    h12).of_enc_eq fun _ => rfl

theorem poly_pddlFOWellFormedB :
    ComputableInPolyTime pddlFOWellFormedB encPDDLFOTask encBool := by
  exact (ComputableInPolyTime.bool_and' poly_pddlFOWF_1_5 poly_pddlFOWF_6_12).of_enc_eq fun t => by
    congr 1; unfold pddlFOWellFormedB; simp only [Bool.and_assoc]

end Papers.arxiv_2203_09361
