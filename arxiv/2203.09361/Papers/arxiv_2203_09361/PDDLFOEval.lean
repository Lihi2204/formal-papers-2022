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

public import Papers.arxiv_2203_09361.PDDLFOEvalBase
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

/-! ### Ground-Atom Universe and Stratified FO-Rule Evaluator -/

/-- Template head atom `r.headPred(x₀, ..., x_{k-1})` for enumerating ground heads of rule `r`. -/
@[expose]
def ruleHeadAtom (r : PDDLFORule) : Atom :=
  ⟨r.headPred, (List.range r.headVars.length).map Term.var⟩

/-- Universe of all ground atoms reachable in a `PDDLFOTask`. -/
@[expose]
def pddlFOGroundUniverse (t : PDDLFOTask) (P : ℕ) : List GroundAtom :=
  let D0 := eraseDupsEq (0 :: t.objs)
  let atoms := t.domain.rules.map ruleHeadAtom ++
    t.domain.actions.flatMap fun a => a.effs.flatMap PDDLEffect.add
  eraseDupsEq (t.init ++ atoms.flatMap fun at_ => groundAtomOver ((D0, P), at_))

private theorem poly_term_var_fo :
    ComputableInPolyTime Term.var encNat encTerm :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false])
    (ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl)
  ).of_enc_eq fun _ => rfl

private theorem poly_ruleHeadAtom :
    ComputableInPolyTime ruleHeadAtom encPDDLFORule encAtom := by
  have hlen : ComputableInPolyTime (fun r : PDDLFORule => r.headVars.length)
      encPDDLFORule encUnary :=
    (ComputableInPolyTime.length_list encNat).comp poly_forule_headVars
  have hrng : ComputableInPolyTime (fun r : PDDLFORule => List.range r.headVars.length)
      encPDDLFORule (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hterm : ComputableInPolyTime (fun q : Unit × ℕ => Term.var q.2)
      (encPair encUnit encUnary) encTerm :=
    poly_term_var_fo.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnit encUnary))
  have hvars : ComputableInPolyTime
      (fun r : PDDLFORule => (List.range r.headVars.length).map Term.var)
      encPDDLFORule (encList encTerm) :=
    ComputableInPolyTime.mapWith (encP := encUnit) (encA := encUnary) (encB := encTerm)
      (f := fun q : Unit × ℕ => Term.var q.2)
      hterm (ComputableInPolyTime.const (encOut := encUnit) ()) hrng
  exact ((ComputableInPolyTime.of_eq (f := fun p : PredSym × List Term => Atom.mk p.1 p.2)
    (encIn := encPair encPredSym (encList encTerm)) (encOut := encAtom) fun _ => rfl).comp
    (poly_forule_headPred.prod hvars)).of_enc_eq fun _ => rfl

private theorem poly_groundAtomOver_fo :
    ComputableInPolyTime groundAtomOver
      (encPair (encPair (encList encNat) encUnary) encAtom) encState := by
  let ePar := encPair (encList encNat) encUnary
  let eIn := encPair ePar encAtom
  have hD0 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Atom => p.1.1) eIn (encList encNat) :=
    ((ComputableInPolyTime.fst (encList encNat) encUnary).comp
      (ComputableInPolyTime.fst ePar encAtom)).of_enc_eq fun _ => rfl
  have hP : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Atom => p.1.2) eIn encUnary :=
    ((ComputableInPolyTime.snd (encList encNat) encUnary).comp
      (ComputableInPolyTime.fst ePar encAtom)).of_enc_eq fun _ => rfl
  have ha : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Atom => p.2) eIn encAtom :=
    ComputableInPolyTime.snd ePar encAtom
  have hvs : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Atom => atomVarsList p.2)
      eIn (encList encNat) := (poly_atomVarsList.comp ha).of_enc_eq fun _ => rfl
  have hD0len : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Atom => p.1.1.length) eIn encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp hD0).of_enc_eq fun _ => rfl
  have hvslen : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Atom => (atomVarsList p.2).length) eIn encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp hvs).of_enc_eq fun _ => rfl
  have hpow : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Atom => powCapped p.1.2 p.1.1.length (atomVarsList p.2).length)
      eIn encUnary :=
    (computableInPolyTime_powCapped.comp ((hP.prod hD0len).prod hvslen)).of_enc_eq fun _ => rfl
  have hcnt : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Atom =>
        min p.1.2 (powCapped p.1.2 p.1.1.length (atomVarsList p.2).length))
      eIn encUnary := (ComputableInPolyTime.unary_min' hP hpow).of_enc_eq fun _ => rfl
  have hrange : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × Atom =>
        List.range (min p.1.2 (powCapped p.1.2 p.1.1.length (atomVarsList p.2).length)))
      eIn (encList encUnary) := (ComputableInPolyTime.range.comp hcnt).of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × Atom) × ℕ =>
        q.1.2.ground (envLookup ((atomVarsList q.1.2).zip
          (decodeTuple 0 q.1.1.1 (atomVarsList q.1.2).length q.2))))
      (encPair eIn encUnary) encGroundAtom := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    have hD0' := (hD0.comp hq1).of_enc_eq fun _ => rfl
    have ha' := (ha.comp hq1).of_enc_eq fun _ => rfl
    have hvs' := (hvs.comp hq1).of_enc_eq fun _ => rfl
    have hvslen' := (hvslen.comp hq1).of_enc_eq fun _ => rfl
    have hvals := ((computableInPolyTime_decodeTuple (encA := encNat) 0).comp
      ((hD0'.prod hvslen').prod hidx)).of_enc_eq fun _ => rfl
    have hzip := ((ComputableInPolyTime.zip encNat encNat).comp (hvs'.prod hvals)).of_enc_eq
      fun _ => rfl
    exact (poly_atom_ground_env.comp (hzip.prod ha')).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWith
    (f := fun q : ((List ℕ × ℕ) × Atom) × ℕ =>
      q.1.2.ground (envLookup ((atomVarsList q.1.2).zip
        (decodeTuple 0 q.1.1.1 (atomVarsList q.1.2).length q.2))))
    hbody ComputableInPolyTime.id' hrange).of_enc_eq fun _ => rfl

theorem poly_pddlFOGroundUniverse :
    ComputableInPolyTime (fun p : PDDLFOTask × ℕ => pddlFOGroundUniverse p.1 p.2)
      (encPair encPDDLFOTask encUnary) encState := by
  unfold pddlFOGroundUniverse
  let eIn := encPair encPDDLFOTask encUnary
  have ht := ComputableInPolyTime.fst encPDDLFOTask encUnary
  have hP := ComputableInPolyTime.snd encPDDLFOTask encUnary
  have hD0 := poly_eraseDupsEq ((ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.const (encOut := encNat) 0).prod (poly_fotask_objs.comp ht)))
  have hRuleAtoms : ComputableInPolyTime
      (fun p : PDDLFOTask × ℕ => p.1.domain.rules.map ruleHeadAtom) eIn (encList encAtom) :=
    ComputableInPolyTime.mapWith (encP := encUnit) (encA := encPDDLFORule) (encB := encAtom)
      (f := fun q : Unit × PDDLFORule => ruleHeadAtom q.2)
      (poly_ruleHeadAtom.comp (ComputableInPolyTime.snd encUnit encPDDLFORule))
      (ComputableInPolyTime.const (encOut := encUnit) ())
      (poly_fodom_rules.comp (poly_fotask_domain.comp ht))
  have hActAtoms : ComputableInPolyTime
      (fun p : PDDLFOTask × ℕ => p.1.domain.actions.flatMap fun a => a.effs.flatMap PDDLEffect.add)
      eIn (encList encAtom) := by
    have hactAdd : ComputableInPolyTime
        (fun q : Bool × PDDLAction => q.2.effs.flatMap PDDLEffect.add)
        (encPair encBool encPDDLAction) (encList encAtom) :=
      ComputableInPolyTime.flatMapWith (f := fun r : Bool × PDDLEffect => r.2.add)
        (poly_eff_add.comp (ComputableInPolyTime.snd encBool encPDDLEffect))
        (ComputableInPolyTime.const (encOut := encBool) true)
        (poly_action_effs.comp (ComputableInPolyTime.snd encBool encPDDLAction))
    exact ComputableInPolyTime.flatMapWith
      (f := fun q : Bool × PDDLAction => q.2.effs.flatMap PDDLEffect.add)
      hactAdd (ComputableInPolyTime.const (encOut := encBool) true)
      (poly_fodom_actions.comp (poly_fotask_domain.comp ht))
  have hAtoms := (ComputableInPolyTime.listAppend encAtom).comp (hRuleAtoms.prod hActAtoms)
  have hgr := ComputableInPolyTime.flatMapWith (f := groundAtomOver)
    poly_groundAtomOver_fo (hD0.prod hP) hAtoms
  exact poly_eraseDupsEq ((ComputableInPolyTime.listAppend encGroundAtom).comp
    ((poly_fotask_init.comp ht).prod hgr))

theorem mem_pddlFOGroundUniverse_init {t : PDDLFOTask} {P : ℕ} {a : GroundAtom} (ha : a ∈ t.init) :
    a ∈ pddlFOGroundUniverse t P := by
  unfold pddlFOGroundUniverse
  exact mem_eraseDupsEq.mpr (List.mem_append_left _ ha)

theorem mem_pddlFOGroundUniverse_rule {t : PDDLFOTask} {P : ℕ} {r : PDDLFORule}
    (hr : r ∈ t.domain.rules) (_hNodup : r.headVars.Nodup) {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset)
    (hP : (eraseDupsEq (0 :: t.objs)).length ^ r.headVars.length ≤ P) :
    ⟨r.headPred, r.headVars.map θ⟩ ∈ pddlFOGroundUniverse t P := by
  unfold pddlFOGroundUniverse
  apply mem_eraseDupsEq.mpr
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨ruleHeadAtom r,
    List.mem_append_left _ (List.mem_map_of_mem hr), ?_⟩
  let θ' : ℕ → ℕ := fun i => θ (r.headVars.getD i 0)
  have heq : (⟨r.headPred, r.headVars.map θ⟩ : GroundAtom) = (ruleHeadAtom r).ground θ' := by
    simp only [ruleHeadAtom, Atom.ground_def, GroundAtom.mk.injEq, true_and, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Term.eval_eq1, θ']
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi1)]
  rw [heq]
  apply mem_groundAtomOver
  · intro v hv
    rw [Atom.mem_vars_iff] at hv
    simp only [ruleHeadAtom, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨i, hi, heqT⟩
    injection heqT with hvi; subst hvi
    exact mem_eraseDupsEq.mpr (List.mem_cons_of_mem 0
      (List.mem_toFinset.mp (hθ _ (by simp [List.getD_eq_getElem?_getD, hi]))))
  · calc (eraseDupsEq (0 :: t.objs)).length ^ (atomVarsList (ruleHeadAtom r)).length
        ≤ (eraseDupsEq (0 :: t.objs)).length ^ r.headVars.length :=
          Nat.pow_le_pow_right
            (List.length_pos_of_mem (mem_eraseDupsEq.mpr List.mem_cons_self))
            (le_trans (length_atomVarsList_le _) (by simp [ruleHeadAtom]))
      _ ≤ P := hP

theorem mem_pddlFOGroundUniverse_add {t : PDDLFOTask} {P : ℕ} {act : PDDLAction}
    (hact : act ∈ t.domain.actions) {e : PDDLEffect} (he : e ∈ act.effs) {at_ : Atom}
    (hat : at_ ∈ e.add) {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ at_.vars, θ v = 0 ∨ θ v ∈ t.objs.toFinset)
    (hP : (eraseDupsEq (0 :: t.objs)).length ^ (atomVarsList at_).length ≤ P) :
    at_.ground θ ∈ pddlFOGroundUniverse t P := by
  unfold pddlFOGroundUniverse
  apply mem_eraseDupsEq.mpr
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨at_, List.mem_append_right _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨act, hact, List.mem_flatMap.mpr ⟨e, he, hat⟩⟩
  · apply mem_groundAtomOver
    · intro v hv
      rcases hθ v hv with h0 | hm
      · rw [h0]; exact mem_eraseDupsEq.mpr (List.mem_cons_self)
      · exact mem_eraseDupsEq.mpr (List.mem_cons_of_mem 0 (List.mem_toFinset.mp hm))
    · exact hP

/-- Evaluate all instantiations of a single FO-body rule `r` against model `M`. -/
@[expose]
def evalFORuleStep (p : ((List ℕ × ℕ) × State) × PDDLFORule) : List GroundAtom :=
  let D := p.1.1.1
  let P := p.1.1.2
  let M := p.1.2
  let r := p.2
  let cnt := min P (powCapped P D.length r.headVars.length)
  (List.range cnt).flatMap fun idx =>
    let vals := decodeTuple 0 D r.headVars.length idx
    if evalFOStack D M (r.headVars.zip vals) r.body P then [⟨r.headPred, vals⟩] else []

/-- Perform one immediate-consequence step for stratum `k` of a `PDDLFOTask` within universe `U`. -/
@[expose]
def evalFOStratumStepB (par : (((PDDLFOTask × ℕ) × List GroundAtom) × ℕ) × State)
    (M : State) : State :=
  let t := par.1.1.1.1
  let P := par.1.1.1.2
  let U := par.1.1.2
  let k := par.1.2
  let Mprev := par.2
  let D := eraseDupsEq t.objs
  let kRules := t.domain.rules.filter fun r => t.domain.stratum r.headPred == k
  let derived := kRules.flatMap fun r => evalFORuleStep (((D, P), M), r)
  U.filter fun a => Mprev.contains a || derived.contains a

/-- Compute the least fixpoint of stratum `k` by iterating `|U|` immediate-consequence steps. -/
@[expose]
def evalFOOneStratumB (par : (PDDLFOTask × ℕ) × List GroundAtom) (Mprev : State) (k : ℕ) :
    State :=
  (evalFOStratumStepB ((par, k), Mprev))^[par.2.length] Mprev

/-- Sorted deduplicated list of distinct head strata occurring in `Δ.rules`. -/
@[expose]
def ruleStrataFO (Δ : PDDLFODomain) : List ℕ :=
  (eraseDupsEq (Δ.rules.map fun r => Δ.stratum r.headPred)).insertionSort (· ≤ ·)

/-- Compute the stratified FO-rule model `R(s)` within universe `U`. -/
@[expose]
def evalFODatalogB (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom) (s : State) : State :=
  (ruleStrataFO t.domain).foldl (evalFOOneStratumB ((t, P), U)) (U.filter fun a => s.contains a)

private theorem poly_evalFORuleStep :
    ComputableInPolyTime evalFORuleStep
      (encPair (encPair (encPair (encList encNat) encUnary) encState) encPDDLFORule) encState := by
  let eDP := encPair (encList encNat) encUnary
  let eDPM := encPair eDP encState
  let eIn := encPair eDPM encPDDLFORule
  have h1 := ComputableInPolyTime.fst eDPM encPDDLFORule
  have hD := (ComputableInPolyTime.fst (encList encNat) encUnary).comp
    ((ComputableInPolyTime.fst eDP encState).comp h1)
  have hP := (ComputableInPolyTime.snd (encList encNat) encUnary).comp
    ((ComputableInPolyTime.fst eDP encState).comp h1)
  have hM := (ComputableInPolyTime.snd eDP encState).comp h1
  have hr := ComputableInPolyTime.snd eDPM encPDDLFORule
  have hhv := poly_forule_headVars.comp hr
  have hDlen := (ComputableInPolyTime.length_list encNat).comp hD
  have hhvLen := (ComputableInPolyTime.length_list encNat).comp hhv
  have hpow := computableInPolyTime_powCapped.comp ((hP.prod hDlen).prod hhvLen)
  have hcnt := ComputableInPolyTime.unary_min' hP hpow
  have hrng := ComputableInPolyTime.range.comp hcnt
  have hstep : ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × State) × PDDLFORule) × ℕ =>
        let vals := decodeTuple 0 q.1.1.1.1 q.1.2.headVars.length q.2
        if evalFOStack q.1.1.1.1 q.1.1.2 (q.1.2.headVars.zip vals) q.1.2.body q.1.1.1.2 then
          [⟨q.1.2.headPred, vals⟩]
        else [])
      (encPair eIn encUnary) encState := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hq2 := ComputableInPolyTime.snd eIn encUnary
    have hDq := hD.comp hq1
    have hPq := hP.comp hq1
    have hMq := hM.comp hq1
    have hrq := hr.comp hq1
    have hhvq := hhv.comp hq1
    have hhvLenq := hhvLen.comp hq1
    have hvals := (computableInPolyTime_decodeTuple (encA := encNat) 0).comp
      ((hDq.prod hhvLenq).prod hq2)
    have henv := (ComputableInPolyTime.zip encNat encNat).comp (hhvq.prod hvals)
    have hcond := computableInPolyTime_evalFOStack.comp
      (((hDq.prod hMq).prod (henv.prod (poly_forule_body.comp hrq))).prod hPq)
    have hat := (ComputableInPolyTime.cons encGroundAtom).comp
      ((poly_groundAtom_mk.comp ((poly_forule_headPred.comp hrq).prod hvals)).prod
        (ComputableInPolyTime.const (encOut := encState) ([] : State)))
    exact ComputableInPolyTime.ite hcond hat
      (ComputableInPolyTime.const (encOut := encState) ([] : State))
  exact (ComputableInPolyTime.flatMapWith
    (encP := eIn) (encA := encUnary) (encB := encGroundAtom)
    (f := fun q =>
      let vals := decodeTuple 0 q.1.1.1.1 q.1.2.headVars.length q.2
      if evalFOStack q.1.1.1.1 q.1.1.2 (q.1.2.headVars.zip vals) q.1.2.body q.1.1.1.2 then
        [⟨q.1.2.headPred, vals⟩]
      else [])
    hstep ComputableInPolyTime.id' hrng).of_enc_eq fun _ => rfl

private theorem poly_evalFOStratumStepB :
    ComputableInPolyTime
      (fun q : ((((PDDLFOTask × ℕ) × List GroundAtom) × ℕ) × State) × State =>
        evalFOStratumStepB q.1 q.2)
      (encPair (encPair (encPair (encPair (encPair encPDDLFOTask encUnary) encState) encNat)
        encState) encState) encState := by
  let etP := encPair encPDDLFOTask encUnary
  let etPU := encPair etP encState
  let etPUk := encPair etPU encNat
  let ePar := encPair etPUk encState
  let eIn := encPair ePar encState
  have hpar := ComputableInPolyTime.fst ePar encState
  have hM := ComputableInPolyTime.snd ePar encState
  have htPU := (ComputableInPolyTime.fst etPU encNat).comp
    ((ComputableInPolyTime.fst etPUk encState).comp hpar)
  have ht := (ComputableInPolyTime.fst encPDDLFOTask encUnary).comp
    ((ComputableInPolyTime.fst etP encState).comp htPU)
  have hP := (ComputableInPolyTime.snd encPDDLFOTask encUnary).comp
    ((ComputableInPolyTime.fst etP encState).comp htPU)
  have hU := (ComputableInPolyTime.snd etP encState).comp htPU
  have hk := (ComputableInPolyTime.snd etPU encNat).comp
    ((ComputableInPolyTime.fst etPUk encState).comp hpar)
  have hMprev := (ComputableInPolyTime.snd etPUk encState).comp hpar
  have hD : ComputableInPolyTime (fun q => eraseDupsEq (q.1.1.1.1.1.objs)) eIn (encList encNat) :=
    poly_eraseDupsEq (poly_fotask_objs.comp ht)
  have hDom := poly_fotask_domain.comp ht
  have hkRules : ComputableInPolyTime
      (fun q => q.1.1.1.1.1.domain.rules.filter fun r =>
        q.1.1.1.1.1.domain.stratum r.headPred == q.1.1.2)
      eIn (encList encPDDLFORule) :=
    ComputableInPolyTime.filterWith
      (test := fun q : (PDDLFODomain × ℕ) × PDDLFORule => q.1.1.stratum q.2.headPred == q.1.2)
      (ComputableInPolyTime.beq
        (poly_fodom_stratum.comp
          (((ComputableInPolyTime.fst encPDDLFODomain encNat).comp
            (ComputableInPolyTime.fst (encPair encPDDLFODomain encNat) encPDDLFORule)).prod
            (poly_forule_headPred.comp
              (ComputableInPolyTime.snd (encPair encPDDLFODomain encNat) encPDDLFORule))))
        ((ComputableInPolyTime.snd encPDDLFODomain encNat).comp
          (ComputableInPolyTime.fst (encPair encPDDLFODomain encNat) encPDDLFORule)))
      (hDom.prod hk) (poly_fodom_rules.comp hDom)
  have hDerived : ComputableInPolyTime
      (fun q => (q.1.1.1.1.1.domain.rules.filter fun r =>
        q.1.1.1.1.1.domain.stratum r.headPred == q.1.1.2).flatMap fun r =>
          evalFORuleStep (((eraseDupsEq q.1.1.1.1.1.objs, q.1.1.1.1.2), q.2), r))
      eIn encState :=
    ComputableInPolyTime.flatMapWith
      (encP := encPair (encPair (encList encNat) encUnary) encState)
      (encA := encPDDLFORule) (encB := encGroundAtom)
      (f := fun q : ((List ℕ × ℕ) × State) × PDDLFORule => evalFORuleStep (q.1, q.2))
      poly_evalFORuleStep ((hD.prod hP).prod hM) hkRules
  exact (ComputableInPolyTime.filterWith
    (test := fun p : (State × State) × GroundAtom => p.1.1.contains p.2 || p.1.2.contains p.2)
    (ComputableInPolyTime.bool_or'
      (poly_list_contains
        ((ComputableInPolyTime.fst encState encState).comp
          (ComputableInPolyTime.fst (encPair encState encState) encGroundAtom))
        (ComputableInPolyTime.snd (encPair encState encState) encGroundAtom))
      (poly_list_contains
        ((ComputableInPolyTime.snd encState encState).comp
          (ComputableInPolyTime.fst (encPair encState encState) encGroundAtom))
        (ComputableInPolyTime.snd (encPair encState encState) encGroundAtom)))
    (hMprev.prod hDerived) hU).of_enc_eq fun _ => rfl

private theorem poly_evalFOOneStratumB :
    ComputableInPolyTime
      (fun q : (((PDDLFOTask × ℕ) × List GroundAtom) × State) × ℕ =>
        evalFOOneStratumB q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encPDDLFOTask encUnary) encState) encState) encNat)
      encState := by
  unfold evalFOOneStratumB
  let etP := encPair encPDDLFOTask encUnary
  let etPU := encPair etP encState
  let eBase := encPair etPU encState
  let eIn := encPair eBase encNat
  let ePar := encPair (encPair etPU encNat) encState
  have h1 := ComputableInPolyTime.fst eBase encNat
  have htPU := (ComputableInPolyTime.fst etPU encState).comp h1
  have hU := (ComputableInPolyTime.snd etP encState).comp htPU
  have hMprev := (ComputableInPolyTime.snd etPU encState).comp h1
  have hk := ComputableInPolyTime.snd eBase encNat
  have hPar := (htPU.prod hk).prod hMprev
  have hCnt := (ComputableInPolyTime.length_list encGroundAtom).comp hU
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := eIn) (encPar := ePar) (encState := encState)
    (par := fun q => ((q.1.1, q.2), q.1.2))
    (count := fun q => q.1.1.2.length)
    (init := fun q => q.1.2)
    (step := evalFOStratumStepB)
    hPar hCnt hMprev poly_evalFOStratumStepB
    (invariant := fun q _ M =>
      (encState M).length ≤ (encState q.1.1.2).length + (encState q.1.2).length)
    (fun _ => by omega)
    (fun q _ M _ _ => by
      unfold evalFOStratumStepB
      exact le_trans (length_encState_filter_le q.1.1.2 _) (Nat.le_add_right _ _))
    (size := fun q => (encState q.1.1.2).length + (encState q.1.2).length)
    (by
      refine ⟨fun N => 2 * N, by fun_prop, fun q => ?_⟩
      simp only [eIn, eBase, etPU, length_encPair]
      omega)
    (fun _ _ _ _ hinv => hinv)
  exact hiter.1

private theorem poly_ruleStrataFO :
    ComputableInPolyTime ruleStrataFO encPDDLFODomain (encList encNat) := by
  unfold ruleStrataFO
  have hmap : ComputableInPolyTime
      (fun Δ : PDDLFODomain => Δ.rules.map fun r => Δ.stratum r.headPred)
      encPDDLFODomain (encList encNat) :=
    ComputableInPolyTime.mapWith (encP := encPDDLFODomain) (encA := encPDDLFORule)
      (encB := encNat)
      (f := fun q : PDDLFODomain × PDDLFORule => q.1.stratum q.2.headPred)
      (poly_fodom_stratum.comp
        ((ComputableInPolyTime.fst encPDDLFODomain encPDDLFORule).prod
          (poly_forule_headPred.comp
            (ComputableInPolyTime.snd encPDDLFODomain encPDDLFORule))))
      ComputableInPolyTime.id' poly_fodom_rules
  have hdedup := poly_eraseDupsEq hmap
  have hle : ComputableInPolyTime
      (fun p : (PDDLFODomain × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
      (encCapturedComparison encPDDLFODomain encNat) encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.snd (encPair encPDDLFODomain encNat) encNat)
        ((ComputableInPolyTime.snd encPDDLFODomain encNat).comp
          (ComputableInPolyTime.fst (encPair encPDDLFODomain encNat) encNat)))).of_enc_eq
      fun p => congrArg encBool (by rw [Bool.eq_iff_iff]; simp)
  exact ComputableInPolyTime.insertionSortWithInput (r := fun _ a b => a ≤ b) hdedup hle

theorem poly_evalFODatalogB :
    ComputableInPolyTime
      (fun q : ((PDDLFOTask × ℕ) × List GroundAtom) × State =>
        evalFODatalogB q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encPDDLFOTask encUnary) encState) encState) encState := by
  let etP := encPair encPDDLFOTask encUnary
  let etPU := encPair etP encState
  let eIn := encPair etPU encState
  have htPU := ComputableInPolyTime.fst etPU encState
  have hU := (ComputableInPolyTime.snd etP encState).comp htPU
  have ht := (ComputableInPolyTime.fst encPDDLFOTask encUnary).comp
    ((ComputableInPolyTime.fst etP encState).comp htPU)
  have hs := ComputableInPolyTime.snd etPU encState
  have hKs : ComputableInPolyTime
      (fun q : ((PDDLFOTask × ℕ) × List GroundAtom) × State => ruleStrataFO q.1.1.1.domain)
      eIn (encList encNat) :=
    poly_ruleStrataFO.comp (poly_fotask_domain.comp ht)
  have hInit : ComputableInPolyTime
      (fun q : ((PDDLFOTask × ℕ) × List GroundAtom) × State =>
        q.1.2.filter fun a => q.2.contains a)
      eIn encState :=
    ComputableInPolyTime.filterWith (test := fun p : State × GroundAtom => p.1.contains p.2)
      (poly_list_contains (ComputableInPolyTime.fst encState encGroundAtom)
        (ComputableInPolyTime.snd encState encGroundAtom))
      hs hU
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := etPU) (encA := encNat) (encB := encState)
    (par := fun q => q.1) (list := fun q => ruleStrataFO q.1.1.1.domain)
    (init := fun q => q.1.2.filter fun a => q.2.contains a)
    (step := evalFOOneStratumB)
    htPU hKs hInit poly_evalFOOneStratumB
    (invariant := fun q _ M => (encState M).length ≤ (encState q.1.2).length)
    (fun q => length_encState_filter_le q.1.2 _)
    (fun q _ acc _ _ hacc => by
      unfold evalFOOneStratumB
      cases hlen : q.1.2.length with
      | zero => simpa [hlen] using hacc
      | succ m =>
        rw [Function.iterate_succ_apply']
        unfold evalFOStratumStepB
        exact length_encState_filter_le q.1.2 _)
    (size := fun q => (encState q.1.2).length)
    (by
      refine ⟨fun N => N, by fun_prop, fun q => ?_⟩
      simp only [eIn, etPU, length_encPair]; omega)
    (fun _ _ _ _ hinv => hinv)
  exact hfold.1.of_enc_eq fun _ => rfl

/-! ### Semantic Equivalence of `evalFODatalogB` with `PDDLFOTask.derivedModel` -/

private theorem evalCW_congr_freeVars_eval (O : Finset ℕ) (M : Set GroundAtom) (φ : FOFormula)
    {θ₁ θ₂ : ℕ → ℕ} (h : ∀ v ∈ φ.freeVars, θ₁ v = θ₂ v) :
    φ.evalCW O M θ₁ ↔ φ.evalCW O M θ₂ := by
  induction φ generalizing θ₁ θ₂ with
  | top | bot => rfl
  | atom a =>
    simp only [FOFormula.evalCW_eq3, Atom.ground_def]
    have ha : a.args.map (Term.eval θ₁) = a.args.map (Term.eval θ₂) :=
      List.map_congr_left fun t ht => by
        cases t with
        | const c => rfl
        | var v =>
          exact h v (by rw [FOFormula.freeVars_eq3, Atom.mem_vars_iff]; exact ht)
    rw [ha]
  | eq t₁ t₂ =>
    simp only [FOFormula.evalCW_eq4]
    have ht1 : t₁.eval θ₁ = t₁.eval θ₂ := by
      cases t₁ with
      | const _ => rfl
      | var v => exact h v (by simp [FOFormula.freeVars_eq4, Term.vars_eq1])
    have ht2 : t₂.eval θ₁ = t₂.eval θ₂ := by
      cases t₂ with
      | const _ => rfl
      | var v => exact h v (by simp [FOFormula.freeVars_eq4, Term.vars_eq1])
    rw [ht1, ht2]
  | not φ ih =>
    simp only [FOFormula.evalCW_eq5]
    exact not_congr (ih fun v hv => h v (by simpa [FOFormula.freeVars_eq5] using hv))
  | and φ ψ ih1 ih2 =>
    simp only [FOFormula.evalCW_eq6]
    exact and_congr
      (ih1 fun v hv => h v (by simp [FOFormula.freeVars_eq6, hv]))
      (ih2 fun v hv => h v (by simp [FOFormula.freeVars_eq6, hv]))
  | or φ ψ ih1 ih2 =>
    simp only [FOFormula.evalCW_eq7]
    exact or_congr
      (ih1 fun v hv => h v (by simp [FOFormula.freeVars_eq7, hv]))
      (ih2 fun v hv => h v (by simp [FOFormula.freeVars_eq7, hv]))
  | ex v φ ih =>
    simp only [FOFormula.evalCW_eq8]
    refine exists_congr fun o => and_congr_right fun _ => ih fun w hw => ?_
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [Function.update_of_ne hwv, h w (by simp [FOFormula.freeVars_eq8, hw, hwv])]
  | all v φ ih =>
    simp only [FOFormula.evalCW_eq9]
    refine forall_congr' fun o => imp_congr_right fun _ => ih fun w hw => ?_
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [Function.update_of_ne hwv, h w (by simp [FOFormula.freeVars_eq9, hw, hwv])]

private theorem evalFOStratumStepB_eq (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev M : State)
    (hwf : t.WellFormed)
    (hMpU : ∀ a ∈ Mprev, a ∈ U)
    (hMpSub : ∀ a ∈ Mprev, a ∈ M)
    (hDiffK : ∀ a ∈ M, a ∉ Mprev → t.domain.stratum a.pred = k)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) →
      ⟨r.headPred, r.headVars.map θ⟩ ∈ U)
    (hPhead : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ r.headVars.length ≤ P)
    (hPsteps : ∀ r ∈ t.domain.rules, foSteps (eraseDupsEq t.objs).length r.body ≤ P) :
    { a | a ∈ evalFOStratumStepB ((((t, P), U), k), Mprev) M } =
      stratumFOStep t.domain.rules t.domain.stratum k t.objs.toFinset
        { a | a ∈ Mprev } { a | a ∈ M } := by
  have hMclamp : { x | if t.domain.stratum x.pred < k then x ∈ Mprev else x ∈ M } =
      { a | a ∈ M } := by
    ext x
    simp only [Set.mem_ofPred_eq]
    split_ifs with hlt
    · constructor
      · exact hMpSub x
      · intro hxM
        by_contra hnot
        have hk := hDiffK x hxM hnot
        omega
    · rfl
  ext a
  simp only [Set.mem_ofPred_eq, evalFOStratumStepB, List.mem_filter, Bool.or_eq_true,
    List.contains_iff_mem, List.mem_flatMap]
  have hmemStep :
      a ∈ stratumFOStep t.domain.rules t.domain.stratum k t.objs.toFinset
          { x | x ∈ Mprev } { x | x ∈ M } ↔
      a ∈ Mprev ∨ ∃ r ∈ t.domain.rules, t.domain.stratum r.headPred = k ∧
        (∀ qb ∈ r.body.nnfPredOccs true,
          if qb.2 then t.domain.stratum qb.1 ≤ k else t.domain.stratum qb.1 < k) ∧
        ∃ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) ∧
          r.body.evalCW t.objs.toFinset { a | a ∈ M } θ ∧
          a = ⟨r.headPred, r.headVars.map θ⟩ := by
    simp only [stratumFOStep_def, Set.mem_union, Set.mem_ofPred_eq, hMclamp]
  rw [hmemStep]
  set D := eraseDupsEq t.objs
  constructor
  · rintro ⟨_, hMp | ⟨r, ⟨hrMem, hrStrat⟩, hmem⟩⟩
    · exact Or.inl hMp
    · right
      simp only [beq_iff_eq] at hrStrat
      unfold evalFORuleStep at hmem
      dsimp only at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨idx, hidx, hmemIdx⟩ := hmem
      simp only [List.mem_range] at hidx
      split_ifs at hmemIdx with hbody
      · simp only [List.mem_singleton] at hmemIdx
        set vals := decodeTuple 0 D r.headVars.length idx
        set θ := envLookup (r.headVars.zip vals)
        have hStratOcc : ∀ qb ∈ r.body.nnfPredOccs true,
            if qb.2 then t.domain.stratum qb.1 ≤ k else t.domain.stratum qb.1 < k := by
          intro qb hqb
          have ho := (hwf.1.2.2 r hrMem).2.2.2.2.2.2 qb hqb
          rw [hrStrat] at ho
          exact ho
        refine ⟨r, hrMem, hrStrat, hStratOcc, θ, ?_, ?_, ?_⟩
        · intro v hv
          have hlen : vals.length = r.headVars.length :=
            decodeTuple_length 0 D r.headVars.length idx
          have hDne : D ≠ [] := by
            intro hDnil
            have hvPos : 0 < r.headVars.length := List.length_pos_of_mem hv
            have hzero : D.length ^ r.headVars.length = 0 := by
              rw [hDnil, List.length_nil, zero_pow (by omega)]
            rw [powCapped_eq_of_le P D.length r.headVars.length (by omega), hzero,
              Nat.min_eq_right (Nat.zero_le _)] at hidx
            omega
          have hmemVals : ∀ (xs ys : List ℕ) (w : ℕ), xs.length = ys.length → w ∈ xs →
              envLookup (xs.zip ys) w ∈ ys := by
            intro xs; induction xs with
            | nil => intro _ _ _ hw; simp at hw
            | cons x xs ih =>
              intro ys w hxy hw; cases ys with
              | nil => simp at hxy
              | cons y ys =>
                simp only [List.zip_cons_cons, envLookup_cons, Function.update_apply]
                by_cases hwx : w = x
                · subst hwx; simp
                · simp only [hwx, ↓reduceIte]
                  exact List.mem_cons_of_mem y (ih ys w (by simpa using hxy)
                    ((List.mem_cons.mp hw).resolve_left hwx))
          exact List.mem_toFinset.mpr
            (mem_eraseDupsEq.mp (decodeTuple_mem 0 hDne r.headVars.length idx
              (hmemVals r.headVars vals v hlen.symm hv)))
        · have heqCW : r.body.evalCW t.objs.toFinset { a | a ∈ M } θ ↔
              r.body.evalCW D.toFinset { a | a ∈ M } θ := by
            have hDt : D.toFinset = t.objs.toFinset := by
              ext x; simp [D, mem_eraseDupsEq]
            rw [hDt]
          rw [heqCW]
          exact (evalFOStack_iff_evalCW D M (r.headVars.zip vals) r.body
            (hPsteps r hrMem)).mp hbody
        · rw [hmemIdx]
          have hnodup := (hwf.1.2.2 r hrMem).2.2.1
          have hlen : r.headVars.length = vals.length :=
            (decodeTuple_length 0 D r.headVars.length idx).symm
          congr 1
          refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
          rw [List.getElem_map]
          have hvalLookup : ∀ (xs ys : List ℕ), xs.Nodup → (hlen : xs.length = ys.length) →
              ∀ i (hi : i < xs.length), envLookup (xs.zip ys) xs[i] = ys[i]'(by omega) := by
            intro xs; induction xs with
            | nil => intro _ _ _ i hi; simp at hi
            | cons x xs ih =>
              intro ys hnd hlen' i hi
              cases ys with
              | nil => simp at hlen'
              | cons y ys =>
                simp only [List.nodup_cons] at hnd
                cases i with
                | zero => simp [envLookup_cons]
                | succ j =>
                  simp only [List.zip_cons_cons, envLookup_cons, Function.update_apply,
                    List.getElem_cons_succ]
                  have hne : xs[j]'(by simp at hi; omega) ≠ x := fun heq =>
                    hnd.1 (heq ▸ List.getElem_mem (by simp at hi; omega))
                  simp only [hne, ↓reduceIte]
                  exact ih ys hnd.2 (by simpa using hlen') j (by simp at hi; omega)
          exact (hvalLookup r.headVars vals hnodup hlen i (by simpa [hlen] using hi2)).symm
      · simp at hmemIdx
  · rintro (hMp | ⟨r, hrMem, hrStrat, _, θ, hθ, hbody, rfl⟩)
    · exact ⟨hMpU a hMp, Or.inl hMp⟩
    · refine ⟨hUrules r hrMem θ hθ, Or.inr ⟨r, ⟨hrMem, by simp [hrStrat]⟩, ?_⟩⟩
      let vals := r.headVars.map θ
      have hvalsLen : vals.length = r.headVars.length := List.length_map _
      have hvalsMem : ∀ x ∈ vals, x ∈ D := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact mem_eraseDupsEq.mpr (List.mem_toFinset.mp (hθ v hv))
      obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D hvalsLen hvalsMem
      have hPr := hPhead r hrMem
      unfold evalFORuleStep
      dsimp only
      refine List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr ?_, ?_⟩
      · rw [powCapped_eq_of_le P D.length r.headVars.length hPr, Nat.min_eq_right hPr]
        exact hidx
      · rw [hdec]
        have hnodup := (hwf.1.2.2 r hrMem).2.2.1
        have hAgree : ∀ v ∈ r.body.freeVars,
            envLookup (r.headVars.zip vals) v = θ v := fun v hv =>
          envLookup_zip_of_nodup hnodup hvalsLen.symm (fun i _ => List.getElem_map θ)
            (List.mem_toFinset.mp ((hwf.1.2.2 r hrMem).2.2.2.1 hv))
        have hstack : evalFOStack D M (r.headVars.zip vals) r.body P = true := by
          rw [evalFOStack_iff_evalCW D M (r.headVars.zip vals) r.body (hPsteps r hrMem)]
          have hDt : D.toFinset = t.objs.toFinset := by ext x; simp [D, mem_eraseDupsEq]
          rw [hDt]
          exact (evalCW_congr_freeVars_eval t.objs.toFinset { a | a ∈ M } r.body hAgree).mpr hbody
        rw [hstack]
        simp [vals]

private theorem evalFOStratumStepB_inv (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev : State) (hMpU : ∀ a ∈ Mprev, a ∈ U) :
    ∀ n, let M := (evalFOStratumStepB ((((t, P), U), k), Mprev))^[n] Mprev
      (∀ a ∈ M, a ∈ U) ∧ (∀ a ∈ Mprev, a ∈ M) ∧
        (∀ a ∈ M, a ∉ Mprev → t.domain.stratum a.pred = k) := by
  intro n
  induction n with
  | zero => exact ⟨hMpU, fun _ ha => ha, fun _ ha hnot => False.elim (hnot ha)⟩
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    set M := (evalFOStratumStepB ((((t, P), U), k), Mprev))^[n] Mprev
    simp only [evalFOStratumStepB, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
      List.mem_flatMap, evalFORuleStep]
    refine ⟨fun a ha => ha.1, fun a ha => ⟨hMpU a ha, Or.inl ha⟩, fun a ha hnot => ?_⟩
    rcases ha.2 with hMp | ⟨r, hrFilt, idx, _, hmem⟩
    · exact False.elim (hnot hMp)
    · have hrStrat := beq_iff_eq.mp hrFilt.2
      split_ifs at hmem with hcond
      · simp only [List.mem_singleton] at hmem
        subst hmem; exact hrStrat
      · simp at hmem

private theorem finset_chain_stabilizes_fo {α : Type*}
    (U : Finset α) (F : Set α →o Set α) (S₀ : Set α)
    (hinc : S₀ ⊆ F S₀)
    (hsub : ∀ n, F^[n] S₀ ⊆ (U : Set α)) :
    F (F^[U.card] S₀) = F^[U.card] S₀ := by
  classical
  have hmono : ∀ n, F^[n] S₀ ⊆ F^[n + 1] S₀ := by
    intro n
    induction n with
    | zero => exact hinc
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact F.monotone ih
  have hstab : ∀ m, F (F^[m] S₀) = F^[m] S₀ → ∀ d, F (F^[m + d] S₀) = F^[m + d] S₀ := by
    intro m hm d
    induction d with
    | zero => simpa using hm
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 by omega, Function.iterate_succ_apply', ih, ih]
  by_contra hne
  have hstrict : ∀ i ≤ U.card, F^[i] S₀ ⊂ F^[i + 1] S₀ := by
    intro i hi
    refine Set.ssubset_iff_subset_ne.mpr ⟨hmono i, fun heq => hne ?_⟩
    have hfix : F (F^[i] S₀) = F^[i] S₀ := by
      have hsucc : F^[i + 1] S₀ = F (F^[i] S₀) := Function.iterate_succ_apply' F i S₀
      exact hsucc.symm.trans heq.symm
    have := hstab i hfix (U.card - i)
    rwa [Nat.add_sub_of_le hi] at this
  have hfin : ∀ n, Set.Finite (F^[n] S₀) := fun n => U.finite_toSet.subset (hsub n)
  let G : ℕ → Finset α := fun n => (hfin n).toFinset
  have hcard : ∀ k ≤ U.card + 1, k ≤ (G k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hss : G m ⊂ G (m + 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · exact (hfin (m + 1)).mem_toFinset.mpr (hmono m ((hfin m).mem_toFinset.mp hx))
        · have heqSet : F^[m] S₀ = F^[m + 1] S₀ := by
            ext x
            have hxm : x ∈ F^[m] S₀ ↔ x ∈ G m := ((hfin m).mem_toFinset).symm
            have hxm1 : x ∈ F^[m + 1] S₀ ↔ x ∈ G (m + 1) := ((hfin (m + 1)).mem_toFinset).symm
            rw [hxm, hxm1, heq]
          exact (hstrict m (by omega)).2 (le_of_eq heqSet.symm)
      have hlt := Finset.card_lt_card hss
      have := ih (by omega)
      omega
  have hleU : (G (U.card + 1)).card ≤ U.card := by
    apply Finset.card_le_card
    intro x hx
    exact hsub (U.card + 1) ((hfin (U.card + 1)).mem_toFinset.mp hx)
  have hge := hcard (U.card + 1) le_rfl
  omega

private theorem evalFOStratumStepB_iter_eq (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev : State) (hwf : t.WellFormed) (hMpU : ∀ a ∈ Mprev, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) →
      ⟨r.headPred, r.headVars.map θ⟩ ∈ U)
    (hPhead : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ r.headVars.length ≤ P)
    (hPsteps : ∀ r ∈ t.domain.rules, foSteps (eraseDupsEq t.objs).length r.body ≤ P) (n : ℕ) :
    { a | a ∈ (evalFOStratumStepB ((((t, P), U), k), Mprev))^[n] Mprev } =
      (stratumFOStep t.domain.rules t.domain.stratum k t.objs.toFinset { a | a ∈ Mprev })^[n]
        { a | a ∈ Mprev } := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hinv := evalFOStratumStepB_inv t P U k Mprev hMpU m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [evalFOStratumStepB_eq t P U k Mprev _ hwf hMpU hinv.2.1 hinv.2.2 hUrules hPhead hPsteps,
      ih]

private theorem evalFOOneStratumB_eq_lfp (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev : State) (hwf : t.WellFormed) (hMpU : ∀ a ∈ Mprev, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) →
      ⟨r.headPred, r.headVars.map θ⟩ ∈ U)
    (hPhead : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ r.headVars.length ≤ P)
    (hPsteps : ∀ r ∈ t.domain.rules, foSteps (eraseDupsEq t.objs).length r.body ≤ P) :
    { a | a ∈ evalFOOneStratumB ((t, P), U) Mprev k } =
      OrderHom.lfp (stratumFOStep t.domain.rules t.domain.stratum k t.objs.toFinset
        { a | a ∈ Mprev }) := by
  set F := stratumFOStep t.domain.rules t.domain.stratum k t.objs.toFinset { a | a ∈ Mprev }
  set S₀ : Set GroundAtom := { a | a ∈ Mprev }
  unfold evalFOOneStratumB
  rw [evalFOStratumStepB_iter_eq t P U k Mprev hwf hMpU hUrules hPhead hPsteps U.length]
  have hinc : S₀ ⊆ F S₀ := fun a ha => Or.inl ha
  have hsub : ∀ n, F^[n] S₀ ⊆ (U.toFinset : Set GroundAtom) := by
    intro n a ha
    rw [← evalFOStratumStepB_iter_eq t P U k Mprev hwf hMpU hUrules hPhead hPsteps n] at ha
    exact List.mem_toFinset.mpr ((evalFOStratumStepB_inv t P U k Mprev hMpU n).1 a ha)
  have hfixCard : F (F^[U.toFinset.card] S₀) = F^[U.toFinset.card] S₀ :=
    finset_chain_stabilizes_fo U.toFinset F S₀ hinc hsub
  have hcardLe : U.toFinset.card ≤ U.length := List.toFinset_card_le U
  have hfixLen : F (F^[U.length] S₀) = F^[U.length] S₀ := by
    have hstab : ∀ d, F (F^[U.toFinset.card + d] S₀) = F^[U.toFinset.card + d] S₀ := by
      intro d
      induction d with
      | zero => simpa using hfixCard
      | succ m ih =>
        rw [show U.toFinset.card + (m + 1) = (U.toFinset.card + m) + 1 by omega,
          Function.iterate_succ_apply', ih, ih]
    have := hstab (U.length - U.toFinset.card)
    rwa [Nat.add_sub_of_le hcardLe] at this
  apply le_antisymm
  · have hiterLe : ∀ n, F^[n] S₀ ≤ OrderHom.lfp F := by
      intro n
      induction n with
      | zero =>
        change S₀ ⊆ OrderHom.lfp F
        rw [← OrderHom.map_lfp F]
        exact fun a ha => Or.inl ha
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        calc F (F^[m] S₀) ≤ F (OrderHom.lfp F) := F.monotone ih
          _ = OrderHom.lfp F := OrderHom.map_lfp F
    exact hiterLe U.length
  · exact OrderHom.lfp_le F (le_of_eq hfixLen)

private theorem ruleStrataFO_pairwise_lt (Δ : PDDLFODomain) :
    (ruleStrataFO Δ).Pairwise (· < ·) := by
  unfold ruleStrataFO
  set L := eraseDupsEq (Δ.rules.map fun r => Δ.stratum r.headPred)
  have hsorted : (L.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) L
  have hperm : (L.insertionSort (· ≤ ·)).Perm L := List.perm_insertionSort (· ≤ ·) L
  have hnodup : (L.insertionSort (· ≤ ·)).Nodup := hperm.nodup_iff.mpr (nodup_eraseDupsEq _)
  exact (hsorted.and hnodup).imp fun {a b} ⟨hle, hne⟩ => Nat.lt_of_le_of_ne hle hne

private theorem mem_ruleStrataFO_iff (Δ : PDDLFODomain) (k : ℕ) :
    k ∈ ruleStrataFO Δ ↔ ∃ r ∈ Δ.rules, Δ.stratum r.headPred = k := by
  unfold ruleStrataFO
  rw [(List.perm_insertionSort (· ≤ ·) _).mem_iff, mem_eraseDupsEq, List.mem_map]

private theorem foldl_evalFOOneStratumB_eq (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom)
    (hwf : t.WellFormed)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) →
      ⟨r.headPred, r.headVars.map θ⟩ ∈ U)
    (hPhead : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ r.headVars.length ≤ P)
    (hPsteps : ∀ r ∈ t.domain.rules, foSteps (eraseDupsEq t.objs).length r.body ≤ P)
    (ks : List ℕ) (M0 : State) (hM0 : ∀ a ∈ M0, a ∈ U) :
    (∀ a ∈ ks.foldl (evalFOOneStratumB ((t, P), U)) M0, a ∈ U) ∧
    { a | a ∈ ks.foldl (evalFOOneStratumB ((t, P), U)) M0 } =
      ks.foldl (fun S k => OrderHom.lfp
        (stratumFOStep t.domain.rules t.domain.stratum k t.objs.toFinset S))
        { a | a ∈ M0 } := by
  induction ks generalizing M0 with
  | nil => exact ⟨hM0, rfl⟩
  | cons k ks ih =>
    simp only [List.foldl_cons]
    have hM1U : ∀ a ∈ evalFOOneStratumB ((t, P), U) M0 k, a ∈ U :=
      (evalFOStratumStepB_inv t P U k M0 hM0 U.length).1
    have hM1Eq := evalFOOneStratumB_eq_lfp t P U k M0 hwf hM0 hUrules hPhead hPsteps
    obtain ⟨hU', hEq'⟩ := ih (evalFOOneStratumB ((t, P), U) M0 k) hM1U
    rw [hM1Eq] at hEq'
    exact ⟨hU', hEq'⟩

private theorem evalFOStrata_eq_foldl_sorted (R : List PDDLFORule) (strat : PredSym → ℕ)
    (O : Finset ℕ) (base : Set GroundAtom) :
    ∀ (m : ℕ) (ks : List ℕ),
      ks.Pairwise (· < ·) →
      (∀ k, k ∈ ks ↔ k < m ∧ ∃ r ∈ R, strat r.headPred = k) →
      ks.foldl (fun S k => OrderHom.lfp (stratumFOStep R strat k O S)) base =
        evalFOStrata R strat O base m
  | 0, ks, _, hmem => by
    have hnil : ks = [] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
      have := (hmem k).mp hk; omega
    subst hnil; rfl
  | m + 1, ks, hpw, hmem => by
    by_cases hm : m ∈ ks
    · have hne : ks ≠ [] := List.ne_nil_of_mem hm
      have hsplit : ks = ks.dropLast ++ [ks.getLast hne] := (List.dropLast_append_getLast hne).symm
      set last := ks.getLast hne
      set init := ks.dropLast
      have hlastMem : last ∈ ks := List.getLast_mem hne
      have hlastLe : last ≤ m := by
        have := ((hmem last).mp hlastMem).1; omega
      have hpwSplit : (init ++ [last]).Pairwise (· < ·) := by rwa [← hsplit]
      rw [List.pairwise_append] at hpwSplit
      have hmLeLast : m ≤ last := by
        rw [hsplit, List.mem_append, List.mem_singleton] at hm
        rcases hm with hminit | rfl
        · exact Nat.le_of_lt (hpwSplit.2.2 m hminit last (List.mem_singleton_self _))
        · exact le_rfl
      have hlastEq : last = m := Nat.le_antisymm hlastLe hmLeLast
      have hinitMem : ∀ k, k ∈ init ↔ k < m ∧ ∃ r ∈ R, strat r.headPred = k := by
        intro k
        constructor
        · intro hk
          have hkks : k ∈ ks := by rw [hsplit]; exact List.mem_append_left _ hk
          have hlt : k < m := hlastEq ▸ hpwSplit.2.2 k hk last (List.mem_singleton_self _)
          exact ⟨hlt, ((hmem k).mp hkks).2⟩
        · rintro ⟨hlt, hex⟩
          have hkks : k ∈ ks := (hmem k).mpr ⟨by omega, hex⟩
          rw [hsplit, List.mem_append, List.mem_singleton] at hkks
          rcases hkks with h | rfl
          · exact h
          · omega
      rw [hsplit, hlastEq, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [evalFOStrata_eq_foldl_sorted R strat O base m init hpwSplit.1 hinitMem]
      rfl
    · have hmem' : ∀ k, k ∈ ks ↔ k < m ∧ ∃ r ∈ R, strat r.headPred = k := by
        intro k
        exact ⟨fun hk => ⟨by have ⟨hlt, _⟩ := (hmem k).mp hk; have : k ≠ m := fun h => hm (h ▸ hk)
                             omega,
          ((hmem k).mp hk).2⟩, fun ⟨hlt, hex⟩ => (hmem k).mpr ⟨by omega, hex⟩⟩
      have hnoRule : ∀ r ∈ R, strat r.headPred ≠ m := fun r hr heq =>
        hm ((hmem m).mpr ⟨Nat.lt_succ_self m, r, hr, heq⟩)
      have hidle : OrderHom.lfp (stratumFOStep R strat m O (evalFOStrata R strat O base m)) =
          evalFOStrata R strat O base m := le_antisymm (OrderHom.lfp_le _ fun a ha => by
        rcases ha with h1 | ⟨r, hr, hst, _⟩
        · exact h1
        · exact absurd hst (hnoRule r hr)) (by rw [← OrderHom.map_lfp]; exact fun _ => Or.inl)
      rw [evalFOStrata_eq_foldl_sorted R strat O base m ks hpw hmem']
      exact hidle.symm

/-- `evalFODatalogB` computes `t.derivedModel` exactly whenever `s ⊆ U`, `t.WellFormed`, and
`P` is large enough to cover head-variable groundings and formula evaluation steps. -/
theorem evalFODatalogB_iff_derivedModel (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom) (s : State)
    (hwf : t.WellFormed)
    (hsU : ∀ a ∈ s, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) →
      ⟨r.headPred, r.headVars.map θ⟩ ∈ U)
    (hPhead : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ r.headVars.length ≤ P)
    (hPsteps : ∀ r ∈ t.domain.rules, foSteps (eraseDupsEq t.objs).length r.body ≤ P) :
    { a | a ∈ evalFODatalogB t P U s } = t.derivedModel { a | a ∈ s } := by
  dsimp only [evalFODatalogB]; rw [PDDLFOTask.derivedModel_def]
  have hM0U : ∀ a ∈ U.filter fun a => s.contains a, a ∈ U := fun _ ha => (List.mem_filter.mp ha).1
  have hM0Eq : { a | a ∈ U.filter fun a => s.contains a } = { a | a ∈ s } := by
    ext a; simp only [Set.mem_ofPred_eq, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hsU a h, h⟩⟩
  have hfold := (foldl_evalFOOneStratumB_eq t P U hwf hUrules hPhead hPsteps (ruleStrataFO t.domain)
    (U.filter fun a => s.contains a) hM0U).2
  rw [hM0Eq] at hfold; rw [hfold]
  apply evalFOStrata_eq_foldl_sorted t.domain.rules t.domain.stratum t.objs.toFinset { a | a ∈ s }
    t.domain.numStrata (ruleStrataFO t.domain) (ruleStrataFO_pairwise_lt t.domain)
  intro k; rw [mem_ruleStrataFO_iff]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨h ▸ (hwf.1.2.2 r hr).2.2.2.2.2.1, r, hr, h⟩, fun ⟨_, hex⟩ => hex⟩

end Papers.arxiv_2203_09361
