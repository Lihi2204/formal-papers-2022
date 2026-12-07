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

public import Papers.arxiv_2203_09361.PDDLFOEval
public import Papers.arxiv_2203_09361.PDDLUpper
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Exponential-Time Upper Bound for Polynomial-Step Full FO-Rule PDDL Planning

This module proves the `EXP` membership upper bound of Theorem 3 of Borgwardt et al.
(`arXiv:2203.09361`, Section 4) for full FO-body derived-predicate rules (`PDDLFOTask`,
`preliminaries.tex:169-192`):
- `polyStepPDDLFO_mem_EXP`: for any polynomial-time computable unary step bound `p`,
  `polyStepPDDLFOPlan p ∈ EXP encPDDLFOTask`.
- `constStepPDDLFO_mem_EXP`: specialization to constant step bounds `K`, directly used by
  `no_poly_compilation_of_uniform_reduction_fo` for Theorems 5–6 in the full FO-rule PDDL model.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Action Execution and Ground-Step Enumeration for `PDDLFOTask` -/

/-- Apply a ground PDDL step `g` to state `s` within universe `U`, given derived model `M`. -/
@[expose]
def applyFOStepB (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom) (M : State)
    (g : PDDLGroundStep) (s : State) : State :=
  let D := eraseDupsEq t.objs
  let baseEnv := g.action.params.zip g.args
  let added := g.action.effs.flatMap fun e => evalEffectAdds ((((D, P), M), baseEnv), e)
  let deleted := g.action.effs.flatMap fun e => evalEffectDels ((((D, P), M), baseEnv), e)
  U.filter fun a => added.contains a || (s.contains a && !deleted.contains a)

/-- Advance an optional plan state by one ground PDDL step `g` in a `PDDLFOTask`. -/
@[expose]
def stepFOPlanState (par : (PDDLFOTask × ℕ) × List GroundAtom) (cur : Option State)
    (g : PDDLGroundStep) : Option State :=
  let t := par.1.1
  let P := par.1.2
  let U := par.2
  let D := eraseDupsEq t.objs
  match cur with
  | none => none
  | some s =>
    let M := evalFODatalogB t P U s
    if evalFOStack D M (g.action.params.zip g.args) g.action.pre P then
      some (applyFOStepB t P U M g s)
    else
      none

/-- Execute a candidate plan `π` in a `PDDLFOTask` and check whether `t.goal` holds. -/
@[expose]
def execFOPlanB (t : PDDLFOTask) (P : ℕ) (U : List GroundAtom) (π : List PDDLGroundStep) : Bool :=
  let D := eraseDupsEq t.objs
  match π.foldl (stepFOPlanState ((t, P), U)) (some (U.filter fun a => t.init.contains a)) with
  | none => false
  | some s' => evalFOStack D (evalFODatalogB t P U s') [] t.goal P

/-- Enumerate all ground PDDL steps for `t : PDDLFOTask` (up to `P` groundings per schema). -/
@[expose]
def allFOGroundSteps (t : PDDLFOTask) (P : ℕ) : List PDDLGroundStep :=
  let D := eraseDupsEq t.objs
  t.domain.actions.flatMap fun act =>
    let cnt := min P (powCapped P D.length act.params.length)
    (List.range cnt).map fun idx => ⟨act, decodeTuple 0 D act.params.length idx⟩

/-- Padded polynomial-time decider for `polyStepPDDLFOPlan p`. -/
@[expose]
def decidePolyStepPDDLFO (p : ℕ → ℕ) (q : PDDLFOTask × ℕ) : Bool :=
  let t := q.1
  let P := q.2
  if !pddlFOWellFormedB t then false
  else
    let U := pddlFOGroundUniverse t P
    let G := allFOGroundSteps t P
    let K := p (encPDDLFOTask t).length
    (List.range (K + 1)).any fun len =>
      if len == 0 then execFOPlanB t P U []
      else if G.isEmpty then false
      else
        let cnt := min P (powCapped P G.length len)
        (List.range cnt).any fun idx =>
          execFOPlanB t P U (decodeTuple defaultStep G len idx)

/-! ### Polynomial-Time Computability of `decidePolyStepPDDLFO` -/

private theorem poly_evalEffectAtoms_fo (getAtoms : PDDLEffect → List Atom)
    (hget : ComputableInPolyTime getAtoms encPDDLEffect (encList encAtom)) :
    ComputableInPolyTime
      (fun p : (((List ℕ × ℕ) × State) × List (ℕ × ℕ)) × PDDLEffect =>
        let D := p.1.1.1.1
        let P := p.1.1.1.2
        let M := p.1.1.2
        let baseEnv := p.1.2
        let e := p.2
        let vs := eraseDupsEq e.vars
        let cnt := min P (powCapped P D.length vs.length)
        (List.range cnt).flatMap fun idx =>
          let env := vs.zip (decodeTuple 0 D vs.length idx) ++ baseEnv
          if evalFOStack D M env e.cond P then
            (getAtoms e).map fun at_ => at_.ground (envLookup env)
          else [])
      (encPair (encPair (encPair (encPair (encList encNat) encUnary) encState)
        (encList (encPair encNat encNat))) encPDDLEffect)
      encState := by
  let eEnv := encList (encPair encNat encNat)
  let eDP := encPair (encList encNat) encUnary
  let eDPM := encPair eDP encState
  let eCtx := encPair eDPM eEnv
  let eIn := encPair eCtx encPDDLEffect
  have hctx := ComputableInPolyTime.fst eCtx encPDDLEffect
  have he := ComputableInPolyTime.snd eCtx encPDDLEffect
  have hD := (ComputableInPolyTime.fst (encList encNat) encUnary).comp
    ((ComputableInPolyTime.fst eDP encState).comp ((ComputableInPolyTime.fst eDPM eEnv).comp hctx))
  have hP := (ComputableInPolyTime.snd (encList encNat) encUnary).comp
    ((ComputableInPolyTime.fst eDP encState).comp ((ComputableInPolyTime.fst eDPM eEnv).comp hctx))
  have hvs := poly_eraseDupsEq (poly_eff_vars.comp he)
  have hcnt := ComputableInPolyTime.unary_min' hP
    (computableInPolyTime_powCapped.comp
      ((hP.prod ((ComputableInPolyTime.length_list encNat).comp hD)).prod
        ((ComputableInPolyTime.length_list encNat).comp hvs)))
  have hbody : ComputableInPolyTime
      (fun q : ((((List ℕ × ℕ) × State) × List (ℕ × ℕ)) × PDDLEffect) × ℕ =>
        let D := q.1.1.1.1.1
        let P := q.1.1.1.1.2
        let M := q.1.1.1.2
        let baseEnv := q.1.1.2
        let e := q.1.2
        let vs := eraseDupsEq e.vars
        let env := vs.zip (decodeTuple 0 D vs.length q.2) ++ baseEnv
        if evalFOStack D M env e.cond P then
          (getAtoms e).map fun at_ => at_.ground (envLookup env)
        else [])
      (encPair eIn encUnary) encState := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    have hD' := hD.comp hq1
    have hP' := hP.comp hq1
    have hM' := ((ComputableInPolyTime.snd eDP encState).comp
      ((ComputableInPolyTime.fst eDPM eEnv).comp hctx)).comp hq1
    have hbase' := ((ComputableInPolyTime.snd eDPM eEnv).comp hctx).comp hq1
    have he' := he.comp hq1
    have hvs' := hvs.comp hq1
    have hvals := (computableInPolyTime_decodeTuple (encA := encNat) 0).comp
      ((hD'.prod ((ComputableInPolyTime.length_list encNat).comp hvs')).prod hidx)
    have henv := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (((ComputableInPolyTime.zip encNat encNat).comp (hvs'.prod hvals)).prod hbase')
    have hcond := computableInPolyTime_evalFOStack.comp
      (((hD'.prod hM').prod (henv.prod (poly_eff_cond.comp he'))).prod hP')
    have hmap := ComputableInPolyTime.mapWith
      (f := fun z : List (ℕ × ℕ) × Atom => z.2.ground (envLookup z.1))
      poly_atom_ground_env henv (hget.comp he')
    exact ComputableInPolyTime.ite hcond hmap (ComputableInPolyTime.const (encOut := encState) [])
  exact ComputableInPolyTime.flatMapWith
    (f := fun q : ((((List ℕ × ℕ) × State) × List (ℕ × ℕ)) × PDDLEffect) × ℕ =>
      let D := q.1.1.1.1.1
      let P := q.1.1.1.1.2
      let M := q.1.1.1.2
      let baseEnv := q.1.1.2
      let e := q.1.2
      let vs := eraseDupsEq e.vars
      let env := vs.zip (decodeTuple 0 D vs.length q.2) ++ baseEnv
      if evalFOStack D M env e.cond P then
        (getAtoms e).map fun at_ => at_.ground (envLookup env)
      else [])
    hbody ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hcnt)

private theorem poly_applyFOStepB :
    ComputableInPolyTime
      (fun q : ((((PDDLFOTask × ℕ) × List GroundAtom) × State) × PDDLGroundStep) × State =>
        applyFOStepB q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encPDDLFOTask encUnary) encState) encState)
        encPDDLGroundStep) encState) encState := by
  unfold applyFOStepB
  let eTP := encPair encPDDLFOTask encUnary
  let eTPU := encPair eTP encState
  let eTPUM := encPair eTPU encState
  let eTPUMG := encPair eTPUM encPDDLGroundStep
  have h1 := ComputableInPolyTime.fst eTPUMG encState
  have hs := ComputableInPolyTime.snd eTPUMG encState
  have hg := (ComputableInPolyTime.snd eTPUM encPDDLGroundStep).comp h1
  have hM := (ComputableInPolyTime.snd eTPU encState).comp
    ((ComputableInPolyTime.fst eTPUM encPDDLGroundStep).comp h1)
  have hTPU := (ComputableInPolyTime.fst eTPU encState).comp
    ((ComputableInPolyTime.fst eTPUM encPDDLGroundStep).comp h1)
  have hU := (ComputableInPolyTime.snd eTP encState).comp hTPU
  have htp := (ComputableInPolyTime.fst eTP encState).comp hTPU
  have ht := (ComputableInPolyTime.fst encPDDLFOTask encUnary).comp htp
  have hP := (ComputableInPolyTime.snd encPDDLFOTask encUnary).comp htp
  have hD := poly_eraseDupsEq (poly_fotask_objs.comp ht)
  have hact := poly_step_action.comp hg
  have hbase := (ComputableInPolyTime.zip encNat encNat).comp
    ((poly_action_params.comp hact).prod (poly_step_args.comp hg))
  have heffs := poly_action_effs.comp hact
  have hadded := ComputableInPolyTime.flatMapWith (f := evalEffectAdds)
    (poly_evalEffectAtoms_fo PDDLEffect.add poly_eff_add)
    (((hD.prod hP).prod hM).prod hbase) heffs
  have hdeleted := ComputableInPolyTime.flatMapWith (f := evalEffectDels)
    (poly_evalEffectAtoms_fo PDDLEffect.del poly_eff_del)
    (((hD.prod hP).prod hM).prod hbase) heffs
  exact ComputableInPolyTime.filterWith
    (test := fun p : ((State × State) × State) × GroundAtom =>
      p.1.1.1.contains p.2 || (p.1.1.2.contains p.2 && !p.1.2.contains p.2))
    (ComputableInPolyTime.bool_or'
      (poly_list_contains
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.bool_and'
        (poly_list_contains
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
            (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.bool_not.comp
          (poly_list_contains
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _)))))
    ((hadded.prod hs).prod hdeleted) hU

private def stepFOPlanSome
    (p : ((((PDDLFOTask × ℕ) × List GroundAtom) × Option State) × PDDLGroundStep) × State) :
    Option State :=
  let t := p.1.1.1.1.1
  let P := p.1.1.1.1.2
  let U := p.1.1.1.2
  let g := p.1.2
  let s := p.2
  let D := eraseDupsEq t.objs
  let M := evalFODatalogB t P U s
  if evalFOStack D M (g.action.params.zip g.args) g.action.pre P then
    some (applyFOStepB t P U M g s)
  else none

private theorem poly_stepFOPlanState_some :
    ComputableInPolyTime stepFOPlanSome
      (encPair (encPair (encPair (encPair (encPair encPDDLFOTask encUnary) encState)
        (encOption encState)) encPDDLGroundStep) encState) (encOption encState) := by
  let eTPU := encPair (encPair encPDDLFOTask encUnary) encState
  let eIn := encPair (encPair eTPU (encOption encState)) encPDDLGroundStep
  have hp1 := ComputableInPolyTime.fst eIn encState
  have hs := ComputableInPolyTime.snd eIn encState
  have hTPU := (ComputableInPolyTime.fst eTPU (encOption encState)).comp
    ((ComputableInPolyTime.fst (encPair eTPU (encOption encState)) encPDDLGroundStep).comp hp1)
  have hg := (ComputableInPolyTime.snd (encPair eTPU (encOption encState)) encPDDLGroundStep).comp
    hp1
  have htp := (ComputableInPolyTime.fst (encPair encPDDLFOTask encUnary) encState).comp hTPU
  have ht := (ComputableInPolyTime.fst encPDDLFOTask encUnary).comp htp
  have hP := (ComputableInPolyTime.snd encPDDLFOTask encUnary).comp htp
  have hD := poly_eraseDupsEq (poly_fotask_objs.comp ht)
  have hM := (poly_evalFODatalogB.comp (hTPU.prod hs)).of_enc_eq fun _ => rfl
  have hact := poly_step_action.comp hg
  have henv := ((ComputableInPolyTime.zip encNat encNat).comp
    ((poly_action_params.comp hact).prod (poly_step_args.comp hg))).of_enc_eq fun _ => rfl
  have hpre := (computableInPolyTime_evalFOStack.comp
    (((hD.prod hM).prod (henv.prod (poly_action_pre.comp hact))).prod hP)).of_enc_eq fun _ => rfl
  have happ := ((ComputableInPolyTime.optionSome encState).comp
    (poly_applyFOStepB.comp (((hTPU.prod hM).prod hg).prod hs))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.ite hpre happ
    (ComputableInPolyTime.const (encOut := encOption encState) none)).of_enc_eq fun _ => rfl

private theorem poly_stepFOPlanState :
    ComputableInPolyTime
      (fun q : (((PDDLFOTask × ℕ) × List GroundAtom) × Option State) × PDDLGroundStep =>
        stepFOPlanState q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encPDDLFOTask encUnary) encState) (encOption encState))
        encPDDLGroundStep) (encOption encState) := by
  let eTPU := encPair (encPair encPDDLFOTask encUnary) encState
  let eIn := encPair (encPair eTPU (encOption encState)) encPDDLGroundStep
  have hcur := (ComputableInPolyTime.snd eTPU (encOption encState)).comp
    (ComputableInPolyTime.fst (encPair eTPU (encOption encState)) encPDDLGroundStep)
  have h := ComputableInPolyTime.optionElimWithInput
    (encA := eIn) (encB := encState) (encC := encOption encState)
    (body := fun q s => stepFOPlanSome (q, s))
    hcur (ComputableInPolyTime.const (encOut := encOption encState) none)
    poly_stepFOPlanState_some
  exact h.of_enc_eq fun q => by
    congr 1
    rcases q with ⟨⟨⟨⟨t, P⟩, U⟩, cur⟩, g⟩
    cases cur <;> rfl

private theorem length_encOption_state_le_fo (U : List GroundAtom) (o : Option State)
    (h : ∀ s, o = some s → (encState s).length ≤ (encState U).length) :
    (encOption encState o).length ≤ (encState U).length + 1 := by
  cases o with
  | none => simp [encOption]
  | some s =>
    have := h s rfl
    simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, List.length_cons]
    omega

private def execFOPlanGoal
    (p : (((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep) × State) : Bool :=
  evalFOStack (eraseDupsEq p.1.1.1.1.objs)
    (evalFODatalogB p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2) [] p.1.1.1.1.goal p.1.1.1.2

private theorem poly_execFOPlanB_goal :
    ComputableInPolyTime execFOPlanGoal
      (encPair (encPair (encPair (encPair encPDDLFOTask encUnary) encState)
        (encList encPDDLGroundStep)) encState) encBool := by
  let eTPU := encPair (encPair encPDDLFOTask encUnary) encState
  let eIn := encPair eTPU (encList encPDDLGroundStep)
  have hp1 := ComputableInPolyTime.fst eIn encState
  have hs' := ComputableInPolyTime.snd eIn encState
  have hTPU' := (ComputableInPolyTime.fst eTPU (encList encPDDLGroundStep)).comp hp1
  have htp' := (ComputableInPolyTime.fst (encPair encPDDLFOTask encUnary) encState).comp hTPU'
  have ht' := (ComputableInPolyTime.fst encPDDLFOTask encUnary).comp htp'
  have hP' := (ComputableInPolyTime.snd encPDDLFOTask encUnary).comp htp'
  have hD' := poly_eraseDupsEq (poly_fotask_objs.comp ht')
  have hM' := (poly_evalFODatalogB.comp (hTPU'.prod hs')).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_evalFOStack.comp
    (((hD'.prod hM').prod
      ((ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []).prod
        (poly_fotask_goal.comp ht'))).prod hP')).of_enc_eq fun _ => rfl

private theorem poly_execFOPlanB :
    ComputableInPolyTime
      (fun q : ((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep =>
        execFOPlanB q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encPDDLFOTask encUnary) encState) (encList encPDDLGroundStep))
      encBool := by
  let eTPU := encPair (encPair encPDDLFOTask encUnary) encState
  let eIn := encPair eTPU (encList encPDDLGroundStep)
  have hTPU := ComputableInPolyTime.fst eTPU (encList encPDDLGroundStep)
  have hπ := ComputableInPolyTime.snd eTPU (encList encPDDLGroundStep)
  have hU := (ComputableInPolyTime.snd (encPair encPDDLFOTask encUnary) encState).comp hTPU
  have ht := (ComputableInPolyTime.fst encPDDLFOTask encUnary).comp
    ((ComputableInPolyTime.fst (encPair encPDDLFOTask encUnary) encState).comp hTPU)
  have hinit : ComputableInPolyTime
      (fun q : ((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep =>
        some (q.1.2.filter fun a => q.1.1.1.init.contains a))
      eIn (encOption encState) :=
    (ComputableInPolyTime.optionSome encState).comp
      (ComputableInPolyTime.filterWith
        (test := fun p : State × GroundAtom => p.1.contains p.2)
        (poly_list_contains (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
        (poly_fotask_init.comp ht) hU)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := eTPU) (encA := encPDDLGroundStep) (encB := encOption encState)
    (par := fun q => q.1) (list := fun q => q.2)
    (init := fun q => some (q.1.2.filter fun a => q.1.1.1.init.contains a))
    (step := stepFOPlanState)
    hTPU hπ hinit poly_stepFOPlanState
    (invariant := fun q _ o => ∀ s, o = some s → (encState s).length ≤ (encState q.1.2).length)
    (fun q s hs => by
      cases hs
      exact length_encState_filter_le q.1.2 _)
    (fun q _ acc g _ _ s' hs' => by
      unfold stepFOPlanState at hs'
      cases acc with
      | none => simp at hs'
      | some s =>
        dsimp only at hs'
        split_ifs at hs'
        cases hs'
        exact length_encState_filter_le q.1.2 _)
    (size := fun q => (encState q.1.2).length + 1)
    (by
      refine ⟨fun N => N + 1, by fun_prop, fun q => ?_⟩
      simp only [eIn, eTPU, length_encPair]
      omega)
    (fun q _ o _ hinv => length_encOption_state_le_fo q.1.2 o hinv)
  have h := ComputableInPolyTime.optionElimWithInput
    (encA := eIn) (encB := encState) (encC := encBool)
    (body := fun q s' => execFOPlanGoal (q, s'))
    hfold.1 (ComputableInPolyTime.const (encOut := encBool) false) poly_execFOPlanB_goal
  exact h.of_enc_eq fun q => by
    congr 1
    unfold execFOPlanB
    cases q.2.foldl (stepFOPlanState q.1)
      (some (q.1.2.filter fun a => q.1.1.1.init.contains a)) <;> rfl

private theorem poly_allFOGroundSteps_act :
    ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PDDLAction =>
        let cnt := min q.1.2 (powCapped q.1.2 q.1.1.length q.2.params.length)
        (List.range cnt).map fun idx =>
          PDDLGroundStep.mk q.2 (decodeTuple 0 q.1.1 q.2.params.length idx))
      (encPair (encPair (encList encNat) encUnary) encPDDLAction) (encList encPDDLGroundStep) := by
  let eDP := encPair (encList encNat) encUnary
  let eQ := encPair eDP encPDDLAction
  have hD' := (ComputableInPolyTime.fst (encList encNat) encUnary).comp
    (ComputableInPolyTime.fst eDP encPDDLAction)
  have hP' := (ComputableInPolyTime.snd (encList encNat) encUnary).comp
    (ComputableInPolyTime.fst eDP encPDDLAction)
  have ha := ComputableInPolyTime.snd eDP encPDDLAction
  have hplen := (ComputableInPolyTime.length_list encNat).comp (poly_action_params.comp ha)
  have hcnt := (ComputableInPolyTime.unary_min' hP'
    (computableInPolyTime_powCapped.comp
      ((hP'.prod ((ComputableInPolyTime.length_list encNat).comp hD')).prod hplen))).of_enc_eq
    fun _ => rfl
  have hmk : ComputableInPolyTime
      (fun z : ((List ℕ × ℕ) × PDDLAction) × ℕ =>
        PDDLGroundStep.mk z.1.2 (decodeTuple 0 z.1.1.1 z.1.2.params.length z.2))
      (encPair eQ encUnary) encPDDLGroundStep := by
    have hz1 := ComputableInPolyTime.fst eQ encUnary
    have hidx := ComputableInPolyTime.snd eQ encUnary
    have hargs := ((computableInPolyTime_decodeTuple (encA := encNat) 0).comp
      (((hD'.comp hz1).prod (hplen.comp hz1)).prod hidx)).of_enc_eq fun _ => rfl
    exact (poly_step_mk.comp ((ha.comp hz1).prod hargs)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWith (encP := eQ) (encA := encUnary) (encB := encPDDLGroundStep)
    (f := fun z : ((List ℕ × ℕ) × PDDLAction) × ℕ =>
      PDDLGroundStep.mk z.1.2 (decodeTuple 0 z.1.1.1 z.1.2.params.length z.2))
    hmk ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hcnt)).of_enc_eq fun _ => rfl

private theorem poly_allFOGroundSteps :
    ComputableInPolyTime (fun p : PDDLFOTask × ℕ => allFOGroundSteps p.1 p.2)
      (encPair encPDDLFOTask encUnary) (encList encPDDLGroundStep) := by
  have ht := ComputableInPolyTime.fst encPDDLFOTask encUnary
  have hP := ComputableInPolyTime.snd encPDDLFOTask encUnary
  have hD := poly_eraseDupsEq (poly_fotask_objs.comp ht)
  exact (ComputableInPolyTime.flatMapWith
    (encP := encPair (encList encNat) encUnary) (encA := encPDDLAction)
    (encB := encPDDLGroundStep)
    (f := fun q : (List ℕ × ℕ) × PDDLAction =>
      let cnt := min q.1.2 (powCapped q.1.2 q.1.1.length q.2.params.length)
      (List.range cnt).map fun idx =>
        PDDLGroundStep.mk q.2 (decodeTuple 0 q.1.1 q.2.params.length idx))
    poly_allFOGroundSteps_act (hD.prod hP)
    (poly_fodom_actions.comp (poly_fotask_domain.comp ht))).of_enc_eq fun _ => rfl

private theorem poly_decidePolyStepPDDLFO {p : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encUnary) :
    ComputableInPolyTime (decidePolyStepPDDLFO p) (encPair encPDDLFOTask encUnary) encBool := by
  unfold decidePolyStepPDDLFO
  let eIn := encPair encPDDLFOTask encUnary
  let eTPU := encPair eIn encState
  let eCtx := encPair eTPU (encList encPDDLGroundStep)
  have ht := ComputableInPolyTime.fst encPDDLFOTask encUnary
  have hwf := poly_pddlFOWellFormedB.comp ht
  have hU := poly_pddlFOGroundUniverse
  have hG := poly_allFOGroundSteps
  have htBits : ComputableInPolyTime (fun q : PDDLFOTask × ℕ => encPDDLFOTask q.1) eIn encBits :=
    (ComputableInPolyTime.of_eq (f := fun t : PDDLFOTask => encPDDLFOTask t)
      (encIn := encPDDLFOTask) (encOut := encBits) fun _ => rfl).comp ht
  have htLen := ComputableInPolyTime.length_bits.comp htBits
  have hK := hp.comp htLen
  have hK1 := ComputableInPolyTime.unary_add.comp
    (hK.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hlenCheck : ComputableInPolyTime
      (fun z : (((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep) × ℕ =>
        if z.2 == 0 then execFOPlanB z.1.1.1.1 z.1.1.1.2 z.1.1.2 []
        else if z.1.2.isEmpty then false
        else
          let cnt := min z.1.1.1.2 (powCapped z.1.1.1.2 z.1.2.length z.2)
          (List.range cnt).any fun idx =>
            execFOPlanB z.1.1.1.1 z.1.1.1.2 z.1.1.2 (decodeTuple defaultStep z.1.2 z.2 idx))
      (encPair eCtx encUnary) encBool := by
    have hz1 := ComputableInPolyTime.fst eCtx encUnary
    have hlen := ComputableInPolyTime.snd eCtx encUnary
    have hTPU' := (ComputableInPolyTime.fst eTPU (encList encPDDLGroundStep)).comp hz1
    have hG' := (ComputableInPolyTime.snd eTPU (encList encPDDLGroundStep)).comp hz1
    have hP' := (ComputableInPolyTime.snd encPDDLFOTask encUnary).comp
      ((ComputableInPolyTime.fst eIn encState).comp hTPU')
    have hlen0 := ComputableInPolyTime.beq hlen (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hexec0 := poly_execFOPlanB.comp
      (hTPU'.prod (ComputableInPolyTime.const (encOut := encList encPDDLGroundStep) []))
    have hGemp := (ComputableInPolyTime.listIsEmpty' encPDDLGroundStep).comp hG'
    have hcnt := ComputableInPolyTime.unary_min' hP'
      (computableInPolyTime_powCapped.comp
        ((hP'.prod ((ComputableInPolyTime.length_list encPDDLGroundStep).comp hG')).prod hlen))
    have hidxCheck : ComputableInPolyTime
        (fun w : ((((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep) × ℕ) × ℕ =>
          execFOPlanB w.1.1.1.1.1 w.1.1.1.1.2 w.1.1.1.2
            (decodeTuple defaultStep w.1.1.2 w.1.2 w.2))
        (encPair (encPair eCtx encUnary) encUnary) encBool := by
      have hw1 := ComputableInPolyTime.fst (encPair eCtx encUnary) encUnary
      have hidx := ComputableInPolyTime.snd (encPair eCtx encUnary) encUnary
      have hplan :=
        (computableInPolyTime_decodeTuple (encA := encPDDLGroundStep) defaultStep).comp
          (((hG'.comp hw1).prod (hlen.comp hw1)).prod hidx)
      exact poly_execFOPlanB.comp ((hTPU'.comp hw1).prod hplan)
    have hanyIdx := ComputableInPolyTime.anyWith
      (test := fun w : ((((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep) × ℕ) × ℕ =>
        execFOPlanB w.1.1.1.1.1 w.1.1.1.1.2 w.1.1.1.2
          (decodeTuple defaultStep w.1.1.2 w.1.2 w.2))
      hidxCheck ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hcnt)
    exact ComputableInPolyTime.ite hlen0 hexec0
      (ComputableInPolyTime.ite hGemp (ComputableInPolyTime.const (encOut := encBool) false)
        hanyIdx)
  have hanyLen := ComputableInPolyTime.anyWith
    (test := fun z : (((PDDLFOTask × ℕ) × List GroundAtom) × List PDDLGroundStep) × ℕ =>
      if z.2 == 0 then execFOPlanB z.1.1.1.1 z.1.1.1.2 z.1.1.2 []
      else if z.1.2.isEmpty then false
      else
        let cnt := min z.1.1.1.2 (powCapped z.1.1.1.2 z.1.2.length z.2)
        (List.range cnt).any fun idx =>
          execFOPlanB z.1.1.1.1 z.1.1.1.2 z.1.1.2 (decodeTuple defaultStep z.1.2 z.2 idx))
    hlenCheck ((ComputableInPolyTime.id'.prod hU).prod hG)
    (ComputableInPolyTime.range.comp hK1)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hwf)
    (ComputableInPolyTime.const (encOut := encBool) false) hanyLen

/-! ### Semantic Correctness of `applyFOStepB`, `execFOPlanB`, and `decidePolyStepPDDLFO` -/

private theorem envLookup_append_mem_fo {l₁ l₂ : List (ℕ × ℕ)} {v : ℕ}
    (hv : ∃ x, (v, x) ∈ l₁) :
    envLookup (l₁ ++ l₂) v = envLookup l₁ v := by
  induction l₁ with
  | nil => simp at hv
  | cons kv tl ih =>
    rcases kv with ⟨k, val⟩
    simp only [List.cons_append, envLookup_cons, Function.update_apply]
    by_cases h : v = k
    · simp [h]
    · simp only [h, ↓reduceIte]
      rcases hv with ⟨x, hx⟩
      rw [List.mem_cons] at hx
      rcases hx with heq | hmem
      · cases heq; exact absurd rfl h
      · exact ih ⟨x, hmem⟩

private theorem envLookup_append_not_mem_fo {l₁ l₂ : List (ℕ × ℕ)} {v : ℕ}
    (hv : ∀ x, (v, x) ∉ l₁) :
    envLookup (l₁ ++ l₂) v = envLookup l₂ v := by
  induction l₁ with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, val⟩
    simp only [List.cons_append, envLookup_cons, Function.update_apply]
    have hne : v ≠ k := fun h => hv val (by rw [h]; exact List.mem_cons_self)
    simp only [hne, ↓reduceIte]
    exact ih fun x hx => hv x (List.mem_cons_of_mem _ hx)

private theorem assignParams_mem_or_zero_fo (params args : List ℕ) (v : ℕ) :
    assignParams params args (fun _ => 0) v = 0 ∨
      assignParams params args (fun _ => 0) v ∈ args := by
  induction params generalizing args with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    cases args with
    | nil => exact Or.inl rfl
    | cons a as =>
      simp only [assignParams_eq3, Function.update_apply]
      by_cases h : v = p
      · simp only [h, ↓reduceIte]; exact Or.inr List.mem_cons_self
      · simp only [h, ↓reduceIte]
        rcases ih as with h0 | hm
        · exact Or.inl h0
        · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem evalEffectAtoms_mem_iff_fo (t : PDDLFOTask) (P : ℕ) (M : State)
    (g : PDDLGroundStep) (e : PDDLEffect) (getAtoms : PDDLEffect → List Atom)
    (s : Set GroundAtom) (hM : { a | a ∈ M } = t.derivedModel s)
    (he : e ∈ g.action.effs)
    (_hargsLen : g.args.length = g.action.params.length)
    (hPvars : (eraseDupsEq t.objs).length ^ (eraseDupsEq e.vars).length ≤ P)
    (hPcond : foSteps (eraseDupsEq t.objs).length e.cond ≤ P)
    (a : GroundAtom) :
    (a ∈ (List.range (min P (powCapped P (eraseDupsEq t.objs).length
        (eraseDupsEq e.vars).length))).flatMap fun idx =>
      let env := (eraseDupsEq e.vars).zip
        (decodeTuple 0 (eraseDupsEq t.objs) (eraseDupsEq e.vars).length idx) ++
        g.action.params.zip g.args
      if evalFOStack (eraseDupsEq t.objs) M env e.cond P then
        (getAtoms e).map fun at_ => at_.ground (envLookup env)
      else []) ↔
    ∃ σ, t.EffectFires s g e σ ∧ ∃ at_ ∈ getAtoms e, a = at_.ground σ := by
  set D := eraseDupsEq t.objs
  set vs := eraseDupsEq e.vars
  have hDtoFin : D.toFinset = t.objs.toFinset := by
    ext x; simp [D, mem_eraseDupsEq]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨idx, hidx, hmem⟩
    rw [List.mem_range] at hidx
    dsimp only at hmem
    split_ifs at hmem with hcond
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨at_, hat, rfl⟩
      set vals := decodeTuple 0 D vs.length idx
      set env := vs.zip vals ++ g.action.params.zip g.args
      refine ⟨envLookup env, ⟨he, ?_, ?_, ?_⟩, at_, hat, rfl⟩
      · intro v hv
        have hvVs : v ∈ vs := mem_eraseDupsEq.mpr hv
        have hvsPos : 0 < vs.length := List.length_pos_of_mem hvVs
        have hDne : D ≠ [] := by
          intro hnil
          have h0 : D.length ^ vs.length = 0 := by
            rw [hnil, List.length_nil, zero_pow (by omega)]
          have hp0 : powCapped P D.length vs.length = 0 := by
            rw [powCapped_eq_of_le P D.length vs.length (by omega), h0]
          rw [hp0, Nat.min_eq_right (Nat.zero_le _)] at hidx
          omega
        have hlen : vals.length = vs.length := decodeTuple_length 0 D vs.length idx
        have hmemVals : ∀ (xs ys : List ℕ), xs.length = ys.length → ∀ w,
            (∃ x, (w, x) ∈ xs.zip ys) → envLookup (xs.zip ys) w ∈ ys := by
          intro xs; induction xs with
          | nil => intro ys _ w hw; simp at hw
          | cons u us ih =>
            intro ys hxy w hw
            cases ys with
            | nil => simp at hxy
            | cons y ys =>
              simp only [List.zip_cons_cons, envLookup_cons, Function.update_apply]
              by_cases hwu : w = u
              · simp [hwu]
              · simp only [hwu, ↓reduceIte]
                rcases hw with ⟨x, hx⟩
                rw [List.zip_cons_cons, List.mem_cons] at hx
                rcases hx with heq | htl
                · cases heq; exact absurd rfl hwu
                · exact List.mem_cons_of_mem _ (ih ys (by simp at hxy; omega) w ⟨x, htl⟩)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvVs
        have hmemZip : (vs[i], vals[i]'(by omega)) ∈ vs.zip vals := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [hlen, hi], by simp⟩
        rw [envLookup_append_mem_fo ⟨vals[i]'(by omega), hmemZip⟩]
        exact List.mem_toFinset.mpr (mem_eraseDupsEq.mp
          (decodeTuple_mem 0 hDne vs.length idx
            (hmemVals vs vals hlen.symm vs[i] ⟨vals[i]'(by omega), hmemZip⟩)))
      · intro v hv
        have hnotZip : ∀ x, (v, x) ∉ vs.zip vals := fun x hx =>
          hv (mem_eraseDupsEq.mp (List.of_mem_zip hx).1)
        rw [envLookup_append_not_mem_fo hnotZip,
          envLookup_zip_eq_assignParams g.action.params g.args v]
      · rw [evalFOStack_iff_evalCW D M env e.cond hPcond, hDtoFin, hM] at hcond
        exact hcond
    · simp at hmem
  · rintro ⟨σ, ⟨_, hσin, hσout, hσcond⟩, at_, hat, rfl⟩
    let vals := vs.map σ
    have hvalsLen : vals.length = vs.length := List.length_map _
    have hvalsMem : ∀ x ∈ vals, x ∈ D := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact mem_eraseDupsEq.mpr (List.mem_toFinset.mp (hσin v (mem_eraseDupsEq.mp hv)))
    obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D hvalsLen hvalsMem
    refine ⟨idx, ?_, ?_⟩
    · rw [List.mem_range, powCapped_eq_of_le P D.length vs.length hPvars, Nat.min_eq_right hPvars]
      exact hidx
    · dsimp only
      rw [hdec]
      set env := vs.zip vals ++ g.action.params.zip g.args
      have henvEq : envLookup env = σ := by
        funext v
        by_cases hv : v ∈ e.vars
        · have hvVs : v ∈ vs := mem_eraseDupsEq.mpr hv
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvVs
          have hmemZip : (vs[i], vals[i]'(by omega)) ∈ vs.zip vals := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [hvalsLen, hi], by simp⟩
          rw [envLookup_append_mem_fo ⟨vals[i]'(by omega), hmemZip⟩]
          have hnd : vs.Nodup := nodup_eraseDupsEq _
          exact envLookup_zip_of_nodup hnd hvalsLen.symm
            (fun j hj => List.getElem_map σ) (List.getElem_mem hi)
        · have hnotZip : ∀ x, (v, x) ∉ vs.zip vals := fun x hx =>
            hv (mem_eraseDupsEq.mp (List.of_mem_zip hx).1)
          rw [envLookup_append_not_mem_fo hnotZip,
            envLookup_zip_eq_assignParams g.action.params g.args v, hσout v hv]
      have hcondTrue : evalFOStack D M env e.cond P = true := by
        rw [evalFOStack_iff_evalCW D M env e.cond hPcond, hDtoFin, hM, henvEq]
        exact hσcond
      rw [hcondTrue]
      simp only [↓reduceIte, henvEq, List.mem_map]
      exact ⟨at_, hat, rfl⟩

private def PDDLFOBudgetOk (t : PDDLFOTask) (P K : ℕ) : Prop :=
  let D := eraseDupsEq t.objs
  let D0 := eraseDupsEq (0 :: t.objs)
  (∀ r ∈ t.domain.rules, D0.length ^ r.headVars.length ≤ P) ∧
  (∀ r ∈ t.domain.rules, D.length ^ r.headVars.length ≤ P) ∧
  (∀ r ∈ t.domain.rules, foSteps D.length r.body ≤ P) ∧
  (∀ act ∈ t.domain.actions, D.length ^ act.params.length ≤ P) ∧
  (∀ act ∈ t.domain.actions, foSteps D.length act.pre ≤ P) ∧
  (∀ act ∈ t.domain.actions, ∀ e ∈ act.effs, D.length ^ (eraseDupsEq e.vars).length ≤ P) ∧
  (∀ act ∈ t.domain.actions, ∀ e ∈ act.effs, foSteps D.length e.cond ≤ P) ∧
  (∀ act ∈ t.domain.actions, ∀ e ∈ act.effs, ∀ at_ ∈ e.add,
    D0.length ^ (atomVarsList at_).length ≤ P) ∧
  foSteps D.length t.goal ≤ P ∧
  ∀ len ≤ K, (allFOGroundSteps t P).length ^ len ≤ P

private theorem applyFOStepB_eq (t : PDDLFOTask) (P K : ℕ) (hB : PDDLFOBudgetOk t P K)
    (M s : State) (g : PDDLGroundStep)
    (hsU : ∀ a ∈ s, a ∈ pddlFOGroundUniverse t P)
    (hM : { a | a ∈ M } = t.derivedModel { a | a ∈ s })
    (hgAct : g.action ∈ t.domain.actions)
    (hgLen : g.args.length = g.action.params.length)
    (hgObjs : ∀ o ∈ g.args, o ∈ t.objs.toFinset) :
    (∀ a ∈ applyFOStepB t P (pddlFOGroundUniverse t P) M g s, a ∈ pddlFOGroundUniverse t P) ∧
    { a | a ∈ applyFOStepB t P (pddlFOGroundUniverse t P) M g s } =
      t.apply { a | a ∈ s } g := by
  refine ⟨fun a ha => (List.mem_filter.mp ha).1, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, applyFOStepB, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_flatMap,
    PDDLFOTask.apply_def]
  have haddIff : (∃ e ∈ g.action.effs,
      a ∈ evalEffectAdds ((((eraseDupsEq t.objs, P), M), g.action.params.zip g.args), e)) ↔
      ∃ e σ, t.EffectFires { a | a ∈ s } g e σ ∧ ∃ at_ ∈ e.add, a = at_.ground σ := by
    constructor
    · rintro ⟨e, he, hae⟩
      obtain ⟨σ, hfire, hat⟩ := (evalEffectAtoms_mem_iff_fo t P M g e PDDLEffect.add { a | a ∈ s }
        hM he hgLen (hB.2.2.2.2.2.1 g.action hgAct e he)
        (hB.2.2.2.2.2.2.1 g.action hgAct e he) a).mp hae
      exact ⟨e, σ, hfire, hat⟩
    · rintro ⟨e, σ, hfire, hat⟩
      exact ⟨e, hfire.1, (evalEffectAtoms_mem_iff_fo t P M g e PDDLEffect.add { a | a ∈ s }
        hM hfire.1 hgLen (hB.2.2.2.2.2.1 g.action hgAct e hfire.1)
        (hB.2.2.2.2.2.2.1 g.action hgAct e hfire.1) a).mpr ⟨σ, hfire, hat⟩⟩
  have hdelIff : (¬∃ e ∈ g.action.effs,
      a ∈ evalEffectDels ((((eraseDupsEq t.objs, P), M), g.action.params.zip g.args), e)) ↔
      ∀ e σ, t.EffectFires { a | a ∈ s } g e σ → ∀ at_ ∈ e.del, a ≠ at_.ground σ := by
    constructor
    · intro hnd e σ hfire at_ hat heq
      apply hnd
      exact ⟨e, hfire.1, (evalEffectAtoms_mem_iff_fo t P M g e PDDLEffect.del { a | a ∈ s }
        hM hfire.1 hgLen (hB.2.2.2.2.2.1 g.action hgAct e hfire.1)
        (hB.2.2.2.2.2.2.1 g.action hgAct e hfire.1) a).mpr ⟨σ, hfire, at_, hat, heq⟩⟩
    · rintro hnd ⟨e, he, hae⟩
      obtain ⟨σ, hfire, at_, hat, heq⟩ := (evalEffectAtoms_mem_iff_fo t P M g e PDDLEffect.del
        { a | a ∈ s } hM he hgLen (hB.2.2.2.2.2.1 g.action hgAct e he)
        (hB.2.2.2.2.2.2.1 g.action hgAct e he) a).mp hae
      exact hnd e σ hfire at_ hat heq
  rw [haddIff, hdelIff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨e, σ, hfire, at_, hat, rfl⟩ | ⟨has, _⟩
    · refine mem_pddlFOGroundUniverse_add hgAct hfire.1 hat ?_
        (hB.2.2.2.2.2.2.2.1 g.action hgAct e hfire.1 at_ hat)
      intro v _
      by_cases hv : v ∈ e.vars
      · exact Or.inr (hfire.2.1 v hv)
      · rw [hfire.2.2.1 v hv]
        rcases assignParams_mem_or_zero_fo g.action.params g.args v with h0 | hm
        · exact Or.inl h0
        · exact Or.inr (hgObjs _ hm)
    · exact hsU a has

private theorem mem_allFOGroundSteps_iff (t : PDDLFOTask) (P K : ℕ) (hB : PDDLFOBudgetOk t P K)
    (g : PDDLGroundStep) :
    g ∈ allFOGroundSteps t P ↔
      g.action ∈ t.domain.actions ∧ g.args.length = g.action.params.length ∧
      ∀ o ∈ g.args, o ∈ t.objs.toFinset := by
  unfold allFOGroundSteps
  set D := eraseDupsEq t.objs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨act, hact, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨idx, hidx, rfl⟩
    rw [List.mem_range] at hidx
    refine ⟨hact, decodeTuple_length 0 D act.params.length idx, ?_⟩
    intro o ho
    have hpos : 0 < act.params.length := by
      have := List.length_pos_of_mem ho
      rw [decodeTuple_length] at this
      exact this
    have hDne : D ≠ [] := by
      intro hnil
      have h0 : D.length ^ act.params.length = 0 := by
        rw [hnil, List.length_nil, zero_pow (by omega)]
      have hp0 : powCapped P D.length act.params.length = 0 := by
        rw [powCapped_eq_of_le P D.length act.params.length (by omega), h0]
      rw [hp0, Nat.min_eq_right (Nat.zero_le _)] at hidx
      omega
    exact List.mem_toFinset.mpr
      (mem_eraseDupsEq.mp (decodeTuple_mem 0 hDne act.params.length idx ho))
  · rintro ⟨hact, hlen, hobjs⟩
    have hmemD : ∀ o ∈ g.args, o ∈ D := fun o ho =>
      mem_eraseDupsEq.mpr (List.mem_toFinset.mp (hobjs o ho))
    obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D hlen hmemD
    refine ⟨g.action, hact, List.mem_map.mpr ⟨idx, ?_, ?_⟩⟩
    · have hPa := hB.2.2.2.1 g.action hact
      rw [List.mem_range, powCapped_eq_of_le P D.length g.action.params.length hPa,
        Nat.min_eq_right hPa]
      exact hidx
    · cases g; simp only [PDDLGroundStep.mk.injEq, true_and]; exact hdec

private theorem execFOPlanB_iff_isPlan (t : PDDLFOTask) (P K : ℕ) (hwf : t.WellFormed)
    (hB : PDDLFOBudgetOk t P K) (π : List PDDLGroundStep)
    (hπ : ∀ g ∈ π, g ∈ allFOGroundSteps t P) :
    execFOPlanB t P (pddlFOGroundUniverse t P) π = true ↔ t.IsPlan π := by
  set U := pddlFOGroundUniverse t P
  set D := eraseDupsEq t.objs
  have hDtoFin : D.toFinset = t.objs.toFinset := by ext x; simp [D, mem_eraseDupsEq]
  have hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.headVars, θ v ∈ t.objs.toFinset) →
      ⟨r.headPred, r.headVars.map θ⟩ ∈ U := fun r hr θ hθ =>
    mem_pddlFOGroundUniverse_rule hr (hwf.1.2.2 r hr).2.2.1 hθ (hB.1 r hr)
  have hfold : ∀ (steps : List PDDLGroundStep), (∀ g ∈ steps, g ∈ allFOGroundSteps t P) →
      ∀ (s : State), (∀ a ∈ s, a ∈ U) →
        (∃ s', steps.foldl (stepFOPlanState ((t, P), U)) (some s) = some s' ∧
          (∀ a ∈ s', a ∈ U) ∧ t.Executes { a | a ∈ s } steps { a | a ∈ s' }) ∨
        (steps.foldl (stepFOPlanState ((t, P), U)) (some s) = none ∧
          ¬∃ S', t.Executes { a | a ∈ s } steps S') := by
    intro steps
    induction steps with
    | nil =>
      intro _ s hsU
      exact Or.inl ⟨s, rfl, hsU, rfl⟩
    | cons g rest ih =>
      intro hmem s hsU
      have hgAll := (mem_allFOGroundSteps_iff t P K hB g).mp (hmem g List.mem_cons_self)
      have hM : { a | a ∈ evalFODatalogB t P U s } = t.derivedModel { a | a ∈ s } :=
        evalFODatalogB_iff_derivedModel t P U s hwf hsU hUrules hB.2.1 hB.2.2.1
      have hpreIff : evalFOStack D (evalFODatalogB t P U s) (g.action.params.zip g.args)
          g.action.pre P = true ↔ t.Applicable { a | a ∈ s } g := by
        rw [evalFOStack_iff_evalCW D _ _ _ (hB.2.2.2.2.1 g.action hgAll.1), hDtoFin, hM,
          show envLookup (g.action.params.zip g.args) =
            assignParams g.action.params g.args (fun _ => 0) from
            funext (envLookup_zip_eq_assignParams g.action.params g.args)]
        exact ⟨fun h => ⟨hgAll.1, hgAll.2.1, hgAll.2.2, h⟩, fun h => h.2.2.2⟩
      simp only [List.foldl_cons, stepFOPlanState]
      by_cases hpre : evalFOStack D (evalFODatalogB t P U s) (g.action.params.zip g.args)
          g.action.pre P = true
      · rw [hpre]
        simp only [↓reduceIte]
        have happ := applyFOStepB_eq t P K hB (evalFODatalogB t P U s) s g hsU hM
          hgAll.1 hgAll.2.1 hgAll.2.2
        rcases ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) _ happ.1 with
          ⟨s', hres, hs'U, hexec⟩ | ⟨hnone, hno⟩
        · rw [happ.2] at hexec
          exact Or.inl ⟨s', hres, hs'U, hpreIff.mp hpre, hexec⟩
        · rw [happ.2] at hno
          exact Or.inr ⟨hnone, fun ⟨S', _, hrest⟩ => hno ⟨S', hrest⟩⟩
      · have hpreF : evalFOStack D (evalFODatalogB t P U s) (g.action.params.zip g.args)
            g.action.pre P = false := Bool.eq_false_iff.mpr hpre
        rw [hpreF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfoldNone : ∀ (l : List PDDLGroundStep),
            l.foldl (stepFOPlanState ((t, P), U)) none = none := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ihl => simpa [stepFOPlanState] using ihl
        exact Or.inr ⟨hfoldNone rest, fun ⟨S', happ, _⟩ => hpre (hpreIff.mpr happ)⟩
  have hinitU : ∀ a ∈ U.filter fun a => t.init.contains a, a ∈ U := fun a ha =>
    (List.mem_filter.mp ha).1
  have hinitEq : { a | a ∈ U.filter fun a => t.init.contains a } = { a | a ∈ t.init } := by
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨mem_pddlFOGroundUniverse_init h, h⟩⟩
  dsimp only [execFOPlanB, PDDLFOTask.IsPlan_def]
  rcases hfold π hπ (U.filter fun a => t.init.contains a) hinitU with
    ⟨s', hres, hs'U, hexec⟩ | ⟨hnone, hno⟩
  · rw [hres]
    rw [hinitEq] at hexec
    have hM' := evalFODatalogB_iff_derivedModel t P U s' hwf hs'U hUrules hB.2.1 hB.2.2.1
    rw [evalFOStack_iff_evalCW D _ [] t.goal hB.2.2.2.2.2.2.2.2.1, hDtoFin, hM']
    have henv0 : envLookup [] = fun _ => 0 := rfl
    rw [henv0]
    constructor
    · intro hg; exact ⟨{ a | a ∈ s' }, hexec, hg⟩
    · rintro ⟨S', hexec', hg⟩
      have hdet : ∀ (l : List PDDLGroundStep) (S₀ S₁ S₂ : Set GroundAtom),
          t.Executes S₀ l S₁ → t.Executes S₀ l S₂ → S₁ = S₂ := by
        intro l; induction l with
        | nil => intro _ _ _ h1 h2; exact h1.trans h2.symm
        | cons _ _ ihl => intro _ _ _ h1 h2; exact ihl _ _ _ h1.2 h2.2
      rwa [hdet π _ _ _ hexec hexec']
  · rw [hnone]
    rw [hinitEq] at hno
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨S', hexec', _⟩
    exact hno ⟨S', hexec'⟩

private theorem decidePolyStepPDDLFO_iff (p : ℕ → ℕ) (t : PDDLFOTask) (P : ℕ)
    (hB : PDDLFOBudgetOk t P (p (encPDDLFOTask t).length)) :
    decidePolyStepPDDLFO p (t, P) = true ↔ t ∈ polyStepPDDLFOPlan p := by
  dsimp only [decidePolyStepPDDLFO, polyStepPDDLFOPlan_def]
  by_cases hwf : t.WellFormed
  · have hwfB : pddlFOWellFormedB t = true := (pddlFOWellFormedB_iff t).mpr hwf
    simp only [hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwf, true_and,
      Set.mem_ofPred_eq]
    rw [List.any_eq_true]
    set G := allFOGroundSteps t P
    set K := p (encPDDLFOTask t).length
    constructor
    · rintro ⟨len, hlen, hok⟩
      rw [List.mem_range] at hlen
      by_cases h0 : len = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hok
        exact ⟨[], (execFOPlanB_iff_isPlan t P K hwf hB [] (by simp)).mp hok, Nat.zero_le _⟩
      · simp only [beq_iff_eq, h0, ↓reduceIte] at hok
        by_cases hGemp : G.isEmpty = true
        · simp [hGemp] at hok
        · have hGempF : G.isEmpty = false := Bool.eq_false_iff.mpr hGemp
          simp only [hGempF, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hok
          rcases hok with ⟨idx, _, hexec⟩
          have hGne : G ≠ [] := by simpa [List.isEmpty_iff] using hGemp
          have hmemG : ∀ g ∈ decodeTuple defaultStep G len idx, g ∈ G :=
            fun g hg => decodeTuple_mem defaultStep hGne len idx hg
          exact ⟨decodeTuple defaultStep G len idx,
            (execFOPlanB_iff_isPlan t P K hwf hB _ hmemG).mp hexec,
            by rw [decodeTuple_length]; omega⟩
    · rintro ⟨π, hplan, hlen⟩
      refine ⟨π.length, List.mem_range.mpr (by omega), ?_⟩
      have hπG : ∀ g ∈ π, g ∈ G := by
        have hstepMem : ∀ (l : List PDDLGroundStep) (S₀ S' : Set GroundAtom),
            t.Executes S₀ l S' → ∀ g ∈ l, g ∈ G := by
          intro l; induction l with
          | nil => intro _ _ _ _ hg; simp at hg
          | cons g rest ih =>
            intro S₀ S' ⟨happ, hrest⟩ x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact (mem_allFOGroundSteps_iff t P K hB x).mpr ⟨happ.1, happ.2.1, happ.2.2.1⟩
            · exact ih _ _ hrest x hx
        rcases hplan with ⟨S', hexec, _⟩
        exact hstepMem π _ _ hexec
      by_cases h0 : π.length = 0
      · have hnil : π = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil
        simpa using (execFOPlanB_iff_isPlan t P K hwf hB [] (by simp)).mpr hplan
      · simp only [beq_iff_eq, h0, ↓reduceIte]
        have hGne : G ≠ [] := by
          cases π with
          | nil => simp at h0
          | cons g _ => exact List.ne_nil_of_mem (hπG g List.mem_cons_self)
        have hGemp : G.isEmpty = false := by simp [hGne]
        simp only [hGemp, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
        obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq defaultStep G (rfl : π.length = π.length)
          hπG
        have hPlen := hB.2.2.2.2.2.2.2.2.2 π.length hlen
        refine ⟨idx, ?_, ?_⟩
        · rw [List.mem_range, powCapped_eq_of_le P G.length π.length hPlen, Nat.min_eq_right hPlen]
          exact hidx
        · rw [hdec]
          exact (execFOPlanB_iff_isPlan t P K hwf hB π hπG).mpr hplan
  · have hwfB : pddlFOWellFormedB t = false :=
      Bool.eq_false_iff.mpr fun h => hwf ((pddlFOWellFormedB_iff t).mp h)
    simp [hwfB, hwf]

/-! ### Encoding Size Bounds & `EXP` Membership for `polyStepPDDLFOPlan` -/

private theorem list_length_le_encList_fo {α : Type*} {encA : α ↪ List Bool} (l : List α) :
    l.length ≤ (encList encA l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons _ _ ih => simp [encList_cons, length_frame]; omega

private theorem fobudgetOk_of_two_pow (p : ℕ → ℕ) (t : PDDLFOTask) :
    PDDLFOBudgetOk t
      (2 ^ (((encPDDLFOTask t).length + 2) ^ 2 * (p (encPDDLFOTask t).length + 2) + 10))
      (p (encPDDLFOTask t).length) := by
  set n := (encPDDLFOTask t).length
  set K := p n
  set P := 2 ^ ((n + 2) ^ 2 * (K + 2) + 10)
  have htaskLen : n = (encPair encPDDLFODomain
      (encPair (encList encNat) (encPair encState encFOFormula))
      (t.domain, (t.objs, (t.init, t.goal)))).length := rfl
  simp only [length_encPair] at htaskLen
  have hdomLe : (encPDDLFODomain t.domain).length ≤ n := by omega
  have hobjsLen : t.objs.length ≤ n := by
    have := list_length_le_encList_fo (encA := encNat) t.objs; omega
  have hgoalLe : (encFOFormula t.goal).length ≤ n := by omega
  have hdomEnc : (encPDDLFODomain t.domain).length =
      (encPair (encList encPredSym)
        (encPair (encList encPredSym)
          (encPair (encList encPDDLAction)
            (encPair (encList encPDDLFORule)
              (encPair encNat (encList (encPair encPredSym encNat))))))
        (t.domain.basePreds, (t.domain.derPreds,
          (t.domain.actions, (t.domain.rules,
            (t.domain.numStrata, t.domain.strataTable)))))).length := rfl
  simp only [length_encPair] at hdomEnc
  have hrulesLe : (encList encPDDLFORule t.domain.rules).length ≤ n := by omega
  have hactsLe : (encList encPDDLAction t.domain.actions).length ≤ n := by omega
  have hDle : (eraseDupsEq t.objs).length ≤ n := le_trans (length_eraseDupsEq_le _) hobjsLen
  have hD0le : (eraseDupsEq (0 :: t.objs)).length ≤ n + 1 :=
    le_trans (length_eraseDupsEq_le _) (by simp; omega)
  have hpowDom : ∀ a b, a ≤ n + 2 → b ≤ 2 * n → a ^ b ≤ P := by
    intro a b ha hb
    have hbase : a ≤ 2 ^ (n + 2) := le_trans ha Nat.lt_two_pow_self.le
    calc a ^ b ≤ (2 ^ (n + 2)) ^ b := Nat.pow_le_pow_left hbase b
      _ = 2 ^ ((n + 2) * b) := (Nat.pow_mul 2 (n + 2) b).symm
      _ ≤ 2 ^ ((n + 2) ^ 2 * (K + 2) + 10) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have hsq : (n + 2) ^ 2 = (n + 2) * (n + 2) := sq (n + 2)
        nlinarith
  have hactEnc : ∀ act ∈ t.domain.actions, (encPDDLAction act).length ≤ n := fun act hact =>
    le_trans (SizedListEncoding.length_elem_le (encA := encPDDLAction)
      (encL := encList encPDDLAction) t.domain.actions act hact) hactsLe
  have hruleEnc : ∀ r ∈ t.domain.rules, (encPDDLFORule r).length ≤ n := fun r hr =>
    le_trans (SizedListEncoding.length_elem_le (encA := encPDDLFORule)
      (encL := encList encPDDLFORule) t.domain.rules r hr) hrulesLe
  have heffEnc : ∀ act ∈ t.domain.actions, ∀ e ∈ act.effs, (encPDDLEffect e).length ≤ n := by
    intro act hact e he
    have ha := hactEnc act hact
    have h1 : (encPDDLAction act).length = (encPair (encList encNat)
        (encPair encFOFormula (encList encPDDLEffect))
        (act.params, (act.pre, act.effs))).length := rfl
    simp only [length_encPair] at h1
    have h2 := SizedListEncoding.length_elem_le (encA := encPDDLEffect)
      (encL := encList encPDDLEffect) act.effs e he
    omega
  have hactParamsLe : ∀ act ∈ t.domain.actions, act.params.length ≤ n := by
    intro act hact
    have ha := hactEnc act hact
    have h1 : (encPDDLAction act).length = (encPair (encList encNat)
        (encPair encFOFormula (encList encPDDLEffect))
        (act.params, (act.pre, act.effs))).length := rfl
    simp only [length_encPair] at h1
    have := list_length_le_encList_fo (encA := encNat) act.params
    omega
  have hGlen : (allFOGroundSteps t P).length ≤ (n + 2) ^ (n + 1) := by
    unfold allFOGroundSteps
    have hflat : ∀ (l : List PDDLAction) (f : PDDLAction → List PDDLGroundStep) (B : ℕ),
        (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
      intro l f B hB
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have := hB x List.mem_cons_self
        have := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        omega
    have hbound : (allFOGroundSteps t P).length ≤
        t.domain.actions.length * (n + 2) ^ n := by
      unfold allFOGroundSteps
      apply hflat
      intro act hact
      simp only [List.length_map, List.length_range]
      have hpa := hactParamsLe act hact
      have hcap : (eraseDupsEq t.objs).length ^ act.params.length ≤ (n + 2) ^ n :=
        le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hpa)
      have hpc : powCapped P (eraseDupsEq t.objs).length act.params.length ≤ (n + 2) ^ n := by
        rw [powCapped_eq_of_le P _ _ (hpowDom _ _ (by omega) (by omega))]
        exact hcap
      exact le_trans (Nat.min_le_right _ _) hpc
    have hal : t.domain.actions.length ≤ n + 2 :=
      le_trans (list_length_le_encList_fo (encA := encPDDLAction) t.domain.actions) (by omega)
    calc (allFOGroundSteps t P).length ≤ t.domain.actions.length * (n + 2) ^ n := hbound
      _ ≤ (n + 2) * (n + 2) ^ n := Nat.mul_le_mul_right _ hal
      _ = (n + 2) ^ (n + 1) := by rw [pow_succ']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hre := hruleEnc r hr
    have h1 : (encPDDLFORule r).length = (encPair encPredSym
        (encPair (encList encNat) encFOFormula) (r.headPred, (r.headVars, r.body))).length := rfl
    simp only [length_encPair] at h1
    have h2 := list_length_le_encList_fo (encA := encNat) r.headVars
    exact hpowDom _ _ (by omega) (by omega)
  · intro r hr
    have hre := hruleEnc r hr
    have h1 : (encPDDLFORule r).length = (encPair encPredSym
        (encPair (encList encNat) encFOFormula) (r.headPred, (r.headVars, r.body))).length := rfl
    simp only [length_encPair] at h1
    have h2 := list_length_le_encList_fo (encA := encNat) r.headVars
    exact hpowDom _ _ (by omega) (by omega)
  · intro r hr
    have hre := hruleEnc r hr
    have h1 : (encPDDLFORule r).length = (encPair encPredSym
        (encPair (encList encNat) encFOFormula) (r.headPred, (r.headVars, r.body))).length := rfl
    simp only [length_encPair] at h1
    exact le_trans (foSteps_le_pow _ _)
      (hpowDom _ _ (by omega) (by have := foSize_le_encLen r.body; omega))
  · intro act hact
    exact hpowDom _ _ (by omega) (by have := hactParamsLe act hact; omega)
  · intro act hact
    have ha := hactEnc act hact
    have h1 : (encPDDLAction act).length = (encPair (encList encNat)
        (encPair encFOFormula (encList encPDDLEffect))
        (act.params, (act.pre, act.effs))).length := rfl
    simp only [length_encPair] at h1
    exact le_trans (foSteps_le_pow _ _)
      (hpowDom _ _ (by omega) (by have := foSize_le_encLen act.pre; omega))
  · intro act hact e he
    have h1 := heffEnc act hact e he
    have h2 : (encPDDLEffect e).length = (encPair (encList encNat)
        (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))
        (e.vars, (e.cond, (e.add, e.del)))).length := rfl
    simp only [length_encPair] at h2
    have h3 := length_eraseDupsEq_le e.vars
    have h4 := list_length_le_encList_fo (encA := encNat) e.vars
    exact hpowDom _ _ (by omega) (by omega)
  · intro act hact e he
    have h1 := heffEnc act hact e he
    have h2 : (encPDDLEffect e).length = (encPair (encList encNat)
        (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))
        (e.vars, (e.cond, (e.add, e.del)))).length := rfl
    simp only [length_encPair] at h2
    exact le_trans (foSteps_le_pow _ _)
      (hpowDom _ _ (by omega) (by have := foSize_le_encLen e.cond; omega))
  · intro act hact e he at_ hat
    have h1 := heffEnc act hact e he
    have h2 : (encPDDLEffect e).length = (encPair (encList encNat)
        (encPair encFOFormula (encPair (encList encAtom) (encList encAtom)))
        (e.vars, (e.cond, (e.add, e.del)))).length := rfl
    simp only [length_encPair] at h2
    have h3 := SizedListEncoding.length_elem_le (encA := encAtom) (encL := encList encAtom)
      e.add at_ hat
    have h4 : (encAtom at_).length = (encPair encPredSym (encList encTerm)
        (at_.pred, at_.args)).length := rfl
    simp only [length_encPair] at h4
    have h5 := length_atomVarsList_le at_
    have h6 := list_length_le_encList_fo (encA := encTerm) at_.args
    exact hpowDom _ _ (by omega) (by omega)
  · exact le_trans (foSteps_le_pow _ _)
      (hpowDom _ _ (by omega) (by have := foSize_le_encLen t.goal; omega))
  · intro len hlen
    have hbase : (allFOGroundSteps t P).length ≤ 2 ^ ((n + 2) * (n + 1)) := by
      calc (allFOGroundSteps t P).length ≤ (n + 2) ^ (n + 1) := hGlen
        _ ≤ (2 ^ (n + 2)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ ((n + 2) * (n + 1)) := (Nat.pow_mul 2 _ _).symm
    calc (allFOGroundSteps t P).length ^ len
        ≤ (2 ^ ((n + 2) * (n + 1))) ^ len := Nat.pow_le_pow_left hbase len
      _ = 2 ^ ((n + 2) * (n + 1) * len) := (Nat.pow_mul 2 _ _).symm
      _ ≤ P := by
        apply Nat.pow_le_pow_right (by norm_num)
        have hsq : (n + 2) ^ 2 = (n + 2) * (n + 2) := sq (n + 2)
        have hle1 : (n + 2) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
        have hle2 : (n + 2) * (n + 1) * len ≤ (n + 2) ^ 2 * K :=
          Nat.mul_le_mul hle1 hlen
        nlinarith

/-- **Theorem 3 (Full FO-Rule Upper Bound)** (`preliminaries.tex:190`, `no-compilation.tex:12`):
For any polynomial-time computable unary step bound `p`, polynomial-step planning for PDDL with
stratified FO-body derived-predicate rules is in `EXP`. -/
theorem polyStepPDDLFO_mem_EXP {p : ℕ → ℕ}
    (hpComp : ComputableInPolyTime p encUnary encUnary) :
    polyStepPDDLFOPlan p ∈ EXP encPDDLFOTask := by
  let L : PDDLFOTask → ℕ := fun t =>
    ((encPDDLFOTask t).length + 2) ^ 2 * (p (encPDDLFOTask t).length + 2) + 10
  have hLen : ComputableInPolyTime (fun t : PDDLFOTask => (encPDDLFOTask t).length)
      encPDDLFOTask encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (f := fun t : PDDLFOTask => encPDDLFOTask t)
        (encIn := encPDDLFOTask) (encOut := encBits) fun _ => rfl)
  have hN2 := ComputableInPolyTime.unary_add.comp
    (hLen.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hSq : ComputableInPolyTime (fun t : PDDLFOTask => ((encPDDLFOTask t).length + 2) ^ 2)
      encPDDLFOTask encUnary :=
    (ComputableInPolyTime.unary_mul.comp (hN2.prod hN2)).of_enc_eq fun t =>
      congrArg encUnary (sq ((encPDDLFOTask t).length + 2))
  have hP2 := ComputableInPolyTime.unary_add.comp
    ((hpComp.comp hLen).prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hL : ComputableInPolyTime L encPDDLFOTask encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hSq.prod hP2)).prod
        (ComputableInPolyTime.const (encOut := encUnary) 10))
  have hEq : {t | decidePolyStepPDDLFO p (t, 2 ^ L t) = true} = polyStepPDDLFOPlan p :=
    Set.ext fun t => decidePolyStepPDDLFO_iff p t _ (fobudgetOk_of_two_pow p t)
  rw [← hEq]
  exact setOf_mem_EXP_of_computableInPolyTime_pad (poly_decidePolyStepPDDLFO hpComp) hL

/-- Constant-step full FO-rule PDDL planning is in `EXP`
(used by the FO non-compilability transfer for Theorems 5 and 6). -/
theorem constStepPDDLFO_mem_EXP (K : ℕ) :
    polyStepPDDLFOPlan (fun _ => K) ∈ EXP encPDDLFOTask :=
  polyStepPDDLFO_mem_EXP (ComputableInPolyTime.const (encOut := encUnary) K)

end Papers.arxiv_2203_09361
