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

public import Papers.arxiv_2203_09361.HornSROIQUpperStep
public import Papers.arxiv_2203_09361.ComplexityClasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `2ExpTime` Upper Bound for 1-Step Horn-$\mathcal{SROIQ}$ Planning

This module proves the `TwoEXP` membership half of **Theorem 4** of Borgwardt et al.
(`arXiv:2203.09361`, Section 5):
- `decOneStepHornSROIQ`: a polynomial-time decider on double-exponentially padded inputs
  `(task, P)` that parses the Horn-$\mathcal{SROIQ}$ TBox, verifies regularity and simplicity,
  constructs regular role NFAs and the unfolded Horn-$\mathcal{ALCHOIQ}$ TBox, runs saturation
  and reachability on the initial state, and searches all 0-step and 1-step plans via stack ECQ
  evaluation and consistency checking of the successor state.
- `oneStepHornSROIQ_mem_TwoEXP`: `oneStepHornSROIQPlan ∈ TwoEXP encEKABTask`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Double-Exponentially Padded Decider -/

/-- Post-parse core of the 1-step Horn-$\mathcal{SROIQ}$ planning decider. -/
@[expose]
def decOneStepHornSROIQCore (task : EKABTask) (T : HornSROIQTBox) (vals : List ℕ) (P : ℕ) :
    Bool :=
  let OList := taskOList task T
  let freshBase := taskFreshBase task T
  let B := T.evenRoles.length + 1
  let nfaTbl := buildRoleNFATableP T vals B P
  let T' := unfoldSROIQFromTable T nfaTbl freshBase
  let invTbl := satInvTbl T'
  let s₀ := task.init
  let st₀ := satClosureB T' s₀ OList P
  if st₀.getD 0 false then false
  else if s₀.contains task.goal then true
  else
    let roots₀ := canonRootsB (satU OList.length T'.concepts.length P) st₀
    let reach₀ := reachMSB T' OList.length P invTbl st₀ roots₀
    let ctx₀ : EvalCQCtx :=
      (((T, T'), (nfaTbl, s₀)), ((OList, P), (invTbl, (st₀, (roots₀, reach₀)))))
    let D := dedupList task.objs
    task.domain.actions.any fun act =>
      let cnt := min P (powCapped P D.length act.params.length)
      (List.range cnt).any fun idx =>
        let args := decodeTuple 0 D act.params.length idx
        evalECQStack D ctx₀ (act.params.zip args) act.pre P &&
        (let s₁ := applyEKABStepB task ctx₀ P act args
         !(satClosureB T' s₁ OList P).getD 0 false && s₁.contains task.goal)

/-- Top-level polynomial-time decider on padded input `(task, P)`. -/
@[expose]
def decOneStepHornSROIQ (q : EKABTask × ℕ) : Bool :=
  let task := q.1
  let P := q.2
  if !ekabSyntacticWFB task then false
  else match parseHornSROIQTBox task.domain.tbox with
    | none => false
    | some T =>
      if !sroiqTBoxWFB T P then false
      else match findRankDirP T P with
        | none => false
        | some vals => decOneStepHornSROIQCore task T vals P

/-! ### Polynomial-Time Computability of `decOneStepHornSROIQ` -/

private theorem poly_satTwoM_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ => satTwoM p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hm := ComputableInPolyTime.fst encUnary encUnary
  have hP := ComputableInPolyTime.snd encUnary encUnary
  have hpow := poly_powCapP.comp
    ((hP.prod (ComputableInPolyTime.const (encOut := encUnary) 2)).prod hm)
  exact hpow.of_enc_eq fun p => by
    congr 1; dsimp only [Function.comp_apply, satTwoM_def]
    induction p.1 with
    | zero => simp [powCapP_eq1]
    | succ k ih =>
      rw [powCapP_eq2, ← ih, pow_succ]
      by_cases h : 2 ^ k ≤ p.2
      · rw [min_eq_right h]
      · rw [min_eq_left (by omega : p.2 ≤ 2 ^ k), min_eq_left (by omega), min_eq_left (by omega)]

private theorem poly_decOneStepHornSROIQCore :
    ComputableInPolyTime
      (fun q : ((EKABTask × HornSROIQTBox) × List ℕ) × ℕ =>
        decOneStepHornSROIQCore q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encEKABTask encHornSROIQTBox) (encList encUnary)) encUnary)
      encBool := by
  unfold decOneStepHornSROIQCore
  let eTT := encPair encEKABTask encHornSROIQTBox
  let eTTV := encPair eTT (encList encUnary)
  let eIn := encPair eTTV encUnary
  have httv := ComputableInPolyTime.fst eTTV encUnary
  have hP := ComputableInPolyTime.snd eTTV encUnary
  have htt := (ComputableInPolyTime.fst eTT (encList encUnary)).comp httv
  have hvals := (ComputableInPolyTime.snd eTT (encList encUnary)).comp httv
  have htask := (ComputableInPolyTime.fst encEKABTask encHornSROIQTBox).comp htt
  have hT := (ComputableInPolyTime.snd encEKABTask encHornSROIQTBox).comp htt
  have hOList := poly_taskOList.comp htt
  have hfresh := poly_taskFreshBase.comp htt
  have hB := ComputableInPolyTime.unary_add'
    ((ComputableInPolyTime.length_list encNat).comp (poly_evenRoles.comp hT))
    (ComputableInPolyTime.const 1)
  have hnfa := poly_buildRoleNFATableP.comp ((hT.prod hvals).prod (hB.prod hP))
  have hT' := poly_unfoldSROIQFromTable.comp ((hT.prod hnfa).prod hfresh)
  have hinv := poly_satInvTbl.comp hT'
  have hs0 := poly_ekabTask_init.comp htask
  have hst0 := poly_satClosureB.comp ((hT'.prod hs0).prod (hOList.prod hP))
  have hbot0 := ComputableInPolyTime.bitsGetDWithInput hst0 (ComputableInPolyTime.const 0) false
  have hgoal0 := poly_list_contains hs0 (poly_ekabTask_goal.comp htask)
  have hkO := (ComputableInPolyTime.length_list encNat).comp hOList
  have hm' := (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_concepts.comp hT')
  have hU : ComputableInPolyTime
      (fun q : ((EKABTask × HornSROIQTBox) × List ℕ) × ℕ =>
        let OList := taskOList q.1.1.1 q.1.1.2
        let B := q.1.1.2.evenRoles.length + 1
        let nfaTbl := buildRoleNFATableP q.1.1.2 q.1.2 B q.2
        let T' := unfoldSROIQFromTable q.1.1.2 nfaTbl (taskFreshBase q.1.1.1 q.1.1.2)
        satU OList.length T'.concepts.length q.2) eIn encUnary :=
    (ComputableInPolyTime.unary_add' hkO (poly_satTwoM_pair.comp (hm'.prod hP))).of_enc_eq
      fun _ => rfl
  have hroots0 := poly_canonRootsB.comp (hU.prod hst0)
  have hreach0 := poly_reachMSB.comp
    ((hT'.prod (hkO.prod hP)).prod (hinv.prod (hst0.prod hroots0)))
  have hctx0 : ComputableInPolyTime
      (fun q : ((EKABTask × HornSROIQTBox) × List ℕ) × ℕ =>
        let OList := taskOList q.1.1.1 q.1.1.2
        let freshBase := taskFreshBase q.1.1.1 q.1.1.2
        let B := q.1.1.2.evenRoles.length + 1
        let nfaTbl := buildRoleNFATableP q.1.1.2 q.1.2 B q.2
        let T' := unfoldSROIQFromTable q.1.1.2 nfaTbl freshBase
        let invTbl := satInvTbl T'
        let s₀ := q.1.1.1.init
        let st₀ := satClosureB T' s₀ OList q.2
        let roots₀ := canonRootsB (satU OList.length T'.concepts.length q.2) st₀
        let reach₀ := reachMSB T' OList.length q.2 invTbl st₀ roots₀
        ((((q.1.1.2, T'), (nfaTbl, s₀)),
          ((OList, q.2), (invTbl, (st₀, (roots₀, reach₀))))) : EvalCQCtx))
      eIn encEvalCQCtx :=
    (((hT.prod hT').prod (hnfa.prod hs0)).prod
      ((hOList.prod hP).prod (hinv.prod (hst0.prod (hroots0.prod hreach0))))).of_enc_eq
      fun _ => rfl
  have hD := poly_dedupList_nat.comp (poly_ekabTask_objs.comp htask)
  let ePar := encPair (encPair (encPair encEKABTask encEvalCQCtx) encUnary) (encList encNat)
  have hactCheck : ComputableInPolyTime
      (fun r : (((EKABTask × EvalCQCtx) × ℕ) × List ℕ) × EKABAction =>
        let task := r.1.1.1.1
        let ctx₀ := r.1.1.1.2
        let P := r.1.1.2
        let D := r.1.2
        let act := r.2
        let cnt := min P (powCapped P D.length act.params.length)
        (List.range cnt).any fun idx =>
          let args := decodeTuple 0 D act.params.length idx
          evalECQStack D ctx₀ (act.params.zip args) act.pre P &&
          (let s₁ := applyEKABStepB task ctx₀ P act args
           !(satClosureB ctx₀.1.1.2 s₁ ctx₀.2.1.1 P).getD 0 false && s₁.contains task.goal))
      (encPair ePar encEKABAction) encBool := by
    let eR := encPair ePar encEKABAction
    have hr1 := ComputableInPolyTime.fst ePar encEKABAction
    have hact := ComputableInPolyTime.snd ePar encEKABAction
    have htcp := (ComputableInPolyTime.fst _ (encList encNat)).comp hr1
    have hD' := (ComputableInPolyTime.snd _ (encList encNat)).comp hr1
    have htc := (ComputableInPolyTime.fst _ encUnary).comp htcp
    have hP' := (ComputableInPolyTime.snd _ encUnary).comp htcp
    have htask' := (ComputableInPolyTime.fst encEKABTask encEvalCQCtx).comp htc
    have hctx' := (ComputableInPolyTime.snd encEKABTask encEvalCQCtx).comp htc
    have hpars := poly_ekabAct_params.comp hact
    have hcnt := ComputableInPolyTime.unary_min' hP'
      (computableInPolyTime_powCapped.comp
        ((hP'.prod ((ComputableInPolyTime.length_list encNat).comp hD')).prod
          ((ComputableInPolyTime.length_list encNat).comp hpars)))
    have hidxCheck : ComputableInPolyTime
        (fun z : ((((EKABTask × EvalCQCtx) × ℕ) × List ℕ) × EKABAction) × ℕ =>
          let task := z.1.1.1.1.1
          let ctx₀ := z.1.1.1.1.2
          let P := z.1.1.1.2
          let D := z.1.1.2
          let act := z.1.2
          let args := decodeTuple 0 D act.params.length z.2
          evalECQStack D ctx₀ (act.params.zip args) act.pre P &&
          (let s₁ := applyEKABStepB task ctx₀ P act args
           !(satClosureB ctx₀.1.1.2 s₁ ctx₀.2.1.1 P).getD 0 false && s₁.contains task.goal))
        (encPair eR encUnary) encBool := by
      have hz1 := ComputableInPolyTime.fst eR encUnary
      have hidx := ComputableInPolyTime.snd eR encUnary
      have htask'' := htask'.comp hz1
      have hctx'' := hctx'.comp hz1
      have hP'' := hP'.comp hz1
      have hD'' := hD'.comp hz1
      have hact'' := hact.comp hz1
      have hpars'' := hpars.comp hz1
      have hargs := (computableInPolyTime_decodeTuple (encA := encNat) 0).comp
        ((hD''.prod ((ComputableInPolyTime.length_list encNat).comp hpars'')).prod hidx)
      have henv := (ComputableInPolyTime.zip encNat encNat).comp (hpars''.prod hargs)
      have hpre := poly_evalECQStack.comp
        (((hD''.prod hctx'').prod (henv.prod (poly_ekabAct_pre.comp hact''))).prod hP'')
      have hs1 := poly_applyEKABStepB.comp
        ((((htask''.prod hctx'').prod hP'').prod hact'').prod hargs)
      have hT'_c := (ComputableInPolyTime.snd encHornSROIQTBox encHornALCHOIQTBox).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx''))
      have hO_c := (ComputableInPolyTime.fst (encList encNat) encUnary).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hctx''))
      have hst1 := poly_satClosureB.comp ((hT'_c.prod hs1).prod (hO_c.prod hP''))
      have hcons1 := poly_bool_not'
        (ComputableInPolyTime.bitsGetDWithInput hst1 (ComputableInPolyTime.const 0) false)
      have hgoal1 := poly_list_contains hs1 (poly_ekabTask_goal.comp htask'')
      exact ComputableInPolyTime.bool_and' hpre (ComputableInPolyTime.bool_and' hcons1 hgoal1)
    exact ComputableInPolyTime.anyWith hidxCheck ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hcnt)
  have h1step := ComputableInPolyTime.anyWith hactCheck
    (((htask.prod hctx0).prod hP).prod hD)
    (poly_ekabDom_actions.comp (poly_ekabTask_domain.comp htask))
  exact (ComputableInPolyTime.ite hbot0 (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite hgoal0 (ComputableInPolyTime.const true) h1step)).of_enc_eq
    fun _ => rfl

theorem poly_decOneStepHornSROIQ :
    ComputableInPolyTime decOneStepHornSROIQ (encPair encEKABTask encUnary) encBool := by
  unfold decOneStepHornSROIQ
  let eIn := encPair encEKABTask encUnary
  have htask := ComputableInPolyTime.fst encEKABTask encUnary
  have hP := ComputableInPolyTime.snd encEKABTask encUnary
  have hsyn := poly_ekabSyntacticWFB.comp htask
  have hparse := poly_parseHornSROIQTBox.comp
    (poly_ekabDom_tbox.comp (poly_ekabTask_domain.comp htask))
  have dT : HornSROIQTBox := ⟨⟨[], [], [], []⟩, []⟩
  have hT := ComputableInPolyTime.optionGetDWithInput hparse
    (ComputableInPolyTime.const (encOut := encHornSROIQTBox) dT)
  have hwfb := poly_sroiqTBoxWFB.comp (hT.prod hP)
  have hrank := poly_findRankDirP.comp (hT.prod hP)
  have hvals := ComputableInPolyTime.optionGetDWithInput hrank
    (ComputableInPolyTime.const (encOut := encList encUnary) [])
  have hcore := poly_decOneStepHornSROIQCore.comp (((htask.prod hT).prod hvals).prod hP)
  have hres := ComputableInPolyTime.ite (poly_bool_not' hsyn) (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hparse)
      (ComputableInPolyTime.ite (poly_bool_not' hwfb) (ComputableInPolyTime.const false)
        (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrank) hcore
          (ComputableInPolyTime.const false)))
      (ComputableInPolyTime.const false))
  exact hres.of_enc_eq fun q => by
    rcases q with ⟨task, P⟩
    congr 1; dsimp only [Function.comp_apply]
    by_cases h1 : ekabSyntacticWFB task = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (parseHornSROIQTBox task.domain.tbox) with hpa | ⟨T, hpa⟩
      · simp only [hpa, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      · simp only [hpa, Option.isSome_some, Option.getD_some, ↓reduceIte]
        by_cases h2 : sroiqTBoxWFB T P = true
        · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases Option.eq_none_or_eq_some (findRankDirP T P) with hfr | ⟨vals, hfr⟩
          · simp only [hfr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          · simp only [hfr, Option.isSome_some, Option.getD_some, ↓reduceIte]
        · have h2' : sroiqTBoxWFB T P = false := Bool.eq_false_iff.mpr h2
          simp only [h2', Bool.not_false, ↓reduceIte]
    · have h1' : ekabSyntacticWFB task = false := Bool.eq_false_iff.mpr h1
      simp only [h1', Bool.not_false, ↓reduceIte]

/-! ### Exact Correctness of `decOneStepHornSROIQ` Under Sufficient Padding -/

/-- Sufficient padding budget for `decOneStepHornSROIQ (task, P)` to decide `oneStepHornSROIQPlan`
exactly on `task` with parsed Horn-$\mathcal{SROIQ}$ TBox `T`. -/
private def SROIQBudgetOk (task : EKABTask) (T : HornSROIQTBox) (P : ℕ) : Prop :=
  let D := dedupList task.objs
  let OList := taskOList task T
  let freshBase := taskFreshBase task T
  let B := T.evenRoles.length + 1
  (2 * (T.evenRoles.length + 1)) ^ T.evenRoles.length ≤ P ∧
  3 * (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (B + 1) ≤ P ∧
  2 ^ T.base.roles.length ≤ P ∧
  (∀ rank dir, 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P) ∧
  (∀ act ∈ task.domain.actions,
    D.length ^ act.params.length ≤ P ∧
    ecqSteps D.length act.pre ≤ P ∧
    ∀ e ∈ act.effs,
      D.length ^ (dedupList e.vars).length ≤ P ∧
      ecqSteps D.length e.cond ≤ P) ∧
  (∀ vals : List ℕ, ∀ uq ∈ taskUCQs task, ∀ cq ∈ uq,
    let rank := rankFromVals T.evenRoles vals
    let dir := dirFromVals T.evenRoles vals
    let T' := unfoldSROIQ T rank dir B freshBase
    let nfaTbl := buildRoleNFATableP T vals B P
    let R := (canonRootsB (satU OList.length T'.concepts.length P)
      (satClosureB T' task.init OList P)).length
    let nMS := numMS R (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)
    let maxQ := (cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2
    (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤ P ∧
    nMS ^ (8 * cq.atoms.length + 1) ≤ P ∧
    (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤ P ∧
    maxQ ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤ P ∧
    nMS * maxQ ^ (2 * cq.atoms.length) ≤ P)

private lemma consistent_iff_satBot {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨ (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {OList : List ℕ} {P : ℕ} (hsO : s.adom ⊆ OList.toFinset)
    (hnomO : T.base.nominals ⊆ OList.toFinset) (h0O : 0 ∈ OList.toFinset)
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P) :
    !(satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P).getD 0 false = true ↔
      Consistent s T.toTBox := by
  let T' := unfoldSROIQ T rank dir B freshBase
  have hwf' := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  have hnom' : T'.nominals ⊆ OList.toFinset := by
    rw [unfoldSROIQ_nominals]; exact hnomO
  have hbot : (satClosureB T' s OList P).getD 0 false = true ↔ SatFact T' s OList.toFinset .bot :=
    satClosureB_iff_bot hwf' hsO hnom' hPm hPn
  rw [hornSROIQ_consistent_iff hwf hrankInv hdirInv hregSub hregCh hB hfreshT hfreshS hsO hnomO h0O,
    ← hbot]
  cases (satClosureB T' s OList P).getD 0 false <;> simp

private lemma consistentSet_congr {s₁ s₂ : Set GroundAtom} {T : TBox}
    (h : ∀ a, a ∈ s₁ ↔ a ∈ s₂) : ConsistentSet s₁ T ↔ ConsistentSet s₂ T := by
  have heq : s₁ = s₂ := Set.ext h
  rw [heq]

private lemma decOneStepHornSROIQCore_iff (task : EKABTask) {T : HornSROIQTBox}
    (hsyn : ekabSyntacticWFB task = true) (hTbox : task.domain.tbox = T.toTBox)
    (hwfT : T.WellFormed) {vals : List ℕ} {P : ℕ}
    (hvals : findRankDirP T P = some vals) (hBdg : SROIQBudgetOk task T P) :
    decOneStepHornSROIQCore task T vals P = true ↔
      task.WellFormed ∧ ∃ π, task.IsPlan π ∧ π.length ≤ 1 := by
  obtain ⟨_, hP_nfa, hPn_base, hPm_all, hActBdg, hUcqBdg⟩ := hBdg
  obtain ⟨hvalsLen, hvalsLt, hchk⟩ := findRankDirP_sound hvals
  obtain ⟨hregSub, hregCh⟩ := (checkRankDir_iff T).mp hchk
  let rank := rankFromVals T.evenRoles vals
  let dir := dirFromVals T.evenRoles vals
  let B := T.evenRoles.length + 1
  let OList := taskOList task T
  let freshBase := taskFreshBase task T
  let nfaTbl := buildRoleNFATableP T vals B P
  let T' := unfoldSROIQ T rank dir B freshBase
  have hrankInv : ∀ r, rank (invRole r) = rank r := rankFromVals_inv _ _
  have hdirInv : ∀ r, dir (invRole r) = !dir r := dirFromVals_inv _ _
  have hB : ∀ r ∈ T.base.roles, rank r < B := fun r _ => rankFromVals_lt hvalsLt (by omega) r
  have hfreshT : ∀ c ∈ T.base.concepts, c < freshBase := fun c hc =>
    concepts_lt_taskFreshBase task T hc
  have hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r :=
    buildRoleNFATableP_eq hwfT vals B P hP_nfa
  have hT'_eq : unfoldSROIQFromTable T nfaTbl freshBase = T' :=
    unfoldSROIQFromTable_eq hwfT hnfa
  have hPn : 2 ^ T'.roles.length ≤ P := by
    change 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P
    simpa [unfoldSROIQ_def] using hPn_base
  have hPm : 2 ^ T'.concepts.length ≤ P := hPm_all rank dir
  have hcons0 : !(satClosureB T' task.init OList P).getD 0 false = true ↔
      Consistent task.init task.domain.tbox := by
    rw [hTbox]
    exact consistent_iff_satBot hwfT hrankInv hdirInv hregSub hregCh hB hfreshT
      (fun a ha har => init_lt_taskFreshBase task T ha har)
      (init_adom_sub_taskOList task T) (nominals_sub_taskOList task hwfT.1)
      (zero_mem_taskOList task T) hPm hPn
  have hwfTask_iff : task.WellFormed ↔ Consistent task.init task.domain.tbox := by
    dsimp only [EKABTask.WellFormed_def]
    have hs := (ekabSyntacticWFB_iff task).mp hsyn
    tauto
  unfold decOneStepHornSROIQCore
  dsimp only
  simp only [show unfoldSROIQFromTable T
      (buildRoleNFATableP T vals (T.evenRoles.length + 1) P)
      (taskFreshBase task T) = T' from hT'_eq]
  cases hbot0 : (satClosureB T' task.init OList P).getD 0 false with
  | true =>
    simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro hwfTask
    have hc := hwfTask_iff.mp hwfTask
    have hfalse := hcons0.mpr hc
    rw [hbot0] at hfalse
    exact Bool.noConfusion hfalse
  | false =>
    have hconsInit : Consistent task.init task.domain.tbox :=
      hcons0.mp (by rw [hbot0]; rfl)
    have hwfTask : task.WellFormed := hwfTask_iff.mpr hconsInit
    simp only [Bool.false_eq_true, ↓reduceIte, hwfTask, true_and]
    cases hgoal0 : task.init.contains task.goal with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨[], ⟨{ a | a ∈ task.init }, rfl, List.contains_iff_mem.mp hgoal0⟩, by simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotGoal0 : task.goal ∉ task.init := fun hm => by
        have h := List.contains_iff_mem.mpr hm
        rw [hgoal0] at h
        exact Bool.noConfusion h
      let D := dedupList task.objs
      let invTbl := satInvTbl T'
      let st₀ := satClosureB T' task.init OList P
      let roots₀ := canonRootsB (satU OList.length T'.concepts.length P) st₀
      let reach₀ := reachMSB T' OList.length P invTbl st₀ roots₀
      let ctx₀ : EvalCQCtx :=
        (((T, T'), (nfaTbl, task.init)), ((OList, P), (invTbl, (st₀, (roots₀, reach₀)))))
      have hDtoFin : D.toFinset = task.objs.toFinset := by
        ext x; simp [D, mem_dedupList]
      have hDO : D.toFinset ⊆ OList.toFinset := by
        rw [hDtoFin]; exact objs_sub_taskOList task T
      have hecqEval : ∀ (φ : ECQ), (∀ p ∈ φ.ucqs, p.1 ∈ taskUCQs task) →
          ecqSteps D.length φ ≤ P →
          ∀ (env : List (ℕ × ℕ)), (∀ kv ∈ env, kv.2 ∈ task.objs.toFinset) →
          (evalECQStack D ctx₀ env φ P = true ↔
            φ.evalSet task.objs.toFinset { a | a ∈ task.init }
              task.domain.tbox (envLookup env)) := by
        intro φ hφU hsteps env henv
        have henvO : ∀ v, envLookup env v ∈ OList.toFinset := by
          have h0 := zero_mem_taskOList task T
          intro v
          induction env with
          | nil => exact h0
          | cons kv tl ih =>
            rcases kv with ⟨u, a⟩
            simp only [envLookup_cons, Function.update_apply]
            split_ifs
            · exact objs_sub_taskOList task T (henv (u, a) List.mem_cons_self)
            · exact ih (fun x hx => henv x (List.mem_cons_of_mem _ hx))
        have hstEq := evalECQStack_eq_evalECQBool D ctx₀ env φ hsteps
        rw [hstEq, ECQ.evalSet_list, hTbox, ← hDtoFin]
        exact evalECQBool_iff_eval hwfT hrankInv hdirInv hregSub hregCh hB hfreshT hnfa
          (fun a ha har => init_lt_taskFreshBase task T ha har)
          (taskOList_nodup task T) hDO (init_adom_sub_taskOList task T)
          (nominals_sub_taskOList task hwfT.1) (zero_mem_taskOList task T) hPm hPn henvO
          (fun p hp cq hcq a ha => by
            cases a with
            | top _ | bot _ | role _ _ _ => trivial
            | concept c t => exact ucq_concept_lt_taskFreshBase task T (hφU p hp) hcq ha)
          (fun p hp cq hcq a ha => ucq_consts_sub_taskOList task T (hφU p hp) hcq ha)
          (fun p hp cq hcq => hUcqBdg vals p.1 (hφU p hp) cq hcq)
      have hpreU : ∀ act ∈ task.domain.actions, ∀ p ∈ act.pre.ucqs, p.1 ∈ taskUCQs task := by
        intro act hact p hp
        exact List.mem_flatMap.mpr ⟨act, hact, List.mem_append.mpr
          (Or.inl ((mem_ecqExtractUCQsB_iff act.pre p.1).mpr ⟨p.2, hp⟩))⟩
      have hcondU : ∀ act ∈ task.domain.actions, ∀ e ∈ act.effs,
          ∀ p ∈ e.cond.ucqs, p.1 ∈ taskUCQs task := by
        intro act hact e he p hp
        exact List.mem_flatMap.mpr ⟨act, hact, List.mem_append.mpr
          (Or.inr (List.mem_flatMap.mpr ⟨e, he,
            (mem_ecqExtractUCQsB_iff e.cond p.1).mpr ⟨p.2, hp⟩⟩))⟩
      rw [List.any_eq_true]
      constructor
      · rintro ⟨act, hact, hidxAny⟩
        rw [List.any_eq_true] at hidxAny
        obtain ⟨idx, hidx, hcheck⟩ := hidxAny
        obtain ⟨hPpar, hPpre, hPeffs⟩ := hActBdg act hact
        have hcnt : min P (powCapped P D.length act.params.length) =
            D.length ^ act.params.length := by
          rw [powCapped_eq_of_le P D.length act.params.length hPpar, Nat.min_eq_right hPpar]
        rw [List.mem_range, hcnt] at hidx
        simp only [Bool.and_eq_true] at hcheck
        obtain ⟨hpreB, hcons1B, hgoal1B⟩ := hcheck
        set args := decodeTuple 0 D act.params.length idx
        have hargsLen : args.length = act.params.length :=
          decodeTuple_length 0 D act.params.length idx
        have hargsMem : ∀ o ∈ args, o ∈ task.objs.toFinset := by
          intro o ho
          cases hD : D with
          | nil =>
            cases hp : act.params with
            | nil => simp [args, hp, decodeTuple_eq1] at ho
            | cons _ _ => simp [hD, hp] at hidx
          | cons _ _ =>
            have hDne : D ≠ [] := by simp [hD]
            exact List.mem_toFinset.mpr
              (mem_dedupList.mp (decodeTuple_mem 0 hDne act.params.length idx ho))
        have henvMem : ∀ kv ∈ act.params.zip args, kv.2 ∈ task.objs.toFinset :=
          fun kv hkv => hargsMem kv.2 (List.of_mem_zip hkv).2
        have hpreEval : act.pre.evalSet task.objs.toFinset { a | a ∈ task.init } task.domain.tbox
            (assignParams act.params args (fun _ => 0)) := by
          have h := (hecqEval act.pre (hpreU act hact) hPpre (act.params.zip args) henvMem).mp hpreB
          rwa [show envLookup (act.params.zip args) = assignParams act.params args (fun _ => 0) from
            funext (envLookup_zip_eq_assignParams act.params args)] at h
        set s₁ := applyEKABStepB task ctx₀ P act args
        have hs1Spec : ∀ α, α ∈ s₁ ↔ α ∈ task.apply { a | a ∈ task.init } ⟨act, args⟩ :=
          applyEKABStepB_spec task ctx₀ P act args hargsMem
            (fun e he => (hPeffs e he).1)
            (fun e he env hmem => hecqEval e.cond (hcondU act hact e he) (hPeffs e he).2 env hmem)
        have hcons1 : Consistent s₁ task.domain.tbox := by
          rw [hTbox]
          exact (consistent_iff_satBot hwfT hrankInv hdirInv hregSub hregCh hB hfreshT
            (applyEKABStepB_fresh task T ctx₀ P act args hact)
            (applyEKABStepB_adom_sub task T ctx₀ P act args hwfTask hact hargsMem)
            (nominals_sub_taskOList task hwfT.1) (zero_mem_taskOList task T) hPm hPn).mp hcons1B
        have hcons1Set : ConsistentSet (task.apply { a | a ∈ task.init } ⟨act, args⟩)
            task.domain.tbox :=
          (consistentSet_congr hs1Spec).mp ((consistentSet_list s₁ task.domain.tbox).mpr hcons1)
        refine ⟨[⟨act, args⟩], ⟨task.apply { a | a ∈ task.init } ⟨act, args⟩, ?_, ?_⟩, by simp⟩
        · exact ⟨⟨hact, hargsLen, hargsMem, hpreEval, hcons1Set⟩, rfl⟩
        · exact (hs1Spec task.goal).mp (List.contains_iff_mem.mp hgoal1B)
      · rintro ⟨π, ⟨s', hexec, hgoal'⟩, hlen⟩
        cases π with
        | nil =>
          simp only [EKABTask.Executes_eq1] at hexec
          subst hexec
          exact absurd hgoal' hnotGoal0
        | cons g π' =>
          cases π' with
          | cons _ _ => simp at hlen
          | nil =>
            simp only [EKABTask.Executes_eq1, EKABTask.Executes_eq2] at hexec
            obtain ⟨⟨hact, hargsLen, hargsMem, hpreEval, hcons1Set⟩, rfl⟩ := hexec
            obtain ⟨hPpar, hPpre, hPeffs⟩ := hActBdg g.action hact
            have hcnt : min P (powCapped P D.length g.action.params.length) =
                D.length ^ g.action.params.length := by
              rw [powCapped_eq_of_le P D.length g.action.params.length hPpar,
                Nat.min_eq_right hPpar]
            have hargsD : ∀ o ∈ g.args, o ∈ D := fun o ho =>
              mem_dedupList.mpr (List.mem_toFinset.mp (hargsMem o ho))
            obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D hargsLen hargsD
            refine ⟨g.action, hact, List.any_eq_true.mpr ⟨idx, ?_, ?_⟩⟩
            · rw [List.mem_range, hcnt]; exact hidx
            · rw [hdec]
              simp only [Bool.and_eq_true]
              have henvMem : ∀ kv ∈ g.action.params.zip g.args, kv.2 ∈ task.objs.toFinset :=
                fun kv hkv => hargsMem kv.2 (List.of_mem_zip hkv).2
              have hpreB :
                  evalECQStack D ctx₀ (g.action.params.zip g.args) g.action.pre P = true := by
                refine (hecqEval g.action.pre (hpreU g.action hact) hPpre
                  (g.action.params.zip g.args) henvMem).mpr ?_
                rwa [show envLookup (g.action.params.zip g.args) =
                  assignParams g.action.params g.args (fun _ => 0) from
                  funext (envLookup_zip_eq_assignParams g.action.params g.args)]
              set s₁ := applyEKABStepB task ctx₀ P g.action g.args
              have hs1Spec : ∀ α, α ∈ s₁ ↔ α ∈ task.apply { a | a ∈ task.init } g :=
                applyEKABStepB_spec task ctx₀ P g.action g.args hargsMem
                  (fun e he => (hPeffs e he).1)
                  (fun e he env hmem =>
                    hecqEval e.cond (hcondU g.action hact e he) (hPeffs e he).2 env hmem)
              have hcons1 : Consistent s₁ task.domain.tbox :=
                (consistentSet_list s₁ task.domain.tbox).mp
                  ((consistentSet_congr hs1Spec).mpr hcons1Set)
              have hcons1B : !(satClosureB T' s₁ OList P).getD 0 false = true := by
                rw [hTbox] at hcons1
                exact (consistent_iff_satBot hwfT hrankInv hdirInv hregSub hregCh hB hfreshT
                  (applyEKABStepB_fresh task T ctx₀ P g.action g.args hact)
                  (applyEKABStepB_adom_sub task T ctx₀ P g.action g.args hwfTask hact hargsMem)
                  (nominals_sub_taskOList task hwfT.1)
                  (zero_mem_taskOList task T) hPm hPn).mpr hcons1
              exact ⟨hpreB, hcons1B, List.contains_iff_mem.mpr ((hs1Spec task.goal).mpr hgoal')⟩

/-! ### Double-Exponential Size Bounds and `TwoEXP` Membership -/

private lemma le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))

private lemma pow_le_two_pow_mul (a b k : ℕ) (ha : a ≤ 2 ^ k) : a ^ b ≤ 2 ^ (k * b) := by
  calc a ^ b ≤ (2 ^ k) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (k * b) := (Nat.pow_mul 2 k b).symm

private lemma enc_cq_atoms_le_task (task : EKABTask) {uq : UCQ} (huq : uq ∈ taskUCQs task)
    {cq : CQ} (hcq : cq ∈ uq) : cq.atoms.length ≤ (encEKABTask task).length := by
  have h1 : cq.atoms.length ≤ (encCQ cq).length := by
    have h2 := length_le_encList encCQAtom cq.atoms
    have h3 : (encCQ cq).length =
        2 * (encList encNat cq.exVars).length + 1 + (encList encCQAtom cq.atoms).length := by
      simp [encCQ_def, mkEnc_def]
    omega
  have h2 : (encCQ cq).length ≤ (encUCQ uq).length :=
    SizedListEncoding.length_elem_le (encA := encCQ) (encL := encList encCQ) uq cq hcq
  have hsubECQ : ∀ (φ : ECQ) (q : UCQ) (fv : List ℕ), (q, fv) ∈ φ.ucqs →
      (encUCQ q).length ≤ (encECQ φ).length := by
    intro φ
    induction φ with
    | atom _ => intro q fv hfv; simp [ECQ.ucqs_eq1] at hfv
    | ucq q' fv' =>
      intro q fv hfv
      simp only [ECQ.ucqs_eq2, List.mem_singleton, Prod.mk.injEq] at hfv
      rcases hfv with ⟨rfl, rfl⟩
      have hlen : (encECQ (.ucq q fv)).length =
          2 * (encUCQ q).length + 1 + (encList encNat fv).length + 3 := by
        have h : encECQ (.ucq q fv) =
            false :: false :: true :: (frame (encUCQ q) ++ encList encNat fv) := rfl
        rw [h]; simp [length_frame]
      omega
    | not f ih =>
      intro q fv hfv
      have : (encECQ (.not f)).length = (encECQ f).length + 3 := by
        simp [encECQ_def, mkEnc_def, serializeECQ_eq3]
      have := ih q fv hfv; omega
    | and f g ih1 ih2 =>
      intro q fv hfv
      have hlen : (encECQ (.and f g)).length =
          2 * (encECQ f).length + 1 + (encECQ g).length + 3 := by
        have h : encECQ (.and f g) =
            false :: true :: true :: (frame (encECQ f) ++ encECQ g) := rfl
        rw [h]; simp [length_frame]
      rcases List.mem_append.mp hfv with hf | hg
      · have := ih1 q fv hf; omega
      · have := ih2 q fv hg; omega
    | ex v f ih =>
      intro q fv hfv
      have hlen : (encECQ (.ex v f)).length =
          2 * (encNat v).length + 1 + (encECQ f).length + 3 := by
        have h : encECQ (.ex v f) =
            true :: false :: false :: (frame (encNat v) ++ encECQ f) := rfl
        rw [h]; simp [length_frame]
      have := ih q fv hfv; omega
  have hsubB : ∀ (φ : ECQ) {q : UCQ}, q ∈ ecqExtractUCQsB φ →
      (encUCQ q).length ≤ (encECQ φ).length := fun φ q hq => by
    obtain ⟨fv, hfv⟩ := (mem_ecqExtractUCQsB_iff φ q).mp hq
    exact hsubECQ φ q fv hfv
  rw [taskUCQs_def, List.mem_flatMap] at huq
  obtain ⟨act, hact, hmem⟩ := huq
  have hactLe : (encEKABAction act).length ≤ (encEKABTask task).length := by
    have ha1 := SizedListEncoding.length_elem_le (encA := encEKABAction)
      (encL := encList encEKABAction) task.domain.actions act hact
    have hd : (encList encEKABAction task.domain.actions).length ≤
        (encEKABDomain task.domain).length := by
      simp [encEKABDomain_def, mkEnc_def]; omega
    have ht : (encEKABDomain task.domain).length ≤ (encEKABTask task).length := by
      simp [encEKABTask_def, mkEnc_def]; omega
    omega
  rcases List.mem_append.mp hmem with hpre | heffs
  · have hp1 := hsubB act.pre hpre
    have hp2 : (encECQ act.pre).length ≤ (encEKABAction act).length := by
      simp [encEKABAction_def, mkEnc_def]; omega
    omega
  · rw [List.mem_flatMap] at heffs
    obtain ⟨e, he, hcond⟩ := heffs
    have hc1 := hsubB e.cond hcond
    have hc2 : (encECQ e.cond).length ≤ (encEKABEffect e).length := by
      simp [encEKABEffect_def, mkEnc_def]; omega
    have hc3 := SizedListEncoding.length_elem_le (encA := encEKABEffect)
      (encL := encList encEKABEffect) act.effs e he
    have hc4 : (encList encEKABEffect act.effs).length ≤ (encEKABAction act).length := by
      simp [encEKABAction_def, mkEnc_def]; omega
    omega

private lemma budgetOk_of_uniform_bound (task : EKABTask) (T : HornSROIQTBox)
    (hwfT : T.WellFormed) (K : ℕ)
    (hN : (encEKABTask task).length ≤ K)
    (hTlen : (encHornSROIQTBox T).length ≤ K)
    (hOlen : (taskOList task T).length ≤ K)
    (P : ℕ) (hP_ge : 2 ^ (2 ^ ((K + 25) ^ 3)) ≤ P) :
    SROIQBudgetOk task T P := by
  dsimp only [SROIQBudgetOk]
  have hT_cs : T.base.concepts.length ≤ K := by
    have h1 := length_le_encList encNat T.base.concepts
    have h2 : (encList encNat T.base.concepts).length ≤ (encHornSROIQTBox T).length := by
      simp [encHornSROIQTBox_def, encHornALCHOIQTBox_def, mkEnc_def]; omega
    omega
  have hT_rs : T.base.roles.length ≤ K := by
    have h1 := length_le_encList encNat T.base.roles
    have h2 : (encList encNat T.base.roles).length ≤ (encHornSROIQTBox T).length := by
      simp [encHornSROIQTBox_def, encHornALCHOIQTBox_def, mkEnc_def]; omega
    omega
  have hT_ev : T.evenRoles.length ≤ K :=
    le_trans (List.length_filter_le _ _) hT_rs
  have hT_ax : T.base.axioms.length ≤ K := by
    have h1 := length_le_encList encHornALCHOIQAxiom T.base.axioms
    have h2 : (encList encHornALCHOIQAxiom T.base.axioms).length ≤
        (encHornSROIQTBox T).length := by
      simp [encHornSROIQTBox_def, encHornALCHOIQTBox_def, mkEnc_def]; omega
    omega
  have hT_ch : T.roleChains.length ≤ K := by
    have h1 := length_le_encList (encPair encNat (encPair encNat encNat)) T.roleChains
    have h2 : (encList (encPair encNat (encPair encNat encNat)) T.roleChains).length ≤
        (encHornSROIQTBox T).length := by
      simp [encHornSROIQTBox_def, mkEnc_def]
    omega
  have hD_le : (dedupList task.objs).length ≤ K := by
    have h1 : (dedupList task.objs).length ≤ task.objs.length := by
      clear * -; induction task.objs with
      | nil => simp [dedupList_eq1]
      | cons x xs ih => simp only [dedupList_eq2]; split_ifs <;> simp <;> omega
    have h2 := length_le_encList encNat task.objs
    have h3 : (encList encNat task.objs).length ≤ (encEKABTask task).length := by
      simp [encEKABTask_def, mkEnc_def]; omega
    omega
  have hcub : (K + 25) ^ 3 = K ^ 3 + 75 * K ^ 2 + 1875 * K + 15625 := by ring
  have hM_le : 4 * T.base.axioms.length + 6 * T.roleChains.length + 4 ≤ 10 * K + 4 := by omega
  have h10K : 10 * K + 4 ≤ 2 ^ (K + 4) := by
    have hpow : 16 * (K + 1) ≤ 16 * 2 ^ K := Nat.mul_le_mul_left 16 (by
      have := Nat.lt_two_pow_self (n := K); omega)
    have h24 : 2 ^ (K + 4) = 16 * 2 ^ K := by rw [Nat.pow_add]; ring
    omega
  have hQ_le : (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^
      (T.evenRoles.length + 2) ≤ 2 ^ ((K + 4) * (K + 2)) := by
    calc (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (T.evenRoles.length + 2)
        ≤ (10 * K + 4) ^ (K + 2) :=
          le_trans (Nat.pow_le_pow_left hM_le _) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ ((K + 4) * (K + 2)) := pow_le_two_pow_mul _ _ _ h10K
  have hExpMono : ∀ m : ℕ, m ≤ (K + 25) ^ 3 → 2 ^ m ≤ 2 ^ ((K + 25) ^ 3) := fun m hm =>
    Nat.pow_le_pow_right (by decide) hm
  have hP_of_exp : ∀ a m : ℕ, a ≤ 2 ^ m → m ≤ 2 ^ ((K + 25) ^ 3) → a ≤ P := fun a m ha hm =>
    le_trans ha (le_trans (Nat.pow_le_pow_right (by decide) hm) hP_ge)
  have hP_nfa : 3 * (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^
      (T.evenRoles.length + 2) ≤ P := by
    have h1 : 3 * (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^
        (T.evenRoles.length + 2) ≤ 2 ^ (2 + (K + 4) * (K + 2)) := by
      have h34 : 3 ≤ 2 ^ 2 := by decide
      rw [Nat.pow_add 2 2 ((K + 4) * (K + 2))]
      exact Nat.mul_le_mul h34 hQ_le
    refine hP_of_exp _ _ h1 (le_trans (le_two_pow_self _) (hExpMono _ ?_))
    have hq : 2 + (K + 4) * (K + 2) = K ^ 2 + 6 * K + 10 := by ring
    nlinarith only [hcub, hq]
  have hT'_cs : ∀ rank dir,
      (unfoldSROIQ T rank dir (T.evenRoles.length + 1) (taskFreshBase task T)).concepts.length ≤
        2 ^ (K ^ 2 + 7 * K + 10) := by
    intro rank dir
    have hlen := unfoldSROIQ_concepts_length T rank dir (T.evenRoles.length + 1)
      (taskFreshBase task T)
    have hmq := le_trans (sroiqMaxQ_le T rank dir (T.evenRoles.length + 1)) hQ_le
    have hK1 : K + 1 ≤ 2 ^ (K + 1) := le_two_pow_self (K + 1)
    have h1 : T.base.concepts.length + T.base.axioms.length *
        sroiqMaxQ T rank dir (T.evenRoles.length + 1) ≤
        (K + 1) * 2 ^ ((K + 4) * (K + 2)) := by
      have hpos : 1 ≤ 2 ^ ((K + 4) * (K + 2)) := Nat.one_le_two_pow
      have hmul : T.base.axioms.length * sroiqMaxQ T rank dir (T.evenRoles.length + 1) ≤
          K * 2 ^ ((K + 4) * (K + 2)) := Nat.mul_le_mul hT_ax hmq
      have hadd : T.base.concepts.length ≤ 1 * 2 ^ ((K + 4) * (K + 2)) := by
        have hK2 : K ≤ 2 ^ ((K + 4) * (K + 2)) :=
          le_trans (le_two_pow_self K) (Nat.pow_le_pow_right (by decide) (by nlinarith only))
        omega
      rw [Nat.add_mul]
      omega
    rw [hlen]
    calc T.base.concepts.length + T.base.axioms.length *
          sroiqMaxQ T rank dir (T.evenRoles.length + 1)
        ≤ 2 ^ (K + 1) * 2 ^ ((K + 4) * (K + 2)) :=
          le_trans h1 (Nat.mul_le_mul_right _ hK1)
      _ = 2 ^ ((K + 1) + (K + 4) * (K + 2)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (K ^ 2 + 7 * K + 10) := Nat.pow_le_pow_right (by decide) (by nlinarith only)
  refine ⟨?_, hP_nfa, ?_, ?_, ?_, ?_⟩
  · have h2e : 2 * (T.evenRoles.length + 1) ≤ 2 ^ (K + 2) := by
      have := le_two_pow_self (K + 1)
      have hpow : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [Nat.pow_succ]; ring
      omega
    have h1 : (2 * (T.evenRoles.length + 1)) ^ T.evenRoles.length ≤ 2 ^ ((K + 2) * K) :=
      le_trans (pow_le_two_pow_mul _ _ _ h2e)
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hT_ev))
    exact hP_of_exp _ _ h1 (le_trans (le_two_pow_self _) (hExpMono _ (by nlinarith only [hcub])))
  · exact hP_of_exp _ _ (Nat.pow_le_pow_right (by decide) hT_rs)
      (le_trans (le_two_pow_self K) (hExpMono _ (by nlinarith only [hcub])))
  · intro rank dir
    exact hP_of_exp _ _ le_rfl (le_trans (hT'_cs rank dir) (hExpMono _ (by nlinarith only [hcub])))
  · intro act hact
    have hactLe : (encEKABAction act).length ≤ K := by
      have ha1 := SizedListEncoding.length_elem_le (encA := encEKABAction)
        (encL := encList encEKABAction) task.domain.actions act hact
      have hd : (encList encEKABAction task.domain.actions).length ≤
          (encEKABDomain task.domain).length := by
        simp [encEKABDomain_def, mkEnc_def]; omega
      have ht : (encEKABDomain task.domain).length ≤ (encEKABTask task).length := by
        simp [encEKABTask_def, mkEnc_def]; omega
      omega
    have hparLe : act.params.length ≤ K := by
      have h1 := length_le_encList encNat act.params
      have h2 : (encList encNat act.params).length ≤ (encEKABAction act).length := by
        simp [encEKABAction_def, mkEnc_def]; omega
      omega
    have hpreLe : ecqSize act.pre ≤ K := by
      have h1 := ecqSize_le_encLen act.pre
      have h2 : (encECQ act.pre).length ≤ (encEKABAction act).length := by
        simp [encEKABAction_def, mkEnc_def]; omega
      omega
    have hpowSmall : ∀ a b : ℕ, a ≤ K + 2 → b ≤ 2 * K + 1 → a ^ b ≤ P := by
      intro a b ha hb
      have h1 : a ^ b ≤ 2 ^ ((K + 2) * (2 * K + 1)) :=
        le_trans (pow_le_two_pow_mul a b (K + 2) (le_trans ha (le_two_pow_self _)))
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb))
      exact hP_of_exp _ _ h1 (le_trans (le_two_pow_self _) (hExpMono _ (by nlinarith only [hcub])))
    refine ⟨hpowSmall _ _ (by omega) (by omega),
      le_trans (ecqSteps_le_pow _ _) (hpowSmall _ _ (by omega) (by omega)), fun e he => ?_⟩
    have heLe : (encEKABEffect e).length ≤ K := by
      have h1 := SizedListEncoding.length_elem_le (encA := encEKABEffect)
        (encL := encList encEKABEffect) act.effs e he
      have h2 : (encList encEKABEffect act.effs).length ≤ (encEKABAction act).length := by
        simp [encEKABAction_def, mkEnc_def]; omega
      omega
    have hvsLe : (dedupList e.vars).length ≤ K := by
      have h1 : (dedupList e.vars).length ≤ e.vars.length := by
        clear * -; induction e.vars with
        | nil => simp [dedupList_eq1]
        | cons x xs ih => simp only [dedupList_eq2]; split_ifs <;> simp <;> omega
      have h2 := length_le_encList encNat e.vars
      have h3 : (encList encNat e.vars).length ≤ (encEKABEffect e).length := by
        simp [encEKABEffect_def, mkEnc_def]; omega
      omega
    have hcondLe : ecqSize e.cond ≤ K := by
      have h1 := ecqSize_le_encLen e.cond
      have h2 : (encECQ e.cond).length ≤ (encEKABEffect e).length := by
        simp [encEKABEffect_def, mkEnc_def]; omega
      omega
    exact ⟨hpowSmall _ _ (by omega) (by omega),
      le_trans (ecqSteps_le_pow _ _) (hpowSmall _ _ (by omega) (by omega))⟩
  · intro vals uq huq cq hcq
    let rank := rankFromVals T.evenRoles vals
    let dir := dirFromVals T.evenRoles vals
    let B := T.evenRoles.length + 1
    let T' := unfoldSROIQ T rank dir B (taskFreshBase task T)
    let nfaTbl := buildRoleNFATableP T vals B P
    have hqLen : cq.atoms.length ≤ K := le_trans (enc_cq_atoms_le_task task huq hcq) hN
    have hM' : T'.concepts.length ≤ 2 ^ (K ^ 2 + 7 * K + 10) := hT'_cs rank dir
    have hR_le : (canonRootsB (satU (taskOList task T).length T'.concepts.length P)
        (satClosureB T' task.init (taskOList task T) P)).length ≤
        (taskOList task T).length + 2 ^ T'.concepts.length := by
      have h1 : (canonRootsB (satU (taskOList task T).length T'.concepts.length P)
          (satClosureB T' task.init (taskOList task T) P)).length ≤
          (taskOList task T).length + min P (2 ^ T'.concepts.length) := by
        dsimp only [canonRootsB_def, satU_def, satTwoM_def]
        exact le_trans (List.length_filter_le _ _) (by simp)
      have h2 : min P (2 ^ T'.concepts.length) ≤ 2 ^ T'.concepts.length := min_le_right _ _
      omega
    have hT'_rs : T'.roles.length = T.base.roles.length := by simp [T', unfoldSROIQ_def]
    have hnMS_le : numMS (canonRootsB (satU (taskOList task T).length T'.concepts.length P)
        (satClosureB T' task.init (taskOList task T) P)).length
        (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P) ≤
        2 ^ (2 * T'.concepts.length + 2 * K + 4) := by
      set R := (canonRootsB (satU (taskOList task T).length T'.concepts.length P)
        (satClosureB T' task.init (taskOList task T) P)).length
      set M := satTwoM T'.concepts.length P
      set N := satTwoN T'.roles.length P
      have h2M : M ≤ 2 ^ T'.concepts.length := min_le_right _ _
      have h2N : N ≤ 2 ^ K :=
        le_trans (min_le_right _ _) (by rw [hT'_rs]; exact Nat.pow_le_pow_right (by decide) hT_rs)
      have hRM : R + M ≤ 2 ^ (T'.concepts.length + K + 2) := by
        have hK1 : K ≤ 2 ^ (K + 1) := le_trans (Nat.le_succ K) (le_two_pow_self _)
        have hpow : 2 ^ (T'.concepts.length + K + 2) =
            2 * (2 ^ T'.concepts.length * 2 ^ (K + 1)) := by
          rw [show T'.concepts.length + K + 2 = (T'.concepts.length + (K + 1)) + 1 by omega,
            Nat.pow_succ, Nat.pow_add]
          ring
        have hpos1 : 1 ≤ 2 ^ T'.concepts.length := Nat.one_le_two_pow
        have hpos2 : 2 ≤ 2 ^ (K + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have h21 : 2 ^ (K + 1) + 2 * 2 ^ T'.concepts.length ≤
            2 * (2 ^ T'.concepts.length * 2 ^ (K + 1)) := by nlinarith only [hpos1, hpos2]
        omega
      have hNM : N * M ≤ 2 ^ (T'.concepts.length + K) := by
        rw [Nat.pow_add, mul_comm (2 ^ T'.concepts.length)]
        exact Nat.mul_le_mul h2N h2M
      have hprod : (R + M) * N * M ≤ 2 ^ (2 * T'.concepts.length + 2 * K + 2) := by
        rw [Nat.mul_assoc]
        calc (R + M) * (N * M)
            ≤ 2 ^ (T'.concepts.length + K + 2) * 2 ^ (T'.concepts.length + K) :=
              Nat.mul_le_mul hRM hNM
          _ = 2 ^ (2 * T'.concepts.length + 2 * K + 2) := by
              rw [← Nat.pow_add]; congr 1; omega
      have hR_pow : R ≤ 2 ^ (2 * T'.concepts.length + 2 * K + 2) :=
        le_trans (le_trans (Nat.le_add_right R M) hRM)
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow4 : 2 ^ (2 * T'.concepts.length + 2 * K + 4) =
          4 * 2 ^ (2 * T'.concepts.length + 2 * K + 2) := by
        rw [show 2 * T'.concepts.length + 2 * K + 4 = (2 * T'.concepts.length + 2 * K + 2) + 2
          by omega, Nat.pow_add]
        ring
      dsimp only [numMS_def]
      omega
    have hmaxQ_le : ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
        (fun acc A => max acc A.numStates) 2) ≤ 2 ^ ((K + 4) * (K + 2)) := by
      have h2Q : 2 ≤ 2 ^ ((K + 4) * (K + 2)) := by
        have h1 : 1 ≤ (K + 4) * (K + 2) := Nat.mul_pos (by omega) (by omega)
        have : 2 ^ 1 ≤ 2 ^ ((K + 4) * (K + 2)) := Nat.pow_le_pow_right (by decide) h1
        simpa using this
      have hnfaEq := buildRoleNFATableP_eq hwfT vals B P hP_nfa
      have hatomLe : ∀ a : CQAtom,
          (atomRoleNFAB T nfaTbl a).numStates ≤ 2 ^ ((K + 4) * (K + 2)) := by
        intro a
        cases a with
        | top _ | bot _ | concept _ _ => simpa [atomRoleNFAB_eq1, atomRoleNFAB_eq2,
          singleRoleNFA_def] using h2Q
        | role r _ _ =>
          by_cases hr : r ∈ T.base.roles
          · have hcr : T.base.roles.contains r = true := List.contains_iff_mem.mpr hr
            simp only [atomRoleNFAB_eq1, hcr, ↓reduceIte]
            rw [hnfaEq r hr]
            exact le_trans (buildRoleNFAs_numStates_le T rank dir B r) hQ_le
          · have hcr : T.base.roles.contains r = false := by
              rw [Bool.eq_false_iff]; simpa using hr
            simp only [atomRoleNFAB_eq1, hcr, Bool.false_eq_true, ↓reduceIte]
            simpa [singleRoleNFA_def] using h2Q
      have hfold : ∀ (l : List CQAtom) (m : ℕ), m ≤ 2 ^ ((K + 4) * (K + 2)) →
          (l.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) m ≤
            2 ^ ((K + 4) * (K + 2)) := by
        intro l
        induction l with
        | nil => intro m hm; exact hm
        | cons a tl ih =>
          intro m hm
          simp only [List.map_cons, List.foldl_cons]
          exact ih _ (max_le hm (hatomLe a))
      exact hfold cq.atoms 2 h2Q
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤
          2 ^ ((8 * K + 2) * (8 * K + 1)) :=
        le_trans (pow_le_two_pow_mul _ _ (8 * K + 2)
            (le_trans (by omega) (le_two_pow_self (8 * K + 2))))
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
      exact hP_of_exp _ _ h1 (le_trans (le_two_pow_self _) (hExpMono _ (by nlinarith only [hcub])))
    · have h1 : (numMS (canonRootsB (satU (taskOList task T).length T'.concepts.length P)
          (satClosureB T' task.init (taskOList task T) P)).length
          (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)) ^ (8 * cq.atoms.length + 1) ≤
          2 ^ ((2 * T'.concepts.length + 2 * K + 4) * (8 * K + 1)) :=
        le_trans (pow_le_two_pow_mul _ _ _ hnMS_le)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
      refine hP_of_exp _ _ h1
        (le_trans ?_ (hExpMono (K ^ 2 + 15 * K + 20) (by nlinarith only [hcub])))
      have h8K : 8 * K + 1 ≤ 2 ^ (8 * K + 1) := le_two_pow_self _
      have hbase : 2 * T'.concepts.length + 2 * K + 4 ≤ 2 ^ (K ^ 2 + 7 * K + 13) := by
        have hK4 : 2 * K + 4 ≤ 2 ^ (K ^ 2 + 7 * K + 10) :=
          le_trans (le_two_pow_self _) (Nat.pow_le_pow_right (by decide) (by nlinarith only))
        have hpow : 2 ^ (K ^ 2 + 7 * K + 13) = 8 * 2 ^ (K ^ 2 + 7 * K + 10) := by
          rw [show K ^ 2 + 7 * K + 13 = (K ^ 2 + 7 * K + 10) + 3 by omega, Nat.pow_add]; ring
        omega
      calc (2 * T'.concepts.length + 2 * K + 4) * (8 * K + 1)
          ≤ 2 ^ (K ^ 2 + 7 * K + 13) * 2 ^ (8 * K + 1) := Nat.mul_le_mul hbase h8K
        _ = 2 ^ ((K ^ 2 + 7 * K + 13) + (8 * K + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (K ^ 2 + 15 * K + 20) := Nat.pow_le_pow_right (by decide) (by omega)
    · have h1 : (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤
          2 ^ ((8 * K + 1) * (2 * K)) :=
        le_trans (pow_le_two_pow_mul _ _ (8 * K + 1)
            (le_trans (by omega) (le_two_pow_self (8 * K + 1))))
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
      exact hP_of_exp _ _ h1 (le_trans (le_two_pow_self _) (hExpMono _ (by nlinarith only [hcub])))
    · have h1 : ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
          (fun acc A => max acc A.numStates) 2) ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤
          2 ^ (((K + 4) * (K + 2)) * (K * (8 * K + 1))) :=
        le_trans (pow_le_two_pow_mul _ _ _ hmaxQ_le)
          (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul hqLen (by omega))))
      have hmul1 : (K + 4) * (K + 2) * (K * (8 * K + 1)) ≤ 2 ^ (4 * K + 12) := by
        have h4 : K + 4 ≤ 2 ^ (K + 3) := by
          have := le_two_pow_self (K + 2)
          have : 2 ^ (K + 3) = 2 * 2 ^ (K + 2) := by rw [Nat.pow_succ]; ring
          omega
        have h2 : K + 2 ≤ 2 ^ (K + 2) := le_two_pow_self _
        have hK : K ≤ 2 ^ K := le_two_pow_self _
        have h8 : 8 * K + 1 ≤ 2 ^ (K + 4) := by
          have h1 := le_two_pow_self K
          have h2 : 2 ^ (K + 4) = 16 * 2 ^ K := by rw [Nat.pow_add]; ring
          have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
          omega
        calc (K + 4) * (K + 2) * (K * (8 * K + 1))
            ≤ (2 ^ (K + 3) * 2 ^ (K + 2)) * (2 ^ K * 2 ^ (K + 4)) :=
              Nat.mul_le_mul (Nat.mul_le_mul h4 h2) (Nat.mul_le_mul hK h8)
          _ = 2 ^ ((K + 3) + (K + 2) + (K + (K + 4))) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 ^ (4 * K + 12) := Nat.pow_le_pow_right (by decide) (by omega)
      exact hP_of_exp _ _ h1 (le_trans hmul1 (hExpMono (4 * K + 12) (by nlinarith only [hcub])))
    · have h1 : (numMS (canonRootsB (satU (taskOList task T).length T'.concepts.length P)
          (satClosureB T' task.init (taskOList task T) P)).length
          (satTwoM T'.concepts.length P) (satTwoN T'.roles.length P)) *
          ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
            (2 * cq.atoms.length) ≤
          2 ^ ((2 * T'.concepts.length + 2 * K + 4) + (K + 4) * (K + 2) * (2 * K)) := by
        rw [Nat.pow_add]
        exact Nat.mul_le_mul hnMS_le
          (le_trans (pow_le_two_pow_mul _ _ _ hmaxQ_le)
            (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))))
      refine hP_of_exp _ _ h1
        (le_trans ?_ (hExpMono (K ^ 2 + 7 * K + 20) (by nlinarith only [hcub])))
      have hterm1 : 2 * T'.concepts.length + 2 * K + 4 ≤ 2 ^ (K ^ 2 + 7 * K + 13) := by
        have hK4 : 2 * K + 4 ≤ 2 ^ (K ^ 2 + 7 * K + 10) :=
          le_trans (le_two_pow_self _) (Nat.pow_le_pow_right (by decide) (by nlinarith only))
        have hpow : 2 ^ (K ^ 2 + 7 * K + 13) = 8 * 2 ^ (K ^ 2 + 7 * K + 10) := by
          rw [show K ^ 2 + 7 * K + 13 = (K ^ 2 + 7 * K + 10) + 3 by omega, Nat.pow_add]; ring
        omega
      have hterm2 : (K + 4) * (K + 2) * (2 * K) ≤ 2 ^ (K ^ 2 + 7 * K + 13) := by
        have h4 : K + 4 ≤ 2 ^ (K + 3) := by
          have := le_two_pow_self (K + 2)
          have : 2 ^ (K + 3) = 2 * 2 ^ (K + 2) := by rw [Nat.pow_succ]; ring
          omega
        have h2 : K + 2 ≤ 2 ^ (K + 2) := le_two_pow_self _
        have h2K : 2 * K ≤ 2 ^ (K + 1) := by
          have := le_two_pow_self K
          have : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ]; ring
          omega
        calc (K + 4) * (K + 2) * (2 * K)
            ≤ (2 ^ (K + 3) * 2 ^ (K + 2)) * 2 ^ (K + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul h4 h2) h2K
          _ = 2 ^ ((K + 3) + (K + 2) + (K + 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 ^ (K ^ 2 + 7 * K + 13) := Nat.pow_le_pow_right (by decide) (by nlinarith only)
      have hpow : 2 ^ (K ^ 2 + 7 * K + 20) = 128 * 2 ^ (K ^ 2 + 7 * K + 13) := by
        rw [show K ^ 2 + 7 * K + 20 = (K ^ 2 + 7 * K + 13) + 7 by omega, Nat.pow_add]; ring
      omega

/-- **Theorem 4 (Upper Bound)** (`no-compilation.tex:25`):
The 1-step Horn-$\mathcal{SROIQ}$ eKAB planning problem `oneStepHornSROIQPlan` belongs to
`2ExpTime` (`TwoEXP encEKABTask`). -/
theorem oneStepHornSROIQ_mem_TwoEXP :
    oneStepHornSROIQPlan ∈ TwoEXP encEKABTask := by
  have hparseT : ComputableInPolyTime
      (fun task : EKABTask => parseHornSROIQTBox task.domain.tbox)
      encEKABTask (encOption encHornSROIQTBox) :=
    poly_parseHornSROIQTBox.comp (poly_ekabDom_tbox.comp poly_ekabTask_domain)
  obtain ⟨c₁, d₁, hB1⟩ := hparseT.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hB2⟩ := poly_taskOList.polyBounded_length.exists_le
  let K_fn (task : EKABTask) : ℕ :=
    let N := (encEKABTask task).length
    let M := c₁ * (N + 1) ^ d₁ + N
    c₂ * (2 * N + M + 2) ^ d₂ + M
  let L_fn (task : EKABTask) : ℕ := (K_fn task + 25) ^ 3
  have hL_poly : ComputableInPolyTime L_fn encEKABTask encUnary := by
    have hN : ComputableInPolyTime (fun task : EKABTask => (encEKABTask task).length)
        encEKABTask encUnary :=
      ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.of_eq (f := fun t : EKABTask => encEKABTask t)
          (encOut := encBits) fun _ => rfl)
    have hM : ComputableInPolyTime
        (fun task : EKABTask => c₁ * ((encEKABTask task).length + 1) ^ d₁ +
          (encEKABTask task).length) encEKABTask encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c₁)
          ((ComputableInPolyTime.unary_pow d₁).comp
            (ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1))))
        hN
    have hK : ComputableInPolyTime K_fn encEKABTask encUnary :=
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c₂)
          ((ComputableInPolyTime.unary_pow d₂).comp
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN) hM)
              (ComputableInPolyTime.const 2))))
        hM).of_enc_eq fun _ => rfl
    have hK25 := ComputableInPolyTime.unary_add' hK (ComputableInPolyTime.const 25)
    exact ((ComputableInPolyTime.unary_pow 3).comp hK25).of_enc_eq fun _ => rfl
  have hEq : oneStepHornSROIQPlan =
      { task | decOneStepHornSROIQ (task, 2 ^ (2 ^ L_fn task)) = true } := by
    ext task
    simp only [Set.mem_ofPred_eq]
    dsimp only [oneStepHornSROIQPlan_def, HornSROIQDomains_def]
    simp only [Set.mem_ofPred_eq]
    generalize hPeq : 2 ^ (2 ^ L_fn task) = P
    have hP_ge : 2 ^ (2 ^ ((K_fn task + 25) ^ 3)) ≤ P := hPeq ▸ le_rfl
    have hK_bounds : ∀ {T : HornSROIQTBox}, parseHornSROIQTBox task.domain.tbox = some T →
        (encEKABTask task).length ≤ K_fn task ∧
        (encHornSROIQTBox T).length ≤ K_fn task ∧
        (taskOList task T).length ≤ K_fn task := by
      intro T hpa
      have h1 := hB1 task
      rw [hpa] at h1
      have hTL : (encHornSROIQTBox T).length ≤ c₁ * ((encEKABTask task).length + 1) ^ d₁ := by
        have hopt : (encOption encHornSROIQTBox (some T)).length =
            (encHornSROIQTBox T).length + 1 := by
          simp [encOption]
        omega
      have h2 := hB2 (task, T)
      have hpair : ((encPair encEKABTask encHornSROIQTBox) (task, T)).length + 1 ≤
          2 * (encEKABTask task).length + (c₁ * ((encEKABTask task).length + 1) ^ d₁ +
            (encEKABTask task).length) + 2 := by
        simp only [length_encPair]; omega
      have hOL1 := length_le_encList encNat (taskOList task T)
      have hOL2 : (taskOList task T).length ≤
          c₂ * (2 * (encEKABTask task).length + (c₁ * ((encEKABTask task).length + 1) ^ d₁ +
            (encEKABTask task).length) + 2) ^ d₂ :=
        le_trans hOL1 (le_trans h2 (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpair d₂)))
      dsimp only [K_fn]
      omega
    constructor
    · rintro ⟨hwfTask, ⟨T, hwfT, hTbox⟩, hplan⟩
      have hsyn : ekabSyntacticWFB task = true := (ekabSyntacticWFB_iff task).mpr hwfTask.2
      obtain ⟨T₀, hparse0, hwfT0, hT0box, _, _, _⟩ := parseHornSROIQTBox_of_wellFormed hwfT
      have hparse : parseHornSROIQTBox task.domain.tbox = some T₀ := by rw [hTbox]; exact hparse0
      have hT0eq : task.domain.tbox = T₀.toTBox := by
        rw [hTbox]; exact (parseHornSROIQTBox_toTBox hparse0).symm
      obtain ⟨hN, hTL, hOL⟩ := hK_bounds hparse
      have hBdg := budgetOk_of_uniform_bound task T₀ hwfT0 (K_fn task) hN hTL hOL P hP_ge
      have hwfb : sroiqTBoxWFB T₀ P = true := sroiqTBoxWFB_complete hwfT0 hBdg.1
      have hfrEx : ∃ vals, findRankDirP T₀ P = some vals := by
        obtain ⟨⟨_, hnr, hinv, hax⟩, hch, hreg, _⟩ := hwfT0
        exact findRankDirP_complete hnr hinv (fun r s hm => hax (.roleSub r s) hm) hch hBdg.1 hreg
      obtain ⟨vals, hfr⟩ := hfrEx
      unfold decOneStepHornSROIQ
      simp only [hsyn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hparse, hwfb, hfr]
      exact (decOneStepHornSROIQCore_iff task hsyn hT0eq hwfT0 hfr hBdg).mpr ⟨hwfTask, hplan⟩
    · intro hdec
      unfold decOneStepHornSROIQ at hdec
      dsimp only at hdec
      cases hsyn : ekabSyntacticWFB task with
      | false => simp [hsyn] at hdec
      | true =>
        simp only [hsyn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hparse : parseHornSROIQTBox task.domain.tbox with
        | none => simp [hparse] at hdec
        | some T =>
          simp only [hparse] at hdec
          cases hwfb : sroiqTBoxWFB T P with
          | false => simp [hwfb] at hdec
          | true =>
            simp only [hwfb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
            cases hfr : findRankDirP T P with
            | none => simp [hfr] at hdec
            | some vals =>
              simp only [hfr] at hdec
              have hwfT : T.WellFormed := sroiqTBoxWFB_sound hwfb
              have hTbox : task.domain.tbox = T.toTBox := (parseHornSROIQTBox_toTBox hparse).symm
              obtain ⟨hN, hTL, hOL⟩ := hK_bounds hparse
              have hBdg := budgetOk_of_uniform_bound task T hwfT (K_fn task) hN hTL hOL P hP_ge
              obtain ⟨hwfTask, hplan⟩ :=
                (decOneStepHornSROIQCore_iff task hsyn hTbox hwfT hfr hBdg).mp hdec
              exact ⟨hwfTask, ⟨T, hwfT, hTbox⟩, hplan⟩
  rw [hEq]
  exact setOf_mem_TwoEXP_of_computableInPolyTime_doublePad poly_decOneStepHornSROIQ hL_poly

end Papers.arxiv_2203_09361
