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

public import Papers.arxiv_2203_09361.HornSROIQUpperWalkECQ
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Basic

/-!
# Horn-$\mathcal{SROIQ}$ eKAB Syntactic Checkers, Fresh Signatures, and Action Application

Defines polynomial-time computable syntactic well-formedness checkers for eKAB tasks and
Horn-$\mathcal{SROIQ}$ TBoxes (`ekabSyntacticWFB`, `sroiqTBoxWFB`), the combined active-domain
and fresh-concept base constructors (`taskOList`, `taskFreshBase`), and one-step eKAB action
execution (`applyEKABStepB`), together with exact semantic equivalence and `ComputableInPolyTime`
proofs.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Syntactic Well-Formedness Checkers for eKAB Tasks and Horn-SROIQ TBoxes -/

private lemma mem_adom_iff (s : State) (c : ℕ) :
    c ∈ s.adom ↔ ∃ a ∈ s, c ∈ a.args := by
  dsimp only [State.adom_def]
  induction s with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset, ih, List.mem_cons]
    constructor
    · rintro (hc | ⟨b, hb, hcb⟩)
      · exact ⟨a, Or.inl rfl, hc⟩
      · exact ⟨b, Or.inr hb, hcb⟩
    · rintro ⟨b, rfl | hb, hcb⟩
      · exact Or.inl hcb
      · exact Or.inr ⟨b, hb, hcb⟩

/-- Check well-formedness of an effect atom against predicate list, objects, and allowed vars. -/
@[expose]
def atomEffWFB (preds : List PredSym) (objs allowed : List ℕ) (at_ : Atom) : Bool :=
  preds.contains at_.pred &&
  (at_.args.length == at_.pred.arity) &&
  at_.args.all fun t =>
    if termIsConst t then objs.contains (termPayload t) else allowed.contains (termPayload t)

private lemma atomEffWFB_iff (preds : List PredSym) (objs allowed : List ℕ) (at_ : Atom) :
    atomEffWFB preds objs allowed at_ = true ↔
      at_.pred ∈ preds ∧ at_.args.length = at_.pred.arity ∧
      at_.consts ⊆ objs.toFinset ∧ at_.vars ⊆ allowed.toFinset := by
  unfold atomEffWFB
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hp, hlen⟩, hargs⟩
    refine ⟨hp, hlen, fun c hc => ?_, fun v hv => ?_⟩
    · rw [Atom.mem_consts_iff] at hc
      have h := hargs (.const c) hc
      simpa [termIsConst_eq1, termIsConst_eq2, termPayload_eq1, termPayload_eq2] using h
    · rw [Atom.mem_vars_iff] at hv
      have h := hargs (.var v) hv
      simpa [termIsConst_eq1, termIsConst_eq2, termPayload_eq1, termPayload_eq2] using h
  · rintro ⟨hp, hlen, hc, hv⟩
    refine ⟨⟨hp, hlen⟩, fun t ht => ?_⟩
    cases t with
    | const c =>
      simpa [termIsConst_eq1, termIsConst_eq2, termPayload_eq1, termPayload_eq2] using
        List.mem_toFinset.mp (hc ((Atom.mem_consts_iff at_ c).mpr ht))
    | var v =>
      simpa [termIsConst_eq1, termIsConst_eq2, termPayload_eq1, termPayload_eq2] using
        List.mem_toFinset.mp (hv ((Atom.mem_vars_iff at_ v).mpr ht))

/-- Syntactic well-formedness checker for an `EKABTask` (all conjuncts of `EKABTask.WellFormed`
except `Consistent task.init task.domain.tbox`). -/
@[expose]
def ekabSyntacticWFB (task : EKABTask) : Bool :=
  task.init.all (fun a => a.args.all fun c => task.objs.contains c) &&
  task.goal.args.all (fun c => task.objs.contains c) &&
  task.domain.preds.contains task.goal.pred &&
  (task.goal.args.length == task.goal.pred.arity) &&
  task.init.all (fun a => task.domain.preds.contains a.pred && (a.args.length == a.pred.arity)) &&
  task.domain.actions.all fun act =>
    ecqFreeVarsSubB act.params act.pre &&
    act.effs.all fun e =>
      let allowed := act.params ++ e.vars
      ecqFreeVarsSubB allowed e.cond &&
      e.add.all (atomEffWFB task.domain.preds task.objs allowed) &&
      e.del.all (atomEffWFB task.domain.preds task.objs allowed)

theorem ekabSyntacticWFB_iff (task : EKABTask) :
    ekabSyntacticWFB task = true ↔
      task.init.adom ⊆ task.objs.toFinset ∧
      task.goal.args.toFinset ⊆ task.objs.toFinset ∧
      task.goal.pred ∈ task.domain.preds ∧
      task.goal.args.length = task.goal.pred.arity ∧
      (∀ a ∈ task.init, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity) ∧
      (∀ act ∈ task.domain.actions,
        act.pre.freeVars ⊆ act.params.toFinset ∧
        ∀ e ∈ act.effs,
          e.cond.freeVars ⊆ act.params.toFinset ∪ e.vars.toFinset ∧
          (∀ at_ ∈ e.add, at_.pred ∈ task.domain.preds ∧ at_.args.length = at_.pred.arity ∧
            at_.consts ⊆ task.objs.toFinset ∧
            at_.vars ⊆ act.params.toFinset ∪ e.vars.toFinset) ∧
          (∀ at_ ∈ e.del, at_.pred ∈ task.domain.preds ∧ at_.args.length = at_.pred.arity ∧
            at_.consts ⊆ task.objs.toFinset ∧
            at_.vars ⊆ act.params.toFinset ∪ e.vars.toFinset)) := by
  unfold ekabSyntacticWFB
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq,
    ecqFreeVarsSubB_iff, atomEffWFB_iff, List.toFinset_append]
  have hadom : (∀ a ∈ task.init, ∀ c ∈ a.args, c ∈ task.objs) ↔
      task.init.adom ⊆ task.objs.toFinset := by
    constructor
    · intro h c hc
      obtain ⟨a, ha, hca⟩ := (mem_adom_iff task.init c).mp hc
      exact List.mem_toFinset.mpr (h a ha c hca)
    · intro h a ha c hca
      exact List.mem_toFinset.mp (h ((mem_adom_iff task.init c).mpr ⟨a, ha, hca⟩))
  have hgoal : (∀ c ∈ task.goal.args, c ∈ task.objs) ↔
      task.goal.args.toFinset ⊆ task.objs.toFinset := by
    simp [Finset.subset_iff]
  rw [hadom, hgoal]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, h5, fun act hact => ?_⟩
    obtain ⟨hp, he⟩ := h6 act hact
    exact ⟨hp, fun e hme => by obtain ⟨⟨hc, ha⟩, hd⟩ := he e hme; exact ⟨hc, ha, hd⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, fun act hact => ?_⟩
    obtain ⟨hp, he⟩ := h6 act hact
    exact ⟨hp, fun e hme => by obtain ⟨hc, ha, hd⟩ := he e hme; exact ⟨⟨hc, ha⟩, hd⟩⟩

private theorem poly_atomEffWFB :
    ComputableInPolyTime
      (fun p : ((List PredSym × List ℕ) × List ℕ) × Atom => atomEffWFB p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encPredSym) (encList encNat)) (encList encNat)) encAtom)
      encBool := by
  unfold atomEffWFB
  let ePO := encPair (encList encPredSym) (encList encNat)
  let ePOA := encPair ePO (encList encNat)
  have hpoa := ComputableInPolyTime.fst ePOA encAtom
  have hat := ComputableInPolyTime.snd ePOA encAtom
  have hpreds := (ComputableInPolyTime.fst (encList encPredSym) (encList encNat)).comp
    ((ComputableInPolyTime.fst ePO (encList encNat)).comp hpoa)
  have hobjs := (ComputableInPolyTime.snd (encList encPredSym) (encList encNat)).comp
    ((ComputableInPolyTime.fst ePO (encList encNat)).comp hpoa)
  have hall := (ComputableInPolyTime.snd ePO (encList encNat)).comp hpoa
  have hpred := poly_atom_pred.comp hat
  have hargs := poly_atom_args.comp hat
  have h1 := poly_list_contains hpreds hpred
  have h2 := ComputableInPolyTime.beq
    (poly_unary_to_binary.comp ((ComputableInPolyTime.length_list encTerm).comp hargs))
    (poly_predSym_arity.comp hpred)
  have htermTest : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × Term =>
        if termIsConst q.2 then q.1.1.contains (termPayload q.2)
        else q.1.2.contains (termPayload q.2))
      (encPair (encPair (encList encNat) (encList encNat)) encTerm) encBool := by
    have hq1 := ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encTerm
    have ht := ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encTerm
    have hpay := poly_termPayload.comp ht
    exact ComputableInPolyTime.ite (poly_termIsConst.comp ht)
      (poly_list_contains ((ComputableInPolyTime.fst _ _).comp hq1) hpay)
      (poly_list_contains ((ComputableInPolyTime.snd _ _).comp hq1) hpay)
  have h3 := ComputableInPolyTime.allWith htermTest (hobjs.prod hall) hargs
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

theorem poly_ekabSyntacticWFB : ComputableInPolyTime ekabSyntacticWFB encEKABTask encBool := by
  unfold ekabSyntacticWFB
  have hdom := poly_ekabTask_domain
  have hpreds := poly_ekabDom_preds.comp hdom
  have hacts := poly_ekabDom_actions.comp hdom
  have hobjs := poly_ekabTask_objs
  have hinit := poly_ekabTask_init
  have hgoal := poly_ekabTask_goal
  have h1 := ComputableInPolyTime.allWith
    (ComputableInPolyTime.allWith
      (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.snd (encList encNat) encNat))
      (ComputableInPolyTime.fst (encList encNat) encGroundAtom)
      (poly_groundAtom_args.comp (ComputableInPolyTime.snd (encList encNat) encGroundAtom)))
    hobjs hinit
  have h2 := ComputableInPolyTime.allWith
    (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encNat)
      (ComputableInPolyTime.snd (encList encNat) encNat))
    hobjs (poly_groundAtom_args.comp hgoal)
  have h3 := poly_list_contains hpreds (poly_groundAtom_pred.comp hgoal)
  have h4 := ComputableInPolyTime.beq
    (poly_unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp (poly_groundAtom_args.comp hgoal)))
    (poly_predSym_arity.comp (poly_groundAtom_pred.comp hgoal))
  have h5 := ComputableInPolyTime.allWith
    (by
      have hp := ComputableInPolyTime.fst (encList encPredSym) encGroundAtom
      have ha := ComputableInPolyTime.snd (encList encPredSym) encGroundAtom
      exact ComputableInPolyTime.bool_and'
        (poly_list_contains hp (poly_groundAtom_pred.comp ha))
        (ComputableInPolyTime.beq
          (poly_unary_to_binary.comp
            ((ComputableInPolyTime.length_list encNat).comp (poly_groundAtom_args.comp ha)))
          (poly_predSym_arity.comp (poly_groundAtom_pred.comp ha))))
    hpreds hinit
  have h6 : ComputableInPolyTime
      (fun task : EKABTask =>
        task.domain.actions.all fun act =>
          ecqFreeVarsSubB act.params act.pre &&
          act.effs.all fun e =>
            let allowed := act.params ++ e.vars
            ecqFreeVarsSubB allowed e.cond &&
            e.add.all (atomEffWFB task.domain.preds task.objs allowed) &&
            e.del.all (atomEffWFB task.domain.preds task.objs allowed))
      encEKABTask encBool := by
    let ePO := encPair (encList encPredSym) (encList encNat)
    let ePOP := encPair ePO (encList encNat)
    have heffTest : ComputableInPolyTime
        (fun q : ((List PredSym × List ℕ) × List ℕ) × EKABEffect =>
          let allowed := q.1.2 ++ q.2.vars
          ecqFreeVarsSubB allowed q.2.cond &&
          q.2.add.all (atomEffWFB q.1.1.1 q.1.1.2 allowed) &&
          q.2.del.all (atomEffWFB q.1.1.1 q.1.1.2 allowed))
        (encPair ePOP encEKABEffect) encBool := by
      have hq1 := ComputableInPolyTime.fst ePOP encEKABEffect
      have he := ComputableInPolyTime.snd ePOP encEKABEffect
      have hpo := (ComputableInPolyTime.fst ePO (encList encNat)).comp hq1
      have hpar := (ComputableInPolyTime.snd ePO (encList encNat)).comp hq1
      have hall := (ComputableInPolyTime.listAppend encNat).comp
        (hpar.prod (poly_ekabEff_vars.comp he))
      have hc := poly_ecqFreeVarsSubB.comp (hall.prod (poly_ekabEff_cond.comp he))
      have ha := ComputableInPolyTime.allWith poly_atomEffWFB (hpo.prod hall)
        (poly_ekabEff_add.comp he)
      have hd := ComputableInPolyTime.allWith poly_atomEffWFB (hpo.prod hall)
        (poly_ekabEff_del.comp he)
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc ha) hd
    have hactTest : ComputableInPolyTime
        (fun q : (List PredSym × List ℕ) × EKABAction =>
          ecqFreeVarsSubB q.2.params q.2.pre &&
          q.2.effs.all fun e =>
            let allowed := q.2.params ++ e.vars
            ecqFreeVarsSubB allowed e.cond &&
            e.add.all (atomEffWFB q.1.1 q.1.2 allowed) &&
            e.del.all (atomEffWFB q.1.1 q.1.2 allowed))
        (encPair ePO encEKABAction) encBool := by
      have hpo := ComputableInPolyTime.fst ePO encEKABAction
      have hact := ComputableInPolyTime.snd ePO encEKABAction
      have hpar := poly_ekabAct_params.comp hact
      have hpre := poly_ecqFreeVarsSubB.comp (hpar.prod (poly_ekabAct_pre.comp hact))
      have heffs := ComputableInPolyTime.allWith heffTest (hpo.prod hpar)
        (poly_ekabAct_effs.comp hact)
      exact ComputableInPolyTime.bool_and' hpre heffs
    exact ComputableInPolyTime.allWith hactTest (hpreds.prod hobjs) hacts
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5) h6

/-- Check whether a `HornALCHOIQAxiom` uses only symbols in `(cs, rs, is)`. -/
@[expose]
def hornAxWFB (cs rs is : List ℕ) (ax : HornALCHOIQAxiom) : Bool :=
  let t := axTag ax
  if t == 0 then
    (axConjLhs ax).all (fun c => cs.contains c) &&
    match axConjRhs ax with
    | none => true
    | some d => cs.contains d
  else if t == 1 then
    cs.contains (axArg1 ax) && rs.contains (axArg2 ax) && cs.contains (axArg3 ax)
  else if t == 2 then
    rs.contains (axArg1 ax) && cs.contains (axArg2 ax) && cs.contains (axArg3 ax)
  else if t == 3 then
    cs.contains (axArg1 ax) && rs.contains (axArg2 ax) && cs.contains (axArg3 ax)
  else if t == 4 then
    cs.contains (axArg1 ax) && is.contains (axArg2 ax)
  else if t == 5 then
    rs.contains (axArg1 ax) && rs.contains (axArg2 ax)
  else
    is.contains (axArg1 ax) && cs.contains (axArg2 ax)

private lemma hornAxWFB_iff (cs rs is : List ℕ) (ax : HornALCHOIQAxiom) :
    hornAxWFB cs rs is ax = true ↔
      match ax with
      | .conj lhs (some d) => (∀ c ∈ lhs, c ∈ cs) ∧ d ∈ cs
      | .conj lhs none => ∀ c ∈ lhs, c ∈ cs
      | .exR c r d => c ∈ cs ∧ r ∈ rs ∧ d ∈ cs
      | .exL r c d => r ∈ rs ∧ c ∈ cs ∧ d ∈ cs
      | .func c r d => c ∈ cs ∧ r ∈ rs ∧ d ∈ cs
      | .nomR c a => c ∈ cs ∧ a ∈ is
      | .roleSub r s => r ∈ rs ∧ s ∈ rs
      | .nomL a c => a ∈ is ∧ c ∈ cs := by
  cases ax with
  | conj lhs rhs =>
    cases rhs <;> simp [hornAxWFB, axTag_eq1, axConjLhs_eq1, axConjRhs_eq1]
  | exR c r d | exL r c d | func c r d | nomR c a | roleSub r s | nomL a c =>
    simp [hornAxWFB, axTag_eq2, axTag_eq3, axTag_eq4, axTag_eq5, axTag_eq6, axTag_eq7,
      axArg1_eq2, axArg1_eq3, axArg1_eq4, axArg1_eq5, axArg1_eq6, axArg1_eq7,
      axArg2_eq2, axArg2_eq3, axArg2_eq4, axArg2_eq5, axArg2_eq6, axArg2_eq7,
      axArg3_eq1, axArg3_eq2, axArg3_eq3, and_assoc]

/-- Computable syntactic well-formedness checker for a `HornSROIQTBox` with regularity search
budget `P`. -/
@[expose]
def sroiqTBoxWFB (T : HornSROIQTBox) (P : ℕ) : Bool :=
  listNodupB T.base.concepts &&
  listNodupB T.base.roles &&
  T.base.roles.all (fun r => T.base.roles.contains (invRole r)) &&
  T.base.axioms.all (hornAxWFB T.base.concepts T.base.roles T.base.inds) &&
  T.roleChains.all (fun c =>
    T.base.roles.contains c.1 && T.base.roles.contains c.2.1 && T.base.roles.contains c.2.2) &&
  (let ns := nonSimpleRolesB T
   T.base.axioms.all fun ax => !(axTag ax == 3) || !ns.contains (axArg2 ax)) &&
  (findRankDirP T P).isSome

theorem sroiqTBoxWFB_sound {T : HornSROIQTBox} {P : ℕ} (h : sroiqTBoxWFB T P = true) :
    T.WellFormed := by
  unfold sroiqTBoxWFB at h
  simp only [Bool.and_eq_true, listNodupB_iff, List.all_eq_true, List.contains_iff_mem,
    hornAxWFB_iff, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hnc, hnr⟩, hinv⟩, hax⟩, hch⟩, hfunc⟩, hregOpt⟩
  have hbase : T.base.WellFormed := ⟨hnc, hnr, hinv, hax⟩
  have hch' : ∀ c ∈ T.roleChains,
      c.1 ∈ T.base.roles ∧ c.2.1 ∈ T.base.roles ∧ c.2.2 ∈ T.base.roles := fun c hc => by
    have := hch c hc; exact ⟨this.1.1, this.1.2, this.2⟩
  have hreg : T.IsRegular := by
    cases hfr : findRankDirP T P with
    | none => simp [hfr] at hregOpt
    | some vals =>
      obtain ⟨_, _, hchk⟩ := findRankDirP_sound hfr
      obtain ⟨hsub, hchR⟩ := (checkRankDir_iff T).mp hchk
      exact ⟨rankFromVals T.evenRoles vals, dirFromVals T.evenRoles vals,
        rankFromVals_inv _ _, dirFromVals_inv _ _, hsub, hchR⟩
  refine ⟨hbase, hch', hreg, fun c r d hmem hns => ?_⟩
  have hfr := hfunc (.func c r d) hmem
  rcases hfr with hne | hnot
  · exact absurd rfl hne
  · have hsubR : ∀ r₁ s₁, .roleSub r₁ s₁ ∈ T.base.axioms →
        r₁ ∈ T.base.roles ∧ s₁ ∈ T.base.roles := fun r₁ s₁ hm => hax (.roleSub r₁ s₁) hm
    exact (Bool.eq_false_iff.mp hnot)
      (List.contains_iff_mem.mpr ((mem_nonSimpleRolesB_iff hinv hsubR hch' r).mpr hns))

theorem sroiqTBoxWFB_complete {T : HornSROIQTBox} {P : ℕ} (hwf : T.WellFormed)
    (hP : (2 * (T.evenRoles.length + 1)) ^ T.evenRoles.length ≤ P) :
    sroiqTBoxWFB T P = true := by
  obtain ⟨⟨hnc, hnr, hinv, hax⟩, hch, hreg, hfunc⟩ := hwf
  have hsubR : ∀ r s, .roleSub r s ∈ T.base.axioms → r ∈ T.base.roles ∧ s ∈ T.base.roles :=
    fun r s hm => hax (.roleSub r s) hm
  obtain ⟨vals, hfr⟩ := findRankDirP_complete hnr hinv hsubR hch hP hreg
  unfold sroiqTBoxWFB
  simp only [Bool.and_eq_true, listNodupB_iff, List.all_eq_true, List.contains_iff_mem,
    hornAxWFB_iff, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    hfr, Option.isSome_some, and_true]
  refine ⟨⟨⟨⟨⟨hnc, hnr⟩, hinv⟩, hax⟩, fun c hc => ⟨⟨(hch c hc).1, (hch c hc).2.1⟩, (hch c hc).2.2⟩⟩,
    fun ax hmem => ?_⟩
  cases ax with
  | func c r d =>
    right
    rw [Bool.eq_false_iff]
    intro hnsB
    exact hfunc c r d hmem
      ((mem_nonSimpleRolesB_iff hinv hsubR hch r).mp (List.contains_iff_mem.mp hnsB))
  | conj _ _ | exR _ _ _ | exL _ _ _ | nomR _ _ | roleSub _ _ | nomL _ _ =>
    left; simp [axTag_eq1, axTag_eq2, axTag_eq3, axTag_eq5, axTag_eq6, axTag_eq7]

private theorem poly_hornAxWFB :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List ℕ) × HornALCHOIQAxiom =>
        hornAxWFB p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))
        encHornALCHOIQAxiom)
      encBool := by
  unfold hornAxWFB
  let eCR := encPair (encList encNat) (encList encNat)
  let eCRI := encPair eCR (encList encNat)
  let eIn := encPair eCRI encHornALCHOIQAxiom
  have hcri := ComputableInPolyTime.fst eCRI encHornALCHOIQAxiom
  have hax := ComputableInPolyTime.snd eCRI encHornALCHOIQAxiom
  have hcs := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst eCR (encList encNat)).comp hcri)
  have hrs := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst eCR (encList encNat)).comp hcri)
  have his := (ComputableInPolyTime.snd eCR (encList encNat)).comp hcri
  have ht := poly_axTag.comp hax
  have ha1 := poly_axArg1.comp hax
  have ha2 := poly_axArg2.comp hax
  have ha3 := poly_axArg3.comp hax
  have hbr0 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List ℕ) × HornALCHOIQAxiom =>
        (axConjLhs p.2).all (fun c => p.1.1.1.contains c) &&
        match axConjRhs p.2 with | none => true | some d => p.1.1.1.contains d)
      eIn encBool := by
    have hlhs := ComputableInPolyTime.allWith
      (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.snd (encList encNat) encNat))
      hcs (poly_axConjLhs.comp hax)
    have hrhsOpt := poly_axConjRhs.comp hax
    have hrhs := ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hrhsOpt)
      (poly_list_contains hcs
        (ComputableInPolyTime.optionGetDWithInput hrhsOpt (ComputableInPolyTime.const 0)))
      (ComputableInPolyTime.const true)
    exact (ComputableInPolyTime.bool_and' hlhs hrhs).of_enc_eq fun p => by
      congr 1; dsimp only [Function.comp_apply]
      have hopt : ∀ o : Option ℕ,
          (match o with | none => true | some d => p.1.1.1.contains d) =
          (if o.isSome = true then p.1.1.1.contains (o.getD 0) else true) := fun o => by
        cases o <;> rfl
      rw [hopt]
  have hbr1 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (poly_list_contains hcs ha1) (poly_list_contains hrs ha2))
    (poly_list_contains hcs ha3)
  have hbr2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (poly_list_contains hrs ha1) (poly_list_contains hcs ha2))
    (poly_list_contains hcs ha3)
  have hbr4 := ComputableInPolyTime.bool_and'
    (poly_list_contains hcs ha1) (poly_list_contains his ha2)
  have hbr5 := ComputableInPolyTime.bool_and'
    (poly_list_contains hrs ha1) (poly_list_contains hrs ha2)
  have hbr6 := ComputableInPolyTime.bool_and'
    (poly_list_contains his ha1) (poly_list_contains hcs ha2)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.beq ht (ComputableInPolyTime.const 0)) hbr0
    (ComputableInPolyTime.ite (ComputableInPolyTime.beq ht (ComputableInPolyTime.const 1)) hbr1
      (ComputableInPolyTime.ite (ComputableInPolyTime.beq ht (ComputableInPolyTime.const 2)) hbr2
        (ComputableInPolyTime.ite (ComputableInPolyTime.beq ht (ComputableInPolyTime.const 3)) hbr1
          (ComputableInPolyTime.ite (ComputableInPolyTime.beq ht (ComputableInPolyTime.const 4))
            hbr4
            (ComputableInPolyTime.ite (ComputableInPolyTime.beq ht (ComputableInPolyTime.const 5))
              hbr5 hbr6)))))

theorem poly_sroiqTBoxWFB :
    ComputableInPolyTime (fun p : HornSROIQTBox × ℕ => sroiqTBoxWFB p.1 p.2)
      (encPair encHornSROIQTBox encUnary) encBool := by
  unfold sroiqTBoxWFB
  have hT := ComputableInPolyTime.fst encHornSROIQTBox encUnary
  have hbase := poly_sroiq_base.comp hT
  have hcs := poly_alchoiq_concepts.comp hbase
  have hrs := poly_alchoiq_roles.comp hbase
  have his := poly_alchoiq_inds.comp hbase
  have haxs := poly_alchoiq_axioms.comp hbase
  have hchs := poly_sroiq_roleChains.comp hT
  have h1 := poly_listNodupB.comp hcs
  have h2 := poly_listNodupB.comp hrs
  have h3 := ComputableInPolyTime.allWith
    (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encNat)
      (poly_invRole.comp (ComputableInPolyTime.snd (encList encNat) encNat)))
    hrs hrs
  have h4 := ComputableInPolyTime.allWith poly_hornAxWFB ((hcs.prod hrs).prod his) haxs
  have h5 := ComputableInPolyTime.allWith
    (by
      let eC := encPair encNat (encPair encNat encNat)
      have hr := ComputableInPolyTime.fst (encList encNat) eC
      have hc := ComputableInPolyTime.snd (encList encNat) eC
      have hc1 := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hc
      have hc2 := (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hc)
      have hc3 := (ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hc)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (poly_list_contains hr hc1) (poly_list_contains hr hc2))
        (poly_list_contains hr hc3))
    hrs hchs
  have h6 := ComputableInPolyTime.allWith
    (by
      have hns := ComputableInPolyTime.fst (encList encNat) encHornALCHOIQAxiom
      have hax := ComputableInPolyTime.snd (encList encNat) encHornALCHOIQAxiom
      exact ComputableInPolyTime.bool_or'
        (poly_bool_not' (ComputableInPolyTime.beq (poly_axTag.comp hax)
          (ComputableInPolyTime.const 3)))
        (poly_bool_not' (poly_list_contains hns (poly_axArg2.comp hax))))
    (poly_nonSimpleRolesB.comp hT) haxs
  have h7 := ComputableInPolyTime.optionIsSome poly_findRankDirP
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5) h6)
    h7

/-! ### Active Domain `taskOList` and Fresh Concept Base `taskFreshBase` -/

/-- Constants occurring in a `CQAtom`. -/
@[expose]
def cqAtomConsts (a : CQAtom) : List ℕ :=
  let t1 := cqAtomTerm1 a
  let l1 := if termIsConst t1 then [termPayload t1] else []
  if cqAtomTag a == 3 then
    let t2 := cqAtomTerm2 a
    l1 ++ (if termIsConst t2 then [termPayload t2] else [])
  else l1

private lemma mem_cqAtomConsts_iff (a : CQAtom) (c : ℕ) :
    c ∈ cqAtomConsts a ↔ c ∈ a.consts := by
  cases a with
  | top t | bot t | concept _ t =>
    cases t <;> simp [cqAtomConsts, cqAtomTag_eq1, cqAtomTag_eq2, cqAtomTag_eq3,
      cqAtomTerm1_eq1, cqAtomTerm1_eq2, cqAtomTerm1_eq3, termIsConst_eq1,
      termIsConst_eq2, termPayload_eq2,
      CQAtom.consts_eq1, CQAtom.consts_eq2, CQAtom.consts_eq3, Term.consts_eq1,
        Term.consts_eq2]
  | role _ t₁ t₂ =>
    cases t₁ <;> cases t₂ <;> simp [cqAtomConsts, cqAtomTag_eq4, cqAtomTerm1_eq4, cqAtomTerm2_eq4,
      termIsConst_eq1, termIsConst_eq2, termPayload_eq2,
        CQAtom.consts_eq4, Term.consts_eq1, Term.consts_eq2]

/-- Concept ID occurring in a `CQAtom` (singleton for `.concept`, empty otherwise). -/
@[expose]
def cqAtomConceptIds (a : CQAtom) : List ℕ :=
  if cqAtomTag a == 2 then [cqAtomPred a] else []

/-- All UCQs occurring across preconditions and effect conditions of an `EKABTask`. -/
@[expose]
def taskUCQs (task : EKABTask) : List UCQ :=
  task.domain.actions.flatMap fun act =>
    ecqExtractUCQsB act.pre ++ act.effs.flatMap fun e => ecqExtractUCQsB e.cond

/-- Combined duplicate-free active object list covering `0`, `task.objs`, `task.init.adom`,
`T.base.inds`, and all UCQ constants in `task`. -/
@[expose]
def taskOList (task : EKABTask) (T : HornSROIQTBox) : List ℕ :=
  dedupList (0 :: task.objs ++ task.init.flatMap GroundAtom.args ++ T.base.inds ++
    (taskUCQs task).flatMap fun uq => uq.flatMap fun cq => cq.atoms.flatMap cqAtomConsts)

/-- Strict upper bound on all concept IDs in `T.base.concepts`, `task.init`, all effect `add`
atoms, and all UCQs in `task`. -/
@[expose]
def taskFreshBase (task : EKABTask) (T : HornSROIQTBox) : ℕ :=
  1 + (T.base.concepts ++
    (task.init.flatMap fun a => if a.pred.arity == 1 then [a.pred.id] else []) ++
    (task.domain.actions.flatMap fun act =>
      act.effs.flatMap fun e =>
        e.add.flatMap fun at_ => if at_.pred.arity == 1 then [at_.pred.id] else []) ++
    ((taskUCQs task).flatMap fun uq =>
      uq.flatMap fun cq => cq.atoms.flatMap cqAtomConceptIds)).sum

theorem taskOList_nodup (task : EKABTask) (T : HornSROIQTBox) : (taskOList task T).Nodup :=
  (nodup_dedupList _ : (taskOList task T).Nodup)

theorem zero_mem_taskOList (task : EKABTask) (T : HornSROIQTBox) :
    0 ∈ (taskOList task T).toFinset :=
  (by simp [taskOList, mem_dedupList] : 0 ∈ (taskOList task T).toFinset)

theorem objs_sub_taskOList (task : EKABTask) (T : HornSROIQTBox) :
    task.objs.toFinset ⊆ (taskOList task T).toFinset := by
  intro c hc
  rw [List.mem_toFinset] at hc ⊢
  exact (by simp [taskOList, mem_dedupList, hc] : c ∈ taskOList task T)

theorem init_adom_sub_taskOList (task : EKABTask) (T : HornSROIQTBox) :
    task.init.adom ⊆ (taskOList task T).toFinset := by
  intro c hc
  obtain ⟨a, ha, hca⟩ := (mem_adom_iff task.init c).mp hc
  rw [List.mem_toFinset]
  simp only [taskOList, mem_dedupList, List.mem_append, List.mem_cons, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inr ⟨a, ha, hca⟩))

theorem nominals_sub_taskOList (task : EKABTask) {T : HornSROIQTBox} (hbf : T.base.WellFormed) :
    T.base.nominals ⊆ (taskOList task T).toFinset := by
  intro a ha
  have hsub : T.base.nominals ⊆ T.base.inds.toFinset := by
    dsimp only [HornALCHOIQTBox.nominals_def]
    have hax := hbf.2.2.2
    generalize T.base.axioms = axs at hax
    induction axs with
    | nil => simp
    | cons ax tl ih =>
      simp only [List.foldr_cons]
      have h1 := hax ax List.mem_cons_self
      have htl := ih (fun x hx => hax x (List.mem_cons_of_mem _ hx))
      cases ax with
      | nomR c a' =>
        exact Finset.insert_subset (List.mem_toFinset.mpr h1.2) htl
      | nomL a' c =>
        exact Finset.insert_subset (List.mem_toFinset.mpr h1.1) htl
      | conj _ _ | exR _ _ _ | exL _ _ _ | func _ _ _ | roleSub _ _ => exact htl
  have haI := List.mem_toFinset.mp (hsub ha)
  rw [List.mem_toFinset]
  exact (by simp [taskOList, mem_dedupList, haI] : a ∈ taskOList task T)

theorem ucq_consts_sub_taskOList (task : EKABTask) (T : HornSROIQTBox) {uq : UCQ}
    (huq : uq ∈ taskUCQs task) {cq : CQ} (hcq : cq ∈ uq) {a : CQAtom} (ha : a ∈ cq.atoms) :
    a.consts ⊆ (taskOList task T).toFinset := by
  intro c hc
  rw [List.mem_toFinset]
  simp only [taskOList, mem_dedupList, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨uq, huq, cq, hcq, a, ha, (mem_cqAtomConsts_iff a c).mpr hc⟩

private lemma lt_one_add_sum_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x < 1 + l.sum := by
  have hle : x ≤ l.sum := List.le_sum_of_mem hx
  omega

theorem concepts_lt_taskFreshBase (task : EKABTask) (T : HornSROIQTBox)
    {c : ℕ} (hc : c ∈ T.base.concepts) : c < taskFreshBase task T :=
  (lt_one_add_sum_of_mem (by simp [hc]) : c < taskFreshBase task T)

theorem init_lt_taskFreshBase (task : EKABTask) (T : HornSROIQTBox)
    {a : GroundAtom} (ha : a ∈ task.init) (har : a.pred.arity = 1) :
    a.pred.id < taskFreshBase task T := by
  have hmem : a.pred.id ∈
      (task.init.flatMap fun a => if a.pred.arity == 1 then [a.pred.id] else []) :=
    List.mem_flatMap.mpr ⟨a, ha, by simp [har]⟩
  exact lt_one_add_sum_of_mem (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hmem)))

theorem effAdd_lt_taskFreshBase (task : EKABTask) (T : HornSROIQTBox)
    {act : EKABAction} (hact : act ∈ task.domain.actions) {e : EKABEffect} (he : e ∈ act.effs)
    {at_ : Atom} (hat : at_ ∈ e.add) (har : at_.pred.arity = 1) :
    at_.pred.id < taskFreshBase task T := by
  have hmem : at_.pred.id ∈ (task.domain.actions.flatMap fun act =>
      act.effs.flatMap fun e =>
        e.add.flatMap fun at_ => if at_.pred.arity == 1 then [at_.pred.id] else []) :=
    List.mem_flatMap.mpr ⟨act, hact, List.mem_flatMap.mpr ⟨e, he,
      List.mem_flatMap.mpr ⟨at_, hat, by simp [har]⟩⟩⟩
  exact lt_one_add_sum_of_mem (by simp only [List.mem_append]; exact Or.inl (Or.inr hmem))

theorem ucq_concept_lt_taskFreshBase (task : EKABTask) (T : HornSROIQTBox)
    {uq : UCQ} (huq : uq ∈ taskUCQs task) {cq : CQ} (hcq : cq ∈ uq) {a : CQAtom}
    (ha : a ∈ cq.atoms) :
    match a with | .concept c _ => c < taskFreshBase task T | _ => True := by
  cases a with
  | top _ | bot _ | role _ _ _ => trivial
  | concept c t =>
    have hmem : c ∈ ((taskUCQs task).flatMap fun uq =>
        uq.flatMap fun cq => cq.atoms.flatMap cqAtomConceptIds) :=
      List.mem_flatMap.mpr ⟨uq, huq, List.mem_flatMap.mpr ⟨cq, hcq,
        List.mem_flatMap.mpr ⟨.concept c t, ha, by
          simp [cqAtomConceptIds, cqAtomTag_eq3, cqAtomPred_eq3]⟩⟩⟩
    exact lt_one_add_sum_of_mem (by simp [hmem])

private theorem poly_cqAtomConsts :
    ComputableInPolyTime cqAtomConsts encCQAtom (encList encNat) := by
  unfold cqAtomConsts
  have ht1 := poly_cqAtomTerm1
  have ht2 := poly_cqAtomTerm2
  have hl1 := ComputableInPolyTime.ite (poly_termIsConst.comp ht1)
    ((ComputableInPolyTime.cons encNat).comp
      ((poly_termPayload.comp ht1).prod (ComputableInPolyTime.const (encOut := encList encNat) [])))
    (ComputableInPolyTime.const (encOut := encList encNat) [])
  have hl2 := ComputableInPolyTime.ite (poly_termIsConst.comp ht2)
    ((ComputableInPolyTime.cons encNat).comp
      ((poly_termPayload.comp ht2).prod (ComputableInPolyTime.const (encOut := encList encNat) [])))
    (ComputableInPolyTime.const (encOut := encList encNat) [])
  exact ComputableInPolyTime.ite
    (ComputableInPolyTime.beq poly_cqAtomTag (ComputableInPolyTime.const 3))
    ((ComputableInPolyTime.listAppend encNat).comp (hl1.prod hl2)) hl1

private theorem poly_cqAtomConceptIds :
    ComputableInPolyTime cqAtomConceptIds encCQAtom (encList encNat) :=
  ComputableInPolyTime.ite
    (ComputableInPolyTime.beq poly_cqAtomTag (ComputableInPolyTime.const 2))
    ((ComputableInPolyTime.cons encNat).comp
      (poly_cqAtomPred.prod (ComputableInPolyTime.const (encOut := encList encNat) [])))
    (ComputableInPolyTime.const (encOut := encList encNat) [])

theorem poly_taskUCQs : ComputableInPolyTime taskUCQs encEKABTask (encList encUCQ) := by
  unfold taskUCQs
  have hact : ComputableInPolyTime
      (fun act : EKABAction =>
        ecqExtractUCQsB act.pre ++ act.effs.flatMap fun e => ecqExtractUCQsB e.cond)
      encEKABAction (encList encUCQ) :=
    (ComputableInPolyTime.listAppend encUCQ).comp
      ((poly_ecqExtractUCQsB.comp poly_ekabAct_pre).prod
        (ComputableInPolyTime.flatMapWith
          (poly_ecqExtractUCQsB.comp (poly_ekabEff_cond.comp
            (ComputableInPolyTime.snd encEKABAction encEKABEffect)))
          ComputableInPolyTime.id' poly_ekabAct_effs))
  exact ComputableInPolyTime.flatMapWith (hact.comp (ComputableInPolyTime.snd encEKABTask _))
    ComputableInPolyTime.id' (poly_ekabDom_actions.comp poly_ekabTask_domain)

theorem poly_taskOList :
    ComputableInPolyTime (fun p : EKABTask × HornSROIQTBox => taskOList p.1 p.2)
      (encPair encEKABTask encHornSROIQTBox) (encList encNat) := by
  unfold taskOList
  let eIn := encPair encEKABTask encHornSROIQTBox
  have htask := ComputableInPolyTime.fst encEKABTask encHornSROIQTBox
  have hT := ComputableInPolyTime.snd encEKABTask encHornSROIQTBox
  have h0objs := (ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.const 0).prod (poly_ekabTask_objs.comp htask))
  have hinitArgs := ComputableInPolyTime.flatMapWith
    (poly_groundAtom_args.comp (ComputableInPolyTime.snd eIn encGroundAtom))
    ComputableInPolyTime.id' (poly_ekabTask_init.comp htask)
  have hinds := poly_alchoiq_inds.comp (poly_sroiq_base.comp hT)
  have hcqConsts : ComputableInPolyTime
      (fun cq : CQ => cq.atoms.flatMap cqAtomConsts) encCQ (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (poly_cqAtomConsts.comp (ComputableInPolyTime.snd encCQ encCQAtom))
      ComputableInPolyTime.id' poly_cq_atoms
  have huqConsts : ComputableInPolyTime
      (fun uq : UCQ => uq.flatMap fun cq => cq.atoms.flatMap cqAtomConsts)
      encUCQ (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (hcqConsts.comp (ComputableInPolyTime.snd encUCQ encCQ))
      ComputableInPolyTime.id' ComputableInPolyTime.id'
  have hucqC := ComputableInPolyTime.flatMapWith
    (huqConsts.comp (ComputableInPolyTime.snd eIn encUCQ))
    ComputableInPolyTime.id' (poly_taskUCQs.comp htask)
  have happ := (ComputableInPolyTime.listAppend encNat).comp
    (((ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (h0objs.prod hinitArgs)).prod hinds)).prod
      hucqC)
  exact poly_dedupList_nat.comp happ

theorem poly_taskFreshBase :
    ComputableInPolyTime (fun p : EKABTask × HornSROIQTBox => taskFreshBase p.1 p.2)
      (encPair encEKABTask encHornSROIQTBox) encNat := by
  unfold taskFreshBase
  let eIn := encPair encEKABTask encHornSROIQTBox
  have htask := ComputableInPolyTime.fst encEKABTask encHornSROIQTBox
  have hT := ComputableInPolyTime.snd encEKABTask encHornSROIQTBox
  have hcs := poly_alchoiq_concepts.comp (poly_sroiq_base.comp hT)
  have hinitC := ComputableInPolyTime.flatMapWith
    (by
      have ha := ComputableInPolyTime.snd eIn encGroundAtom
      have hp := poly_groundAtom_pred.comp ha
      exact ComputableInPolyTime.ite
        (ComputableInPolyTime.beq (poly_predSym_arity.comp hp) (ComputableInPolyTime.const 1))
        ((ComputableInPolyTime.cons encNat).comp
          ((poly_predSym_id.comp hp).prod
            (ComputableInPolyTime.const (encOut := encList encNat) [])))
        (ComputableInPolyTime.const (encOut := encList encNat) []))
    ComputableInPolyTime.id' (poly_ekabTask_init.comp htask)
  have haddAtom : ComputableInPolyTime
      (fun at_ : Atom => if at_.pred.arity == 1 then [at_.pred.id] else [])
      encAtom (encList encNat) :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (poly_predSym_arity.comp poly_atom_pred)
        (ComputableInPolyTime.const 1))
      ((ComputableInPolyTime.cons encNat).comp
        ((poly_predSym_id.comp poly_atom_pred).prod
          (ComputableInPolyTime.const (encOut := encList encNat) [])))
      (ComputableInPolyTime.const (encOut := encList encNat) [])
  have heffAdd : ComputableInPolyTime
      (fun e : EKABEffect =>
        e.add.flatMap fun at_ => if at_.pred.arity == 1 then [at_.pred.id] else [])
      encEKABEffect (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (haddAtom.comp (ComputableInPolyTime.snd encEKABEffect encAtom))
      ComputableInPolyTime.id' poly_ekabEff_add
  have hactAdd : ComputableInPolyTime
      (fun act : EKABAction => act.effs.flatMap fun e =>
        e.add.flatMap fun at_ => if at_.pred.arity == 1 then [at_.pred.id] else [])
      encEKABAction (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (heffAdd.comp (ComputableInPolyTime.snd encEKABAction encEKABEffect))
      ComputableInPolyTime.id' poly_ekabAct_effs
  have hallAdd := ComputableInPolyTime.flatMapWith
    (hactAdd.comp (ComputableInPolyTime.snd eIn encEKABAction))
    ComputableInPolyTime.id' (poly_ekabDom_actions.comp (poly_ekabTask_domain.comp htask))
  have hcqC : ComputableInPolyTime
      (fun cq : CQ => cq.atoms.flatMap cqAtomConceptIds) encCQ (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (poly_cqAtomConceptIds.comp (ComputableInPolyTime.snd encCQ encCQAtom))
      ComputableInPolyTime.id' poly_cq_atoms
  have huqC : ComputableInPolyTime
      (fun uq : UCQ => uq.flatMap fun cq => cq.atoms.flatMap cqAtomConceptIds)
      encUCQ (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (hcqC.comp (ComputableInPolyTime.snd encUCQ encCQ))
      ComputableInPolyTime.id' ComputableInPolyTime.id'
  have hucqC := ComputableInPolyTime.flatMapWith
    (huqC.comp (ComputableInPolyTime.snd eIn encUCQ))
    ComputableInPolyTime.id' (poly_taskUCQs.comp htask)
  have hall := (ComputableInPolyTime.listAppend encNat).comp
    (((ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (hcs.prod hinitC)).prod hallAdd)).prod hucqC)
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.binary_sum.comp hall)

/-! ### One-Step eKAB Action Application `applyEKABStepB` -/

/-- Evaluate all ground atoms added by an eKAB effect `e` under `baseEnv`. -/
@[expose]
def evalEKABEffAdds (p : (((List ℕ × EvalCQCtx) × ℕ) × List (ℕ × ℕ)) × EKABEffect) : State :=
  let D := p.1.1.1.1
  let ctx := p.1.1.1.2
  let P := p.1.1.2
  let baseEnv := p.1.2
  let e := p.2
  let vs := dedupList e.vars
  let cnt := min P (powCapped P D.length vs.length)
  (List.range cnt).flatMap fun idx =>
    let env := vs.zip (decodeTuple 0 D vs.length idx) ++ baseEnv
    if evalECQStack D ctx env e.cond P then e.add.map fun at_ => at_.ground (envLookup env) else []

/-- Evaluate all ground atoms deleted by an eKAB effect `e` under `baseEnv`. -/
@[expose]
def evalEKABEffDels (p : (((List ℕ × EvalCQCtx) × ℕ) × List (ℕ × ℕ)) × EKABEffect) : State :=
  let D := p.1.1.1.1
  let ctx := p.1.1.1.2
  let P := p.1.1.2
  let baseEnv := p.1.2
  let e := p.2
  let vs := dedupList e.vars
  let cnt := min P (powCapped P D.length vs.length)
  (List.range cnt).flatMap fun idx =>
    let env := vs.zip (decodeTuple 0 D vs.length idx) ++ baseEnv
    if evalECQStack D ctx env e.cond P then e.del.map fun at_ => at_.ground (envLookup env) else []

/-- Apply a ground eKAB action `(act, args)` to `task.init` using precomputed `EvalCQCtx`. -/
@[expose]
def applyEKABStepB (task : EKABTask) (ctx : EvalCQCtx) (P : ℕ) (act : EKABAction)
    (args : List ℕ) : State :=
  let D := dedupList task.objs
  let baseEnv := act.params.zip args
  let added := act.effs.flatMap fun e => evalEKABEffAdds ((((D, ctx), P), baseEnv), e)
  let deleted := act.effs.flatMap fun e => evalEKABEffDels ((((D, ctx), P), baseEnv), e)
  added ++ task.init.filter fun a => !deleted.contains a

private lemma envLookup_zip_of_nodup' {vs vals : List ℕ} (hnodup : vs.Nodup)
    (hlen : vs.length = vals.length) {σ : ℕ → ℕ}
    (hget : ∀ (j : ℕ) (hj : j < vs.length), vals[j]'(by omega) = σ vs[j])
    {v : ℕ} (hv : v ∈ vs) :
    envLookup (vs.zip vals) v = σ v := by
  induction vs generalizing vals with
  | nil => simp at hv
  | cons u us ih =>
    cases vals with
    | nil => simp at hlen
    | cons a as =>
      rw [List.nodup_cons] at hnodup
      simp only [List.zip_cons_cons, envLookup_cons, Function.update_apply]
      rcases List.mem_cons.mp hv with rfl | hus
      · simp only [↓reduceIte]; exact hget 0 (by simp)
      · have hne : v ≠ u := fun heq => hnodup.1 (heq ▸ hus)
        simp only [hne, ↓reduceIte]
        exact ih hnodup.2 (by simp at hlen; omega)
          (fun j hj => hget (j + 1) (by simp; omega)) hus

private lemma envLookup_append_mem' {env1 env2 : List (ℕ × ℕ)} {v : ℕ}
    (h : ∃ x, (v, x) ∈ env1) : envLookup (env1 ++ env2) v = envLookup env1 v := by
  induction env1 with
  | nil => rcases h with ⟨_, hm⟩; simp at hm
  | cons kv tl ih =>
    rcases kv with ⟨u, a⟩
    simp only [List.cons_append, envLookup_cons, Function.update_apply]
    split_ifs with hkv
    · rfl
    · rcases h with ⟨x, hx⟩
      rcases List.mem_cons.mp hx with heq | htl
      · cases heq; exact absurd rfl hkv
      · exact ih ⟨x, htl⟩

private lemma envLookup_append_not_mem' {env1 env2 : List (ℕ × ℕ)} {v : ℕ}
    (h : ∀ x, (v, x) ∉ env1) : envLookup (env1 ++ env2) v = envLookup env2 v := by
  induction env1 with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨u, a⟩
    simp only [List.cons_append, envLookup_cons, Function.update_apply]
    have hkv : v ≠ u := fun heq => h a (heq ▸ List.mem_cons_self)
    simp only [hkv, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma envLookup_mem_of_range {env : List (ℕ × ℕ)} {O : Finset ℕ}
    (h0 : 0 ∈ O) (hval : ∀ kv ∈ env, kv.2 ∈ O) (v : ℕ) : envLookup env v ∈ O := by
  induction env with
  | nil => exact h0
  | cons kv tl ih =>
    rcases kv with ⟨u, a⟩
    simp only [envLookup_cons, Function.update_apply]
    split_ifs
    · exact hval (u, a) List.mem_cons_self
    · exact ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))

private lemma evalEKABEffAtoms_spec (task : EKABTask) (ctx : EvalCQCtx) (P : ℕ)
    (act : EKABAction) (args : List ℕ) (e : EKABEffect) (he : e ∈ act.effs)
    (getAtoms : EKABEffect → List Atom)
    (hargs : ∀ o ∈ args, o ∈ task.objs.toFinset)
    (hPvars : (dedupList task.objs).length ^ (dedupList e.vars).length ≤ P)
    (heval : ∀ env : List (ℕ × ℕ),
      (∀ kv ∈ env, kv.2 ∈ task.objs.toFinset) →
      (evalECQStack (dedupList task.objs) ctx env e.cond P = true ↔
        e.cond.evalSet task.objs.toFinset { a | a ∈ task.init } task.domain.tbox (envLookup env)))
    (α : GroundAtom) :
    let D := dedupList task.objs
    let vs := dedupList e.vars
    let cnt := min P (powCapped P D.length vs.length)
    (α ∈ (List.range cnt).flatMap fun idx =>
      let env := vs.zip (decodeTuple 0 D vs.length idx) ++ act.params.zip args
      if evalECQStack D ctx env e.cond P then
        (getAtoms e).map fun at_ => at_.ground (envLookup env)
      else []) ↔
    ∃ σ, task.EffectFires { a | a ∈ task.init } ⟨act, args⟩ e σ ∧
      ∃ at_ ∈ getAtoms e, α = at_.ground σ := by
  intro D vs cnt
  have hcnt : cnt = D.length ^ vs.length := by
    dsimp only [cnt]
    rw [powCapped_eq_of_le P D.length vs.length hPvars, Nat.min_eq_right hPvars]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨idx, hidx, hmem⟩
    rw [List.mem_range, hcnt] at hidx
    dsimp only at hmem
    set vals := decodeTuple 0 D vs.length idx
    set env := vs.zip vals ++ act.params.zip args
    split_ifs at hmem with hcond
    · rw [List.mem_map] at hmem
      obtain ⟨at_, hat, rfl⟩ := hmem
      have hvalsMem : ∀ x ∈ vals, x ∈ task.objs.toFinset := by
        intro x hx
        cases hD : D with
        | nil =>
          cases hvs : vs with
          | nil => simp [vals, hvs, decodeTuple_eq1] at hx
          | cons _ _ => simp [hD, hvs] at hidx
        | cons _ _ =>
          have hDne : D ≠ [] := by simp [hD]
          exact List.mem_toFinset.mpr (mem_dedupList.mp (decodeTuple_mem 0 hDne vs.length idx hx))
      have henvMem : ∀ kv ∈ env, kv.2 ∈ task.objs.toFinset := by
        intro kv hkv
        rcases List.mem_append.mp hkv with h1 | h2
        · exact hvalsMem kv.2 (List.of_mem_zip h1).2
        · exact hargs kv.2 (List.of_mem_zip h2).2
      refine ⟨envLookup env, ⟨he, ?_, ?_, ?_⟩, at_, hat, rfl⟩
      · intro v hv
        have hvVs : v ∈ vs := mem_dedupList.mpr hv
        have hlen : vals.length = vs.length := decodeTuple_length 0 D vs.length idx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvVs
        have hmemZip : (vs[i], vals[i]'(by omega)) ∈ vs.zip vals := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [hlen, hi], by simp⟩
        rw [envLookup_append_mem' ⟨vals[i]'(by omega), hmemZip⟩]
        have hzipVal : ∀ (xs ys : List ℕ) (w : ℕ), (∃ x, (w, x) ∈ xs.zip ys) →
            envLookup (xs.zip ys) w ∈ ys := by
          intro xs
          induction xs with
          | nil => intro ys w ⟨_, hx⟩; simp at hx
          | cons u us ih =>
            intro ys w hw
            cases ys with
            | nil => rcases hw with ⟨_, hx⟩; simp at hx
            | cons y ys =>
              simp only [List.zip_cons_cons, envLookup_cons, Function.update_apply]
              split_ifs with hwu
              · exact List.mem_cons_self
              · rcases hw with ⟨x, hx⟩
                rcases List.mem_cons.mp hx with heq | htl
                · cases heq; exact absurd rfl hwu
                · exact List.mem_cons_of_mem _ (ih ys w ⟨x, htl⟩)
        exact hvalsMem _ (hzipVal vs vals vs[i] ⟨vals[i]'(by omega), hmemZip⟩)
      · intro v hv
        have hnotZip : ∀ x, (v, x) ∉ vs.zip vals := fun x hx =>
          hv (mem_dedupList.mp (List.of_mem_zip hx).1)
        rw [envLookup_append_not_mem' hnotZip, envLookup_zip_eq_assignParams act.params args v]
      · exact (heval env henvMem).mp hcond
    · simp at hmem
  · rintro ⟨σ, ⟨_, hσin, hσout, hσcond⟩, at_, hat, rfl⟩
    let vals := vs.map σ
    have hvalsLen : vals.length = vs.length := List.length_map _
    have hvalsMem : ∀ x ∈ vals, x ∈ D := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact mem_dedupList.mpr (List.mem_toFinset.mp (hσin v (mem_dedupList.mp hv)))
    obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D hvalsLen hvalsMem
    refine ⟨idx, by rw [List.mem_range, hcnt]; exact hidx, ?_⟩
    dsimp only
    rw [hdec]
    set env := vs.zip vals ++ act.params.zip args
    have henvEq : envLookup env = σ := by
      funext v
      by_cases hv : v ∈ e.vars
      · have hvVs : v ∈ vs := mem_dedupList.mpr hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvVs
        have hmemZip : (vs[i], vals[i]'(by omega)) ∈ vs.zip vals := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [hvalsLen, hi], by simp⟩
        rw [envLookup_append_mem' ⟨vals[i]'(by omega), hmemZip⟩]
        exact envLookup_zip_of_nodup' (nodup_dedupList e.vars) hvalsLen.symm
          (fun j hj => List.getElem_map σ) (List.getElem_mem hi)
      · have hnotZip : ∀ x, (v, x) ∉ vs.zip vals := fun x hx =>
          hv (mem_dedupList.mp (List.of_mem_zip hx).1)
        rw [envLookup_append_not_mem' hnotZip,
          envLookup_zip_eq_assignParams act.params args v, hσout v hv]
    have henvMem : ∀ kv ∈ env, kv.2 ∈ task.objs.toFinset := by
      intro kv hkv
      rcases List.mem_append.mp hkv with h1 | h2
      · exact List.mem_toFinset.mpr (mem_dedupList.mp (hvalsMem kv.2 (List.of_mem_zip h1).2))
      · exact hargs kv.2 (List.of_mem_zip h2).2
    have hcondTrue : evalECQStack D ctx env e.cond P = true :=
      (heval env henvMem).mpr (by rw [henvEq]; exact hσcond)
    rw [hcondTrue]
    simp only [↓reduceIte, henvEq, List.mem_map]
    exact ⟨at_, hat, rfl⟩

theorem applyEKABStepB_spec (task : EKABTask) (ctx : EvalCQCtx) (P : ℕ)
    (act : EKABAction) (args : List ℕ)
    (hargs : ∀ o ∈ args, o ∈ task.objs.toFinset)
    (hPvars : ∀ e ∈ act.effs, (dedupList task.objs).length ^ (dedupList e.vars).length ≤ P)
    (heval : ∀ e ∈ act.effs, ∀ env : List (ℕ × ℕ),
      (∀ kv ∈ env, kv.2 ∈ task.objs.toFinset) →
      (evalECQStack (dedupList task.objs) ctx env e.cond P = true ↔
        e.cond.evalSet task.objs.toFinset { a | a ∈ task.init } task.domain.tbox (envLookup env)))
    (α : GroundAtom) :
    α ∈ applyEKABStepB task ctx P act args ↔
      α ∈ task.apply { a | a ∈ task.init } ⟨act, args⟩ := by
  dsimp only [applyEKABStepB, EKABTask.apply_def]
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
    Bool.eq_false_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨e, he, hadd⟩ | ⟨hinit, hnotdel⟩)
    · left
      obtain ⟨σ, hf, at_, hat, rfl⟩ :=
        (evalEKABEffAtoms_spec task ctx P act args e he EKABEffect.add
          hargs (hPvars e he) (heval e he) α).mp hadd
      exact ⟨e, σ, hf, at_, hat, rfl⟩
    · right
      refine ⟨hinit, fun e σ hf at_ hat heq =>
        hnotdel (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨e, hf.1, ?_⟩))⟩
      exact (evalEKABEffAtoms_spec task ctx P act args e hf.1 EKABEffect.del
        hargs (hPvars e hf.1) (heval e hf.1) α).mpr ⟨σ, hf, at_, hat, heq⟩
  · rintro (⟨e, σ, hf, at_, hat, rfl⟩ | ⟨hinit, hnotdel⟩)
    · left
      exact ⟨e, hf.1, (evalEKABEffAtoms_spec task ctx P act args e hf.1 EKABEffect.add
        hargs (hPvars e hf.1) (heval e hf.1) _).mpr ⟨σ, hf, at_, hat, rfl⟩⟩
    · right
      refine ⟨hinit, fun hdelMem => ?_⟩
      obtain ⟨e, he, hdel⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hdelMem)
      obtain ⟨σ, hf, at_, hat, heq⟩ :=
        (evalEKABEffAtoms_spec task ctx P act args e he EKABEffect.del
          hargs (hPvars e he) (heval e he) α).mp hdel
      exact hnotdel e σ hf at_ hat heq

theorem applyEKABStepB_adom_sub (task : EKABTask) (T : HornSROIQTBox) (ctx : EvalCQCtx) (P : ℕ)
    (act : EKABAction) (args : List ℕ) (hwf : task.WellFormed) (hact : act ∈ task.domain.actions)
    (hargs : ∀ o ∈ args, o ∈ task.objs.toFinset) :
    (applyEKABStepB task ctx P act args).adom ⊆ (taskOList task T).toFinset := by
  intro c hc
  obtain ⟨α, hα, hcα⟩ := (mem_adom_iff (applyEKABStepB task ctx P act args) c).mp hc
  unfold applyEKABStepB at hα
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap] at hα
  rcases hα with ⟨e, he, hadd⟩ | ⟨hinit, _⟩
  · unfold evalEKABEffAdds at hadd
    rw [List.mem_flatMap] at hadd
    obtain ⟨idx, hidx, hmem⟩ := hadd
    dsimp only at hmem
    split_ifs at hmem with hcond
    · rw [List.mem_map] at hmem
      obtain ⟨at_, hat, rfl⟩ := hmem
      simp only [Atom.ground_def, List.mem_map] at hcα
      obtain ⟨t, ht, rfl⟩ := hcα
      have hatWf := (hwf.2.2.2.2.2.2 act hact).2 e he
      cases t with
      | const c' =>
        exact objs_sub_taskOList task T
          ((hatWf.2.1 at_ hat).2.2.1 ((Atom.mem_consts_iff at_ c').mpr ht))
      | var v =>
        set D := dedupList task.objs
        set vs := dedupList e.vars
        have hvalsMem : ∀ x ∈ decodeTuple 0 D vs.length idx, x ∈ (taskOList task T).toFinset := by
          intro x hx
          cases hD : D with
          | nil =>
            cases hvs : vs with
            | nil => simp [hvs, decodeTuple_eq1] at hx
            | cons _ _ =>
              rw [List.mem_range] at hidx
              dsimp only at hidx
              have h0 : powCapped P D.length vs.length = 0 := by
                have hle : D.length ^ vs.length ≤ P := by simp [hD, hvs]
                rw [powCapped_eq_of_le P D.length vs.length hle]; simp [hD, hvs]
              omega
          | cons _ _ =>
            have hDne : D ≠ [] := by simp [hD]
            exact objs_sub_taskOList task T
              (List.mem_toFinset.mpr (mem_dedupList.mp (decodeTuple_mem 0 hDne vs.length idx hx)))
        refine envLookup_mem_of_range (zero_mem_taskOList task T) (fun kv hkv => ?_) v
        rcases List.mem_append.mp hkv with h1 | h2
        · exact hvalsMem kv.2 (List.of_mem_zip h1).2
        · exact objs_sub_taskOList task T (hargs kv.2 (List.of_mem_zip h2).2)
    · simp at hmem
  · exact init_adom_sub_taskOList task T (mem_adom_of_mem_state hinit hcα)

theorem applyEKABStepB_fresh (task : EKABTask) (T : HornSROIQTBox) (ctx : EvalCQCtx) (P : ℕ)
    (act : EKABAction) (args : List ℕ) (hact : act ∈ task.domain.actions) :
    ∀ a ∈ applyEKABStepB task ctx P act args,
      a.pred.arity = 1 → a.pred.id < taskFreshBase task T := by
  intro a ha har
  unfold applyEKABStepB at ha
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap] at ha
  rcases ha with ⟨e, he, hadd⟩ | ⟨hinit, _⟩
  · unfold evalEKABEffAdds at hadd
    rw [List.mem_flatMap] at hadd
    obtain ⟨idx, _, hmem⟩ := hadd
    dsimp only at hmem
    split_ifs at hmem with hcond
    · rw [List.mem_map] at hmem
      obtain ⟨at_, hat, rfl⟩ := hmem
      exact effAdd_lt_taskFreshBase task T hact he hat har
    · simp at hmem
  · exact init_lt_taskFreshBase task T hinit har

private theorem poly_evalEKABEffAtoms (getAtoms : EKABEffect → List Atom)
    (hget : ComputableInPolyTime getAtoms encEKABEffect (encList encAtom)) :
    ComputableInPolyTime
      (fun p : (((List ℕ × EvalCQCtx) × ℕ) × List (ℕ × ℕ)) × EKABEffect =>
        let D := p.1.1.1.1
        let ctx := p.1.1.1.2
        let P := p.1.1.2
        let baseEnv := p.1.2
        let e := p.2
        let vs := dedupList e.vars
        let cnt := min P (powCapped P D.length vs.length)
        (List.range cnt).flatMap fun idx =>
          let env := vs.zip (decodeTuple 0 D vs.length idx) ++ baseEnv
          if evalECQStack D ctx env e.cond P then
            (getAtoms e).map fun at_ => at_.ground (envLookup env)
          else [])
      (encPair (encPair (encPair (encPair (encList encNat) encEvalCQCtx) encUnary)
        (encList (encPair encNat encNat))) encEKABEffect)
      encState := by
  let eDC := encPair (encList encNat) encEvalCQCtx
  let eDCP := encPair eDC encUnary
  let eEnv := encList (encPair encNat encNat)
  let eCtx := encPair eDCP eEnv
  let eIn := encPair eCtx encEKABEffect
  have hctx := ComputableInPolyTime.fst eCtx encEKABEffect
  have he := ComputableInPolyTime.snd eCtx encEKABEffect
  have hDC := (ComputableInPolyTime.fst eDC encUnary).comp
    ((ComputableInPolyTime.fst eDCP eEnv).comp hctx)
  have hD := (ComputableInPolyTime.fst (encList encNat) encEvalCQCtx).comp hDC
  have hP := (ComputableInPolyTime.snd eDC encUnary).comp
    ((ComputableInPolyTime.fst eDCP eEnv).comp hctx)
  have hvs := poly_dedupList_nat.comp (poly_ekabEff_vars.comp he)
  have hcnt := ComputableInPolyTime.unary_min' hP
    (computableInPolyTime_powCapped.comp
      ((hP.prod ((ComputableInPolyTime.length_list encNat).comp hD)).prod
        ((ComputableInPolyTime.length_list encNat).comp hvs)))
  have hbody : ComputableInPolyTime
      (fun q : ((((List ℕ × EvalCQCtx) × ℕ) × List (ℕ × ℕ)) × EKABEffect) × ℕ =>
        let D := q.1.1.1.1.1
        let ctx := q.1.1.1.1.2
        let P := q.1.1.1.2
        let baseEnv := q.1.1.2
        let e := q.1.2
        let vs := dedupList e.vars
        let env := vs.zip (decodeTuple 0 D vs.length q.2) ++ baseEnv
        if evalECQStack D ctx env e.cond P then
          (getAtoms e).map fun at_ => at_.ground (envLookup env)
        else [])
      (encPair eIn encUnary) encState := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hidx := ComputableInPolyTime.snd eIn encUnary
    have hDC' := hDC.comp hq1
    have hD' := hD.comp hq1
    have hP' := hP.comp hq1
    have hbase' := ((ComputableInPolyTime.snd eDCP eEnv).comp hctx).comp hq1
    have he' := he.comp hq1
    have hvs' := hvs.comp hq1
    have hvals := (computableInPolyTime_decodeTuple (encA := encNat) 0).comp
      ((hD'.prod ((ComputableInPolyTime.length_list encNat).comp hvs')).prod hidx)
    have henv := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (((ComputableInPolyTime.zip encNat encNat).comp (hvs'.prod hvals)).prod hbase')
    have hcond := poly_evalECQStack.comp
      ((hDC'.prod (henv.prod (poly_ekabEff_cond.comp he'))).prod hP')
    have hmap := ComputableInPolyTime.mapWith
      (f := fun z : List (ℕ × ℕ) × Atom => z.2.ground (envLookup z.1))
      poly_atom_ground_env henv (hget.comp he')
    exact ComputableInPolyTime.ite hcond hmap (ComputableInPolyTime.const (encOut := encState) [])
  exact ComputableInPolyTime.flatMapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hcnt)

theorem poly_applyEKABStepB :
    ComputableInPolyTime
      (fun q : (((EKABTask × EvalCQCtx) × ℕ) × EKABAction) × List ℕ =>
        applyEKABStepB q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encEKABTask encEvalCQCtx) encUnary) encEKABAction)
        (encList encNat))
      encState := by
  unfold applyEKABStepB
  let eTC := encPair encEKABTask encEvalCQCtx
  let eTCP := encPair eTC encUnary
  let eTCPA := encPair eTCP encEKABAction
  have htcpa := ComputableInPolyTime.fst eTCPA (encList encNat)
  have hargs := ComputableInPolyTime.snd eTCPA (encList encNat)
  have htcp := (ComputableInPolyTime.fst eTCP encEKABAction).comp htcpa
  have hact := (ComputableInPolyTime.snd eTCP encEKABAction).comp htcpa
  have htc := (ComputableInPolyTime.fst eTC encUnary).comp htcp
  have hP := (ComputableInPolyTime.snd eTC encUnary).comp htcp
  have htask := (ComputableInPolyTime.fst encEKABTask encEvalCQCtx).comp htc
  have hctx := (ComputableInPolyTime.snd encEKABTask encEvalCQCtx).comp htc
  have hD := poly_dedupList_nat.comp (poly_ekabTask_objs.comp htask)
  have hbaseEnv := (ComputableInPolyTime.zip encNat encNat).comp
    ((poly_ekabAct_params.comp hact).prod hargs)
  have hpar := ((hD.prod hctx).prod hP).prod hbaseEnv
  have heffs := poly_ekabAct_effs.comp hact
  have hadded := ComputableInPolyTime.flatMapWith
    (poly_evalEKABEffAtoms EKABEffect.add poly_ekabEff_add) hpar heffs
  have hdeleted := ComputableInPolyTime.flatMapWith
    (poly_evalEKABEffAtoms EKABEffect.del poly_ekabEff_del) hpar heffs
  have hkept := ComputableInPolyTime.filterWith
    (poly_bool_not' (poly_list_contains (ComputableInPolyTime.fst encState encGroundAtom)
      (ComputableInPolyTime.snd encState encGroundAtom)))
    hdeleted (poly_ekabTask_init.comp htask)
  exact (ComputableInPolyTime.listAppend encGroundAtom).comp (hadded.prod hkept)

theorem taskUCQs_def (task : EKABTask) :
    taskUCQs task = (
  task.domain.actions.flatMap fun act =>
    ecqExtractUCQsB act.pre ++ act.effs.flatMap fun e => ecqExtractUCQsB e.cond
  ) := rfl

end Papers.arxiv_2203_09361
