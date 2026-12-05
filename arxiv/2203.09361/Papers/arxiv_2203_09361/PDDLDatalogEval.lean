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

public import Papers.arxiv_2203_09361.PDDLEval
public import Papers.arxiv_2203_09361.ComplexityClasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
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
# Polynomial-Time Stratified Datalog¬ Evaluator and PDDL Well-Formedness

This module provides the polynomial-time (in the padded universe budget `P`) building blocks
used by `PDDLUpper.lean` to place polynomial-step PDDL planning in `EXP`:
- `encPDDLGroundStep` and field-projection lemmas,
- `pddlWellFormedB` with `pddlWellFormedB_iff` and `poly_pddlWellFormedB`,
- `eraseDupsEq`, `atomVarsList`, `ruleVarsList`, `pddlGroundUniverse`,
- `evalDatalogB` with `poly_evalDatalogB` and `evalDatalogB_iff_derivedModel`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Helper Encoding for `PDDLGroundStep` and Stratum Lookup -/

/-- Bit-string encoding of `PDDLGroundStep`. -/
@[expose]
def encPDDLGroundStep : PDDLGroundStep ↪ List Bool :=
  mkEnc (fun g => encPair encPDDLAction (encList encNat) (g.action, g.args)) fun a b h => by
    have h' := (encPair encPDDLAction (encList encNat)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2]

theorem poly_step_unpack :
    ComputableInPolyTime (fun g : PDDLGroundStep => (g.action, g.args))
      encPDDLGroundStep (encPair encPDDLAction (encList encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_step_action :
    ComputableInPolyTime PDDLGroundStep.action encPDDLGroundStep encPDDLAction :=
  ((ComputableInPolyTime.fst _ _).comp poly_step_unpack).of_enc_eq fun _ => rfl

theorem poly_step_args :
    ComputableInPolyTime PDDLGroundStep.args encPDDLGroundStep (encList encNat) :=
  ((ComputableInPolyTime.snd _ _).comp poly_step_unpack).of_enc_eq fun _ => rfl

theorem poly_step_mk :
    ComputableInPolyTime (fun p : PDDLAction × List ℕ => PDDLGroundStep.mk p.1 p.2)
      (encPair encPDDLAction (encList encNat)) encPDDLGroundStep :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem poly_dom_stratum :
    ComputableInPolyTime (fun p : PDDLDomain × PredSym => p.1.stratum p.2)
      (encPair encPDDLDomain encPredSym) encNat := by
  let eIn := encPair encPDDLDomain encPredSym
  have htab : ComputableInPolyTime (fun p : PDDLDomain × PredSym => p.1.strataTable)
      eIn (encList (encPair encPredSym encNat)) :=
    poly_dom_strataTable.comp (ComputableInPolyTime.fst encPDDLDomain encPredSym)
  have hfind : ComputableInPolyTime
      (fun p : PDDLDomain × PredSym => p.1.strataTable.find? fun entry => entry.1 == p.2)
      eIn (encOption (encPair encPredSym encNat)) :=
    ComputableInPolyTime.findWithInput (test := fun p entry => entry.1 == p.2) htab
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encPredSym encNat).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd encPDDLDomain encPredSym).comp (ComputableInPolyTime.fst _ _)))
  have hmap : ComputableInPolyTime
      (fun p : PDDLDomain × PredSym =>
        (p.1.strataTable.find? fun entry => entry.1 == p.2).map Prod.snd)
      eIn (encOption encNat) :=
    ComputableInPolyTime.optionMapWithInput (f := fun _ entry => entry.2) hfind
      ((ComputableInPolyTime.snd encPredSym encNat).comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.optionGetDWithInput hmap
    (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun p => by
      congr 1
      dsimp only [PDDLDomain.stratum_def]
      cases p.1.strataTable.find? fun entry => entry.1 == p.2 <;> rfl

/-! ### Boolean Well-Formedness Checker `pddlWellFormedB` -/

/-- Boolean check that all constants occurring in an atom belong to `O`. -/
@[expose]
def atomConstsIn (O : List ℕ) (a : Atom) : Bool :=
  a.args.all fun tm => if termIsConst tm then O.contains (termPayload tm) else true

private theorem atomConstsIn_iff (O : List ℕ) (a : Atom) :
    atomConstsIn O a = true ↔ a.consts ⊆ O.toFinset := by
  unfold atomConstsIn
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    have hc' : Term.const c ∈ a.args := (Atom.mem_consts_iff a c).mp hc
    have := h (.const c) hc'
    simp only [termIsConst_eq2, ↓reduceIte, termPayload_eq2, List.contains_iff_mem] at this
    exact List.mem_toFinset.mpr this
  · intro h tm htm
    cases tm with
    | var _ => simp [termIsConst_eq1]
    | const c =>
      simp only [termIsConst_eq2, ↓reduceIte, termPayload_eq2, List.contains_iff_mem]
      exact List.mem_toFinset.mp (h ((Atom.mem_consts_iff a c).mpr htm))

private theorem poly_atomConstsIn :
    ComputableInPolyTime (fun q : List ℕ × Atom => atomConstsIn q.1 q.2)
      (encPair (encList encNat) encAtom) encBool := by
  unfold atomConstsIn
  exact ComputableInPolyTime.allWith
    (test := fun q : List ℕ × Term =>
      if termIsConst q.2 then q.1.contains (termPayload q.2) else true)
    (ComputableInPolyTime.ite
      (poly_termIsConst.comp (ComputableInPolyTime.snd (encList encNat) encTerm))
      (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encTerm)
        (poly_termPayload.comp (ComputableInPolyTime.snd (encList encNat) encTerm)))
      (ComputableInPolyTime.const (encOut := encBool) true))
    (ComputableInPolyTime.fst (encList encNat) encAtom)
    (poly_atom_args.comp (ComputableInPolyTime.snd (encList encNat) encAtom))

/-- Boolean checker for `PDDLTask.WellFormed`. -/
@[expose]
def pddlWellFormedB (t : PDDLTask) : Bool :=
  let Δ := t.domain
  (Δ.basePreds.all fun p => !Δ.derPreds.contains p) &&
  (Δ.actions.all fun a => a.effs.all fun e =>
    (e.add.all fun at_ => Δ.basePreds.contains at_.pred) &&
    (e.del.all fun at_ => Δ.basePreds.contains at_.pred)) &&
  (Δ.rules.all fun r => Δ.derPreds.contains r.head.pred) &&
  (Δ.rules.all fun r => decide (Δ.stratum r.head.pred < Δ.numStrata)) &&
  (Δ.rules.all fun r => r.body.all fun l =>
    if l.pos then !decide (Δ.stratum r.head.pred < Δ.stratum l.atom.pred)
    else decide (Δ.stratum l.atom.pred < Δ.stratum r.head.pred)) &&
  (Δ.rules.all fun r =>
    atomConstsIn t.objs r.head && r.body.all fun l => atomConstsIn t.objs l.atom) &&
  (t.init.all fun a => a.args.all fun c => t.objs.contains c) &&
  foConstsIn t.objs t.goal &&
  (t.init.all fun a => Δ.basePreds.contains a.pred)

private theorem mem_foldr_union_iff' {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

theorem pddlWellFormedB_iff (t : PDDLTask) : pddlWellFormedB t = true ↔ t.WellFormed := by
  dsimp only [pddlWellFormedB, PDDLTask.WellFormed_def, PDDLDomain.WellFormed_def]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, decide_eq_true_eq, atomConstsIn_iff, foConstsIn_iff]
  have hnotMem : ∀ (l : List PredSym) (x : PredSym), (l.contains x = false) ↔ x ∉ l := fun l x => by
    rw [← Bool.not_eq_true, List.contains_iff_mem]
  have hrules_consts :
      (∀ r ∈ t.domain.rules, r.head.consts ⊆ t.objs.toFinset ∧
        ∀ l ∈ r.body, l.atom.consts ⊆ t.objs.toFinset) ↔
      t.domain.rules.consts ⊆ t.objs.toFinset := by
    have hmem : ∀ c, c ∈ t.domain.rules.consts ↔
        ∃ r ∈ t.domain.rules, c ∈ r.head.consts ∨ ∃ l ∈ r.body, c ∈ l.atom.consts := by
      intro c
      rw [DatalogProgram.consts_def, mem_foldr_union_iff']
      simp only [DatalogRule.consts_def, Finset.mem_union, mem_foldr_union_iff']
    constructor
    · intro h c hc
      rcases (hmem c).mp hc with ⟨r, hr, hh | ⟨l, hl, hlc⟩⟩
      · exact (h r hr).1 hh
      · exact (h r hr).2 l hl hlc
    · intro h r hr
      exact ⟨fun c hc => h ((hmem c).mpr ⟨r, hr, Or.inl hc⟩),
        fun l hl c hc => h ((hmem c).mpr ⟨r, hr, Or.inr ⟨l, hl, hc⟩⟩)⟩
  have hadom : (∀ a ∈ t.init, ∀ c ∈ a.args, c ∈ t.objs) ↔ t.init.adom ⊆ t.objs.toFinset := by
    constructor
    · intro h c hc
      rw [State.adom_def, mem_foldr_union_iff'] at hc
      rcases hc with ⟨a, ha, hca⟩
      exact List.mem_toFinset.mpr (h a ha c (List.mem_toFinset.mp hca))
    · intro h a ha c hc
      exact List.mem_toFinset.mp (h (mem_adom_of_mem_state ha hc))
  rw [← hrules_consts, ← hadom]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨⟨fun p hp => (hnotMem _ _).mp (h1 p hp), h2, h3, h4, ?_, ?_⟩, h6, h7, h8, h9⟩
    · intro r hr l hl hp
      have := h5 r hr l hl
      simp only [hp, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
      exact this
    · intro r hr l hl hp
      have := h5 r hr l hl
      simp only [hp, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at this
      exact this
  · rintro ⟨⟨h1, h2, h3, h4, h5p, h5n⟩, h6, h7, h8, h9⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨fun p hp => (hnotMem _ _).mpr (h1 p hp), h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩, h8⟩, h9⟩
    intro r hr l hl
    cases hp : l.pos
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact h5n r hr l hl hp
    · simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact h5p r hr l hl hp

private theorem poly_pddlWF_1_4 :
    ComputableInPolyTime
      (fun t : PDDLTask =>
        (t.domain.basePreds.all fun p => !t.domain.derPreds.contains p) &&
        (t.domain.actions.all fun a => a.effs.all fun e =>
          (e.add.all fun at_ => t.domain.basePreds.contains at_.pred) &&
          (e.del.all fun at_ => t.domain.basePreds.contains at_.pred)) &&
        (t.domain.rules.all fun r => t.domain.derPreds.contains r.head.pred) &&
        (t.domain.rules.all fun r => decide (t.domain.stratum r.head.pred < t.domain.numStrata)))
      encPDDLTask encBool := by
  have hdom := poly_task_domain
  have hbase := poly_dom_basePreds.comp hdom
  have hder := poly_dom_derPreds.comp hdom
  have hacts := poly_dom_actions.comp hdom
  have hrules := poly_dom_rules.comp hdom
  have h1 : ComputableInPolyTime
      (fun t : PDDLTask => t.domain.basePreds.all fun p => !t.domain.derPreds.contains p)
      encPDDLTask encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List PredSym × PredSym => !q.1.contains q.2)
      (ComputableInPolyTime.bool_not.comp
        (poly_list_contains (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)))
      hder hbase
  have h2 : ComputableInPolyTime
      (fun t : PDDLTask => t.domain.actions.all fun a => a.effs.all fun e =>
        (e.add.all fun at_ => t.domain.basePreds.contains at_.pred) &&
        (e.del.all fun at_ => t.domain.basePreds.contains at_.pred))
      encPDDLTask encBool := by
    have hatomsIn : ComputableInPolyTime
        (fun q : List PredSym × List Atom => q.2.all fun at_ => q.1.contains at_.pred)
        (encPair (encList encPredSym) (encList encAtom)) encBool :=
      ComputableInPolyTime.allWith
        (test := fun q : List PredSym × Atom => q.1.contains q.2.pred)
        (poly_list_contains (ComputableInPolyTime.fst _ _)
          (poly_atom_pred.comp (ComputableInPolyTime.snd _ _)))
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have heff : ComputableInPolyTime
        (fun q : List PredSym × PDDLEffect =>
          (q.2.add.all fun at_ => q.1.contains at_.pred) &&
          (q.2.del.all fun at_ => q.1.contains at_.pred))
        (encPair (encList encPredSym) encPDDLEffect) encBool :=
      ComputableInPolyTime.bool_and'
        (hatomsIn.comp ((ComputableInPolyTime.fst _ _).prod
          (poly_eff_add.comp (ComputableInPolyTime.snd _ _))))
        (hatomsIn.comp ((ComputableInPolyTime.fst _ _).prod
          (poly_eff_del.comp (ComputableInPolyTime.snd _ _))))
    have hact : ComputableInPolyTime
        (fun q : List PredSym × PDDLAction => q.2.effs.all fun e =>
          (e.add.all fun at_ => q.1.contains at_.pred) &&
          (e.del.all fun at_ => q.1.contains at_.pred))
        (encPair (encList encPredSym) encPDDLAction) encBool :=
      ComputableInPolyTime.allWith (test := fun q : List PredSym × PDDLEffect =>
          (q.2.add.all fun at_ => q.1.contains at_.pred) &&
          (q.2.del.all fun at_ => q.1.contains at_.pred))
        heff (ComputableInPolyTime.fst _ _) (poly_action_effs.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.allWith (test := fun q : List PredSym × PDDLAction =>
        q.2.effs.all fun e =>
          (e.add.all fun at_ => q.1.contains at_.pred) &&
          (e.del.all fun at_ => q.1.contains at_.pred))
      hact hbase hacts
  have h3 : ComputableInPolyTime
      (fun t : PDDLTask => t.domain.rules.all fun r => t.domain.derPreds.contains r.head.pred)
      encPDDLTask encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List PredSym × DatalogRule => q.1.contains q.2.head.pred)
      (poly_list_contains (ComputableInPolyTime.fst _ _)
        (poly_atom_pred.comp (poly_rule_head.comp (ComputableInPolyTime.snd _ _))))
      hder hrules
  have h4 : ComputableInPolyTime
      (fun t : PDDLTask => t.domain.rules.all fun r =>
        decide (t.domain.stratum r.head.pred < t.domain.numStrata))
      encPDDLTask encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : PDDLDomain × DatalogRule =>
        decide (q.1.stratum q.2.head.pred < q.1.numStrata))
      (ComputableInPolyTime.binary_lt'
        (poly_dom_stratum.comp ((ComputableInPolyTime.fst _ _).prod
          (poly_atom_pred.comp (poly_rule_head.comp (ComputableInPolyTime.snd _ _)))))
        (poly_dom_numStrata.comp (ComputableInPolyTime.fst _ _)))
      hdom hrules
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

private theorem poly_pddlWF_5 :
    ComputableInPolyTime
      (fun t : PDDLTask => t.domain.rules.all fun r => r.body.all fun l =>
        if l.pos then !decide (t.domain.stratum r.head.pred < t.domain.stratum l.atom.pred)
        else decide (t.domain.stratum l.atom.pred < t.domain.stratum r.head.pred))
      encPDDLTask encBool := by
  let eDR := encPair encPDDLDomain encDatalogRule
  let eDRL := encPair eDR encLiteral
  have hd := (ComputableInPolyTime.fst encPDDLDomain encDatalogRule).comp
    (ComputableInPolyTime.fst eDR encLiteral)
  have hr := (ComputableInPolyTime.snd encPDDLDomain encDatalogRule).comp
    (ComputableInPolyTime.fst eDR encLiteral)
  have hl := ComputableInPolyTime.snd eDR encLiteral
  have hsh := poly_dom_stratum.comp (hd.prod (poly_atom_pred.comp (poly_rule_head.comp hr)))
  have hsl := poly_dom_stratum.comp (hd.prod (poly_atom_pred.comp (poly_literal_atom.comp hl)))
  have hlit : ComputableInPolyTime
      (fun q : (PDDLDomain × DatalogRule) × Literal =>
        if q.2.pos then !decide (q.1.1.stratum q.1.2.head.pred < q.1.1.stratum q.2.atom.pred)
        else decide (q.1.1.stratum q.2.atom.pred < q.1.1.stratum q.1.2.head.pred))
      eDRL encBool :=
    ComputableInPolyTime.ite (poly_literal_pos.comp hl)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hsh hsl))
      (ComputableInPolyTime.binary_lt' hsl hsh)
  have hrule : ComputableInPolyTime
      (fun q : PDDLDomain × DatalogRule => q.2.body.all fun l =>
        if l.pos then !decide (q.1.stratum q.2.head.pred < q.1.stratum l.atom.pred)
        else decide (q.1.stratum l.atom.pred < q.1.stratum q.2.head.pred))
      eDR encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : (PDDLDomain × DatalogRule) × Literal =>
        if q.2.pos then !decide (q.1.1.stratum q.1.2.head.pred < q.1.1.stratum q.2.atom.pred)
        else decide (q.1.1.stratum q.2.atom.pred < q.1.1.stratum q.1.2.head.pred))
      hlit ComputableInPolyTime.id'
      (poly_rule_body.comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.allWith
    (test := fun q : PDDLDomain × DatalogRule => q.2.body.all fun l =>
      if l.pos then !decide (q.1.stratum q.2.head.pred < q.1.stratum l.atom.pred)
      else decide (q.1.stratum l.atom.pred < q.1.stratum q.2.head.pred))
    hrule poly_task_domain (poly_dom_rules.comp poly_task_domain)

private theorem poly_pddlWF_6 :
    ComputableInPolyTime
      (fun t : PDDLTask => t.domain.rules.all fun r =>
        atomConstsIn t.objs r.head && r.body.all fun l => atomConstsIn t.objs l.atom)
      encPDDLTask encBool := by
  have hlit : ComputableInPolyTime (fun q : List ℕ × Literal => atomConstsIn q.1 q.2.atom)
      (encPair (encList encNat) encLiteral) encBool :=
    poly_atomConstsIn.comp ((ComputableInPolyTime.fst _ _).prod
      (poly_literal_atom.comp (ComputableInPolyTime.snd _ _)))
  have hrule : ComputableInPolyTime
      (fun q : List ℕ × DatalogRule =>
        atomConstsIn q.1 q.2.head && q.2.body.all fun l => atomConstsIn q.1 l.atom)
      (encPair (encList encNat) encDatalogRule) encBool :=
    ComputableInPolyTime.bool_and'
      (poly_atomConstsIn.comp ((ComputableInPolyTime.fst _ _).prod
        (poly_rule_head.comp (ComputableInPolyTime.snd _ _))))
      (ComputableInPolyTime.allWith
        (test := fun q : List ℕ × Literal => atomConstsIn q.1 q.2.atom)
        hlit (ComputableInPolyTime.fst _ _) (poly_rule_body.comp (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.allWith
    (test := fun q : List ℕ × DatalogRule =>
      atomConstsIn q.1 q.2.head && q.2.body.all fun l => atomConstsIn q.1 l.atom)
    hrule poly_task_objs (poly_dom_rules.comp poly_task_domain)

private theorem poly_pddlWF_7 :
    ComputableInPolyTime
      (fun t : PDDLTask => t.init.all fun a => a.args.all fun c => t.objs.contains c)
      encPDDLTask encBool := by
  have hat : ComputableInPolyTime
      (fun q : List ℕ × GroundAtom => q.2.args.all fun c => q.1.contains c)
      (encPair (encList encNat) encGroundAtom) encBool :=
    ComputableInPolyTime.allWith (test := fun q : List ℕ × ℕ => q.1.contains q.2)
      (poly_list_contains (ComputableInPolyTime.fst (encList encNat) encNat)
        (ComputableInPolyTime.snd (encList encNat) encNat))
      (ComputableInPolyTime.fst (encList encNat) encGroundAtom)
      (poly_groundAtom_args.comp (ComputableInPolyTime.snd (encList encNat) encGroundAtom))
  exact ComputableInPolyTime.allWith
    (test := fun q : List ℕ × GroundAtom => q.2.args.all fun c => q.1.contains c)
    hat poly_task_objs poly_task_init

private theorem poly_pddlWF_8_9 :
    ComputableInPolyTime
      (fun t : PDDLTask =>
        foConstsIn t.objs t.goal &&
        (t.init.all fun a => t.domain.basePreds.contains a.pred))
      encPDDLTask encBool := by
  have h8 : ComputableInPolyTime (fun t : PDDLTask => foConstsIn t.objs t.goal)
      encPDDLTask encBool :=
    (computableInPolyTime_foConstsIn.comp (poly_task_objs.prod poly_task_goal)).of_enc_eq
      fun _ => rfl
  have hmem : ComputableInPolyTime
      (fun q : List PredSym × GroundAtom => q.1.contains q.2.pred)
      (encPair (encList encPredSym) encGroundAtom) encBool :=
    poly_list_contains (encA := encPredSym)
      (encIn := encPair (encList encPredSym) encGroundAtom)
      (ComputableInPolyTime.fst (encList encPredSym) encGroundAtom)
      (poly_groundAtom_pred.comp
        (ComputableInPolyTime.snd (encList encPredSym) encGroundAtom))
  have h9 : ComputableInPolyTime
      (fun t : PDDLTask => t.init.all fun a => t.domain.basePreds.contains a.pred)
      encPDDLTask encBool :=
    ComputableInPolyTime.allWith
      (encP := encList encPredSym) (encA := encGroundAtom)
      (test := fun q : List PredSym × GroundAtom => q.1.contains q.2.pred)
      hmem (poly_dom_basePreds.comp poly_task_domain) poly_task_init
  exact ComputableInPolyTime.bool_and' h8 h9

theorem poly_pddlWellFormedB :
    ComputableInPolyTime pddlWellFormedB encPDDLTask encBool :=
  (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' poly_pddlWF_1_4 poly_pddlWF_5) poly_pddlWF_6)
      poly_pddlWF_7)
    poly_pddlWF_8_9).of_enc_eq
      fun t => congrArg encBool (by unfold pddlWellFormedB; simp only [Bool.and_assoc])

/-! ### Variable Extraction & Ground-Atom Universe -/

/-- Deduplicate a list using `BEq`. -/
@[expose]
def eraseDupsEq {α : Type*} [BEq α] (l : List α) : List α :=
  l.eraseDupsBy (· == ·)

theorem mem_eraseDupsEq {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} :
    x ∈ eraseDupsEq l ↔ x ∈ l := by
  unfold eraseDupsEq
  suffices ∀ n (l : List α), l.length ≤ n → (x ∈ l.eraseDupsBy (· == ·) ↔ x ∈ l) from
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
      rw [List.mem_cons, List.mem_cons, ih _ hlen, List.mem_filter]
      simp only [decide_eq_true_eq, beq_eq_false_iff_ne]
      exact ⟨fun h => h.elim Or.inl fun h' => Or.inr h'.1,
        fun h => h.elim Or.inl fun hx => by
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hx, hxa⟩⟩

private theorem sublist_eraseDupsBy {α : Type*} (r : α → α → Bool) (l : List α) :
    (l.eraseDupsBy r).Sublist l := by
  suffices ∀ n (l : List α), l.length ≤ n → (l.eraseDupsBy r).Sublist l from
    this l.length l le_rfl
  intro n; induction n with
  | zero => intro l hl; cases l <;> simp_all
  | succ m ih =>
    intro l hl; cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDupsBy_cons]
      have hlen : (as.filter fun b => decide (r b a = false)).length ≤ m := by
        have := List.length_filter_le (fun b => decide (r b a = false)) as
        simp only [List.length_cons] at hl; omega
      exact List.Sublist.cons_cons a ((ih _ hlen).trans List.filter_sublist)

theorem nodup_eraseDupsEq {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    (eraseDupsEq l).Nodup := by
  unfold eraseDupsEq
  suffices ∀ n (l : List α), l.length ≤ n → (l.eraseDupsBy (· == ·)).Nodup from
    this l.length l le_rfl
  intro n; induction n with
  | zero => intro l hl; cases l <;> simp_all
  | succ m ih =>
    intro l hl; cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDupsBy_cons, List.nodup_cons]
      have hlen : (as.filter fun b => decide ((b == a) = false)).length ≤ m := by
        have := List.length_filter_le (fun b => decide ((b == a) = false)) as
        simp only [List.length_cons] at hl; omega
      refine ⟨fun hmem => ?_, ih _ hlen⟩
      have hf := (List.mem_filter.mp ((sublist_eraseDupsBy (· == ·) _).subset hmem)).2
      simp at hf

theorem length_eraseDupsEq_le {α : Type*} [BEq α] (l : List α) :
    (eraseDupsEq l).length ≤ l.length :=
  (sublist_eraseDupsBy (· == ·) l).length_le

theorem poly_eraseDupsEq {α γ : Type} [BEq α] [LawfulBEq α]
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool} {f : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA)) :
    ComputableInPolyTime (fun x => eraseDupsEq (f x)) encIn (encList encA) :=
  ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => a == b) hf
    (ComputableInPolyTime.beq
      ((ComputableInPolyTime.snd encIn encA).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))

/-- Deduplicated list of variable indices occurring in an atom. -/
@[expose]
def atomVarsList (a : Atom) : List ℕ :=
  eraseDupsEq ((a.args.filter fun t => !termIsConst t).map termPayload)

/-- Deduplicated list of variable indices occurring in a Datalog rule. -/
@[expose]
def ruleVarsList (r : DatalogRule) : List ℕ :=
  eraseDupsEq (atomVarsList r.head ++ r.body.flatMap fun l => atomVarsList l.atom)

theorem mem_atomVarsList (a : Atom) (v : ℕ) : v ∈ atomVarsList a ↔ v ∈ a.vars := by
  rw [atomVarsList, mem_eraseDupsEq, List.mem_map, Atom.mem_vars_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.mem_filter] at ht
    cases t with
    | var w => exact ht.1
    | const _ => simp [termIsConst_eq2] at ht
  · intro hv
    exact ⟨.var v, List.mem_filter.mpr ⟨hv, by simp [termIsConst_eq1]⟩, rfl⟩

private theorem mem_rule_vars_iff (r : DatalogRule) (v : ℕ) :
    v ∈ r.vars ↔ v ∈ r.head.vars ∨ ∃ l ∈ r.body, v ∈ l.atom.vars := by
  rw [DatalogRule.vars_def, Finset.mem_union, mem_foldr_union_iff']

theorem mem_ruleVarsList (r : DatalogRule) (v : ℕ) : v ∈ ruleVarsList r ↔ v ∈ r.vars := by
  rw [ruleVarsList, mem_eraseDupsEq, List.mem_append, List.mem_flatMap, mem_rule_vars_iff,
    mem_atomVarsList]
  constructor
  · rintro (h | ⟨l, hl, hlv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, (mem_atomVarsList l.atom v).mp hlv⟩
  · rintro (h | ⟨l, hl, hlv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, (mem_atomVarsList l.atom v).mpr hlv⟩

theorem length_atomVarsList_le (a : Atom) : (atomVarsList a).length ≤ a.args.length := by
  calc (atomVarsList a).length
      ≤ ((a.args.filter fun t => !termIsConst t).map termPayload).length :=
        length_eraseDupsEq_le _
    _ = (a.args.filter fun t => !termIsConst t).length := List.length_map _
    _ ≤ a.args.length := List.length_filter_le _ _

theorem poly_atomVarsList :
    ComputableInPolyTime atomVarsList encAtom (encList encNat) := by
  unfold atomVarsList
  have hfilt : ComputableInPolyTime
      (fun a : Atom => a.args.filter fun t => !termIsConst t) encAtom (encList encTerm) :=
    (ComputableInPolyTime.filter (ComputableInPolyTime.bool_not.comp poly_termIsConst)).comp
      poly_atom_args
  have hmap : ComputableInPolyTime
      (fun a : Atom => (a.args.filter fun t => !termIsConst t).map termPayload)
      encAtom (encList encNat) :=
    ComputableInPolyTime.mapWith (f := fun p : Bool × Term => termPayload p.2)
      (poly_termPayload.comp (ComputableInPolyTime.snd encBool encTerm))
      (ComputableInPolyTime.const (encOut := encBool) true) hfilt
  exact poly_eraseDupsEq hmap

theorem poly_ruleVarsList :
    ComputableInPolyTime ruleVarsList encDatalogRule (encList encNat) := by
  unfold ruleVarsList
  have h1 := poly_atomVarsList.comp poly_rule_head
  have h2 : ComputableInPolyTime
      (fun r : DatalogRule => r.body.flatMap fun l => atomVarsList l.atom)
      encDatalogRule (encList encNat) :=
    ComputableInPolyTime.flatMapWith
      (f := fun p : Bool × Literal => atomVarsList p.2.atom)
      (poly_atomVarsList.comp
        (poly_literal_atom.comp (ComputableInPolyTime.snd encBool encLiteral)))
      (ComputableInPolyTime.const (encOut := encBool) true) poly_rule_body
  exact poly_eraseDupsEq ((ComputableInPolyTime.listAppend encNat).comp (h1.prod h2))

/-- Groundings of a single atom over domain `D0` (capped by `P`). -/
@[expose]
def groundAtomOver (p : (List ℕ × ℕ) × Atom) : List GroundAtom :=
  let D0 := p.1.1
  let P := p.1.2
  let a := p.2
  let vs := atomVarsList a
  let cnt := min P (powCapped P D0.length vs.length)
  (List.range cnt).map fun idx => a.ground (envLookup (vs.zip (decodeTuple 0 D0 vs.length idx)))

/-- Universe of all ground atoms reachable from `t.init`, rule heads, and action add-effects. -/
@[expose]
def pddlGroundUniverse (t : PDDLTask) (P : ℕ) : List GroundAtom :=
  let D0 := eraseDupsEq (0 :: t.objs)
  let atoms := t.domain.rules.map DatalogRule.head ++
    t.domain.actions.flatMap fun a => a.effs.flatMap PDDLEffect.add
  eraseDupsEq (t.init ++ atoms.flatMap fun at_ => groundAtomOver ((D0, P), at_))

private theorem poly_groundAtomOver :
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
  have hvslen : ComputableInPolyTime (fun p : (List ℕ × ℕ) × Atom => (atomVarsList p.2).length)
      eIn encUnary := ((ComputableInPolyTime.length_list encNat).comp hvs).of_enc_eq fun _ => rfl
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

theorem poly_pddlGroundUniverse :
    ComputableInPolyTime (fun p : PDDLTask × ℕ => pddlGroundUniverse p.1 p.2)
      (encPair encPDDLTask encUnary) encState := by
  unfold pddlGroundUniverse
  let eIn := encPair encPDDLTask encUnary
  have ht := ComputableInPolyTime.fst encPDDLTask encUnary
  have hP := ComputableInPolyTime.snd encPDDLTask encUnary
  have hD0 := poly_eraseDupsEq ((ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.const (encOut := encNat) 0).prod (poly_task_objs.comp ht)))
  have hheads : ComputableInPolyTime (fun p : PDDLTask × ℕ => p.1.domain.rules.map DatalogRule.head)
      eIn (encList encAtom) :=
    ComputableInPolyTime.mapWith (f := fun q : Bool × DatalogRule => q.2.head)
      (poly_rule_head.comp (ComputableInPolyTime.snd encBool encDatalogRule))
      (ComputableInPolyTime.const (encOut := encBool) true)
      (poly_dom_rules.comp (poly_task_domain.comp ht))
  have hadds : ComputableInPolyTime
      (fun p : PDDLTask × ℕ => p.1.domain.actions.flatMap fun a => a.effs.flatMap PDDLEffect.add)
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
      (poly_dom_actions.comp (poly_task_domain.comp ht))
  have hatoms := (ComputableInPolyTime.listAppend encAtom).comp (hheads.prod hadds)
  have hgr := ComputableInPolyTime.flatMapWith (f := groundAtomOver)
    poly_groundAtomOver (hD0.prod hP) hatoms
  exact poly_eraseDupsEq ((ComputableInPolyTime.listAppend encGroundAtom).comp
    ((poly_task_init.comp ht).prod hgr))

theorem envLookup_zip_of_nodup {vs vals : List ℕ} (hnodup : vs.Nodup)
    (hlen : vs.length = vals.length) {θ : ℕ → ℕ}
    (hmatch : ∀ i (hi : i < vs.length), vals[i]'(by omega) = θ (vs[i]'hi))
    {v : ℕ} (hv : v ∈ vs) :
    envLookup (vs.zip vals) v = θ v := by
  induction vs generalizing vals with
  | nil => simp at hv
  | cons u us ih =>
    cases vals with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.zip_cons_cons, envLookup_cons, Function.update_apply]
      by_cases hvu : v = u
      · subst hvu
        have h0 := hmatch 0 (by simp)
        simpa using h0
      · simp only [hvu, ↓reduceIte]
        have hvus : v ∈ us := by
          rcases List.mem_cons.mp hv with rfl | h
          · exact absurd rfl hvu
          · exact h
        exact ih hnodup.2 (by simpa using hlen)
          (fun i hi => by
            have := hmatch (i + 1) (by simp; omega)
            simpa using this)
          hvus

theorem atom_ground_eq_of_vars_eq (a : Atom) {θ₁ θ₂ : ℕ → ℕ}
    (h : ∀ v ∈ a.vars, θ₁ v = θ₂ v) : a.ground θ₁ = a.ground θ₂ := by
  dsimp only [Atom.ground_def]
  congr 1
  apply List.map_congr_left
  intro t ht
  cases t with
  | const c => rfl
  | var v => exact h v ((Atom.mem_vars_iff a v).mpr ht)

theorem mem_groundAtomOver {D0 : List ℕ} {P : ℕ} {a : Atom} {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ a.vars, θ v ∈ D0)
    (hP : D0.length ^ (atomVarsList a).length ≤ P) :
    a.ground θ ∈ groundAtomOver ((D0, P), a) := by
  unfold groundAtomOver
  simp only [List.mem_map, List.mem_range]
  set vs := atomVarsList a
  let vals := vs.map θ
  have hvalsLen : vals.length = vs.length := List.length_map _
  have hvalsMem : ∀ x ∈ vals, x ∈ D0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact hθ v ((mem_atomVarsList a v).mp hv)
  obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D0 hvalsLen hvalsMem
  refine ⟨idx, ?_, ?_⟩
  · rw [powCapped_eq_of_le P D0.length vs.length hP, Nat.min_eq_right hP]
    exact hidx
  · rw [hdec]
    apply atom_ground_eq_of_vars_eq
    intro v hv
    have hnd : vs.Nodup := nodup_eraseDupsEq _
    exact envLookup_zip_of_nodup hnd hvalsLen.symm
      (fun i hi => List.getElem_map θ)
      ((mem_atomVarsList a v).mpr hv)

theorem mem_pddlGroundUniverse_init {t : PDDLTask} {P : ℕ} {a : GroundAtom} (ha : a ∈ t.init) :
    a ∈ pddlGroundUniverse t P := by
  unfold pddlGroundUniverse
  rw [mem_eraseDupsEq, List.mem_append]
  exact Or.inl ha

theorem mem_pddlGroundUniverse_rule {t : PDDLTask} {P : ℕ} {r : DatalogRule}
    (hr : r ∈ t.domain.rules) {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ r.head.vars, θ v ∈ t.objs.toFinset)
    (hP : (eraseDupsEq (0 :: t.objs)).length ^ (atomVarsList r.head).length ≤ P) :
    r.head.ground θ ∈ pddlGroundUniverse t P := by
  unfold pddlGroundUniverse
  rw [mem_eraseDupsEq, List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨r.head, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
  exact mem_groundAtomOver (fun v hv => mem_eraseDupsEq.mpr
    (List.mem_cons_of_mem 0 (List.mem_toFinset.mp (hθ v hv)))) hP

theorem mem_pddlGroundUniverse_add {t : PDDLTask} {P : ℕ} {act : PDDLAction}
    (hact : act ∈ t.domain.actions) {e : PDDLEffect} (he : e ∈ act.effs) {at_ : Atom}
    (hat : at_ ∈ e.add) {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ at_.vars, θ v = 0 ∨ θ v ∈ t.objs.toFinset)
    (hP : (eraseDupsEq (0 :: t.objs)).length ^ (atomVarsList at_).length ≤ P) :
    at_.ground θ ∈ pddlGroundUniverse t P := by
  unfold pddlGroundUniverse
  rw [mem_eraseDupsEq, List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨at_, List.mem_append.mpr (Or.inr ?_), ?_⟩
  · rw [List.mem_flatMap]
    exact ⟨act, hact, List.mem_flatMap.mpr ⟨e, he, hat⟩⟩
  · apply mem_groundAtomOver _ hP
    intro v hv
    rw [mem_eraseDupsEq, List.mem_cons]
    rcases hθ v hv with h0 | hmem
    · exact Or.inl h0
    · exact Or.inr (List.mem_toFinset.mp hmem)

/-! ### Stratified Datalog¬ Evaluator `evalDatalogB` -/

/-- Evaluate one variable-tuple instantiation `idx` of a stratified Datalog¬ rule `r`. -/
@[expose] def evalRuleInst (p : ((List ℕ × State) × State) × (DatalogRule × ℕ)) :
    List GroundAtom :=
  let D := p.1.1.1
  let Mprev := p.1.1.2
  let M := p.1.2
  let r := p.2.1
  let idx := p.2.2
  let vs := ruleVarsList r
  let env := vs.zip (decodeTuple 0 D vs.length idx)
  if r.body.all fun l =>
      let ga := l.atom.ground (envLookup env)
      if l.pos then M.contains ga else !Mprev.contains ga
  then [r.head.ground (envLookup env)]
  else []

/-- Perform one immediate-consequence step for stratum `k` within universe `U`. -/
@[expose] def evalStratumStepB (par : (((PDDLTask × ℕ) × List GroundAtom) × ℕ) × State)
    (M : State) : State :=
  let t := par.1.1.1.1
  let P := par.1.1.1.2
  let U := par.1.1.2
  let k := par.1.2
  let Mprev := par.2
  let D := eraseDupsEq t.objs
  let kRules := t.domain.rules.filter fun r => t.domain.stratum r.head.pred == k
  let derived := kRules.flatMap fun r =>
    let cnt := min P (powCapped P D.length (ruleVarsList r).length)
    (List.range cnt).flatMap fun idx => evalRuleInst (((D, Mprev), M), (r, idx))
  U.filter fun a => Mprev.contains a || derived.contains a

/-- Compute the least fixpoint of stratum `k` by iterating `|U|` immediate-consequence steps. -/
@[expose] def evalOneStratumB (par : (PDDLTask × ℕ) × List GroundAtom) (Mprev : State) (k : ℕ) :
    State :=
  (evalStratumStepB ((par, k), Mprev))^[par.2.length] Mprev

/-- Sorted deduplicated list of distinct head strata occurring in `Δ.rules`. -/
@[expose] def ruleStrata (Δ : PDDLDomain) : List ℕ :=
  (eraseDupsEq (Δ.rules.map fun r => Δ.stratum r.head.pred)).insertionSort (· ≤ ·)

/-- Compute the stratified Datalog¬ model of `t.domain.rules` on `s` within universe `U`. -/
@[expose] def evalDatalogB (t : PDDLTask) (P : ℕ) (U : List GroundAtom) (s : State) : State :=
  (ruleStrata t.domain).foldl (evalOneStratumB ((t, P), U)) (U.filter fun a => s.contains a)

private theorem poly_evalRuleInst :
    ComputableInPolyTime evalRuleInst
      (encPair (encPair (encPair (encList encNat) encState) encState)
        (encPair encDatalogRule encUnary)) encState := by
  unfold evalRuleInst
  let e1 := encPair (encList encNat) encState
  let e12 := encPair e1 encState
  let e2 := encPair encDatalogRule encUnary
  have hp1 := ComputableInPolyTime.fst e12 e2
  have hp2 := ComputableInPolyTime.snd e12 e2
  have hD := (ComputableInPolyTime.fst (encList encNat) encState).comp
    ((ComputableInPolyTime.fst e1 encState).comp hp1)
  have hMprev := (ComputableInPolyTime.snd (encList encNat) encState).comp
    ((ComputableInPolyTime.fst e1 encState).comp hp1)
  have hM := (ComputableInPolyTime.snd e1 encState).comp hp1
  have hr := (ComputableInPolyTime.fst encDatalogRule encUnary).comp hp2
  have hidx := (ComputableInPolyTime.snd encDatalogRule encUnary).comp hp2
  have hvs := poly_ruleVarsList.comp hr
  have hvslen := (ComputableInPolyTime.length_list encNat).comp hvs
  have hvals := (computableInPolyTime_decodeTuple (encA := encNat) 0).comp
    ((hD.prod hvslen).prod hidx)
  have henv := (ComputableInPolyTime.zip encNat encNat).comp (hvs.prod hvals)
  let eEnv := encList (encPair encNat encNat)
  have hlitCheck : ComputableInPolyTime
      (fun q : ((State × State) × List (ℕ × ℕ)) × Literal =>
        let ga := q.2.atom.ground (envLookup q.1.2)
        if q.2.pos then q.1.1.2.contains ga else !q.1.1.1.contains ga)
      (encPair (encPair (encPair encState encState) eEnv) encLiteral) encBool := by
    let eSS := encPair encState encState
    let eSSE := encPair eSS eEnv
    have hq1 := ComputableInPolyTime.fst eSSE encLiteral
    have hl := ComputableInPolyTime.snd eSSE encLiteral
    have hMp := (ComputableInPolyTime.fst encState encState).comp
      ((ComputableInPolyTime.fst eSS eEnv).comp hq1)
    have hMc := (ComputableInPolyTime.snd encState encState).comp
      ((ComputableInPolyTime.fst eSS eEnv).comp hq1)
    have he := (ComputableInPolyTime.snd eSS eEnv).comp hq1
    have hga := poly_atom_ground_env.comp (he.prod (poly_literal_atom.comp hl))
    exact ComputableInPolyTime.ite (poly_literal_pos.comp hl)
      (poly_list_contains hMc hga)
      (ComputableInPolyTime.bool_not.comp (poly_list_contains hMp hga))
  have hbodyOk := ComputableInPolyTime.allWith
    (test := fun q : ((State × State) × List (ℕ × ℕ)) × Literal =>
      let ga := q.2.atom.ground (envLookup q.1.2)
      if q.2.pos then q.1.1.2.contains ga else !q.1.1.1.contains ga)
    hlitCheck ((hMprev.prod hM).prod henv) (poly_rule_body.comp hr)
  have hhead := poly_atom_ground_env.comp (henv.prod (poly_rule_head.comp hr))
  exact (ComputableInPolyTime.ite hbodyOk
    ((ComputableInPolyTime.cons encGroundAtom).comp
      (hhead.prod (ComputableInPolyTime.const (encOut := encState) ([] : State))))
    (ComputableInPolyTime.const (encOut := encState) ([] : State))).of_enc_eq fun _ => rfl

private theorem poly_evalRuleFire :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × (State × State)) × DatalogRule =>
        let cnt := min p.1.1.2 (powCapped p.1.1.2 p.1.1.1.length (ruleVarsList p.2).length)
        (List.range cnt).flatMap fun idx =>
          evalRuleInst (((p.1.1.1, p.1.2.1), p.1.2.2), (p.2, idx)))
      (encPair (encPair (encPair (encList encNat) encUnary) (encPair encState encState))
        encDatalogRule) encState := by
  let eDP := encPair (encList encNat) encUnary
  let eSS := encPair encState encState
  let eCtx := encPair eDP eSS
  have hp1 := ComputableInPolyTime.fst eCtx encDatalogRule
  have hr := ComputableInPolyTime.snd eCtx encDatalogRule
  have hD' := (ComputableInPolyTime.fst (encList encNat) encUnary).comp
    ((ComputableInPolyTime.fst eDP eSS).comp hp1)
  have hP' := (ComputableInPolyTime.snd (encList encNat) encUnary).comp
    ((ComputableInPolyTime.fst eDP eSS).comp hp1)
  have hMp' := (ComputableInPolyTime.fst encState encState).comp
    ((ComputableInPolyTime.snd eDP eSS).comp hp1)
  have hM' := (ComputableInPolyTime.snd encState encState).comp
    ((ComputableInPolyTime.snd eDP eSS).comp hp1)
  have hpow := computableInPolyTime_powCapped.comp
    ((hP'.prod ((ComputableInPolyTime.length_list encNat).comp hD')).prod
      ((ComputableInPolyTime.length_list encNat).comp (poly_ruleVarsList.comp hr)))
  have hcnt := ComputableInPolyTime.unary_min' hP' hpow
  let eDS := encPair (encPair (encList encNat) encState) encState
  let eDSR := encPair eDS encDatalogRule
  have hz1 := ComputableInPolyTime.fst eDSR encUnary
  have hz2 := ComputableInPolyTime.snd eDSR encUnary
  have hstep : ComputableInPolyTime
      (fun z : (((List ℕ × State) × State) × DatalogRule) × ℕ =>
        evalRuleInst (z.1.1, (z.1.2, z.2)))
      (encPair eDSR encUnary) encState :=
    poly_evalRuleInst.comp
      (((ComputableInPolyTime.fst eDS encDatalogRule).comp hz1).prod
        (((ComputableInPolyTime.snd eDS encDatalogRule).comp hz1).prod hz2))
  exact (ComputableInPolyTime.flatMapWith
    (f := fun z : (((List ℕ × State) × State) × DatalogRule) × ℕ =>
      evalRuleInst (z.1.1, (z.1.2, z.2)))
    hstep (((hD'.prod hMp').prod hM').prod hr)
    (ComputableInPolyTime.range.comp hcnt)).of_enc_eq fun _ => rfl

private theorem poly_evalStratumStepB :
    ComputableInPolyTime
      (fun q : ((((PDDLTask × ℕ) × List GroundAtom) × ℕ) × State) × State =>
        evalStratumStepB q.1 q.2)
      (encPair (encPair (encPair (encPair (encPair encPDDLTask encUnary) encState) encNat) encState)
        encState) encState := by
  let Q := ((((PDDLTask × ℕ) × List GroundAtom) × ℕ) × State) × State
  let eTP := encPair encPDDLTask encUnary
  let eTPU := encPair eTP encState
  let eTPUK := encPair eTPU encNat
  let ePar := encPair eTPUK encState
  let eQ := encPair ePar encState
  have hq1 : ComputableInPolyTime (fun q : Q => q.1) eQ ePar :=
    ComputableInPolyTime.fst ePar encState
  have hM : ComputableInPolyTime (fun q : Q => q.2) eQ encState :=
    ComputableInPolyTime.snd ePar encState
  have hMprev : ComputableInPolyTime (fun q : Q => q.1.2) eQ encState :=
    ((ComputableInPolyTime.snd eTPUK encState).comp hq1).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime (fun q : Q => q.1.1.2) eQ encNat :=
    ((ComputableInPolyTime.snd eTPU encNat).comp
      ((ComputableInPolyTime.fst eTPUK encState).comp hq1)).of_enc_eq fun _ => rfl
  have hU : ComputableInPolyTime (fun q : Q => q.1.1.1.2) eQ encState :=
    ((ComputableInPolyTime.snd eTP encState).comp
      ((ComputableInPolyTime.fst eTPU encNat).comp
        ((ComputableInPolyTime.fst eTPUK encState).comp hq1))).of_enc_eq fun _ => rfl
  have htp : ComputableInPolyTime (fun q : Q => q.1.1.1.1) eQ eTP :=
    ((ComputableInPolyTime.fst eTP encState).comp
      ((ComputableInPolyTime.fst eTPU encNat).comp
        ((ComputableInPolyTime.fst eTPUK encState).comp hq1))).of_enc_eq fun _ => rfl
  have ht : ComputableInPolyTime (fun q : Q => q.1.1.1.1.1) eQ encPDDLTask :=
    ((ComputableInPolyTime.fst encPDDLTask encUnary).comp htp).of_enc_eq fun _ => rfl
  have hP : ComputableInPolyTime (fun q : Q => q.1.1.1.1.2) eQ encUnary :=
    ((ComputableInPolyTime.snd encPDDLTask encUnary).comp htp).of_enc_eq fun _ => rfl
  have hD : ComputableInPolyTime (fun q : Q => eraseDupsEq q.1.1.1.1.1.objs) eQ (encList encNat) :=
    (poly_eraseDupsEq (poly_task_objs.comp ht)).of_enc_eq fun _ => rfl
  have hdom : ComputableInPolyTime (fun q : Q => q.1.1.1.1.1.domain) eQ encPDDLDomain :=
    (poly_task_domain.comp ht).of_enc_eq fun _ => rfl
  have hkRules : ComputableInPolyTime
      (fun q : ((((PDDLTask × ℕ) × List GroundAtom) × ℕ) × State) × State =>
        q.1.1.1.1.1.domain.rules.filter fun r =>
          q.1.1.1.1.1.domain.stratum r.head.pred == q.1.1.2)
      eQ encDatalogProgram := by
    let eDN := encPair encPDDLDomain encNat
    have hp1 := ComputableInPolyTime.fst eDN encDatalogRule
    have hr := ComputableInPolyTime.snd eDN encDatalogRule
    have htest : ComputableInPolyTime
        (fun p : (PDDLDomain × ℕ) × DatalogRule => p.1.1.stratum p.2.head.pred == p.1.2)
        (encPair eDN encDatalogRule) encBool :=
      ComputableInPolyTime.beq
        (poly_dom_stratum.comp
          (((ComputableInPolyTime.fst encPDDLDomain encNat).comp hp1).prod
            (poly_atom_pred.comp (poly_rule_head.comp hr))))
        ((ComputableInPolyTime.snd encPDDLDomain encNat).comp hp1)
    exact (ComputableInPolyTime.filterWith
      (test := fun p : (PDDLDomain × ℕ) × DatalogRule => p.1.1.stratum p.2.head.pred == p.1.2)
      htest (hdom.prod hk) (poly_dom_rules.comp hdom)).of_enc_eq fun _ => rfl
  have hderived : ComputableInPolyTime
      (fun q : ((((PDDLTask × ℕ) × List GroundAtom) × ℕ) × State) × State =>
        (q.1.1.1.1.1.domain.rules.filter fun r =>
          q.1.1.1.1.1.domain.stratum r.head.pred == q.1.1.2).flatMap fun r =>
            let cnt := min q.1.1.1.1.2
              (powCapped q.1.1.1.1.2 (eraseDupsEq q.1.1.1.1.1.objs).length (ruleVarsList r).length)
            (List.range cnt).flatMap fun idx =>
              evalRuleInst (((eraseDupsEq q.1.1.1.1.1.objs, q.1.2), q.2), (r, idx)))
      eQ encState :=
    (ComputableInPolyTime.flatMapWith
      (f := fun p : ((List ℕ × ℕ) × (State × State)) × DatalogRule =>
        let cnt := min p.1.1.2 (powCapped p.1.1.2 p.1.1.1.length (ruleVarsList p.2).length)
        (List.range cnt).flatMap fun idx =>
          evalRuleInst (((p.1.1.1, p.1.2.1), p.1.2.2), (p.2, idx)))
      poly_evalRuleFire ((hD.prod hP).prod (hMprev.prod hM)) hkRules).of_enc_eq fun _ => rfl
  have hfiltTest : ComputableInPolyTime
      (fun p : (State × State) × GroundAtom => p.1.1.contains p.2 || p.1.2.contains p.2)
      (encPair (encPair encState encState) encGroundAtom) encBool :=
    ComputableInPolyTime.bool_or'
      (poly_list_contains
        ((ComputableInPolyTime.fst encState encState).comp
          (ComputableInPolyTime.fst (encPair encState encState) encGroundAtom))
        (ComputableInPolyTime.snd (encPair encState encState) encGroundAtom))
      (poly_list_contains
        ((ComputableInPolyTime.snd encState encState).comp
          (ComputableInPolyTime.fst (encPair encState encState) encGroundAtom))
        (ComputableInPolyTime.snd (encPair encState encState) encGroundAtom))
  exact (ComputableInPolyTime.filterWith
    (test := fun p : (State × State) × GroundAtom => p.1.1.contains p.2 || p.1.2.contains p.2)
    hfiltTest (hMprev.prod hderived) hU).of_enc_eq fun _ => rfl

theorem length_encState_filter_le (U : List GroundAtom) (p : GroundAtom → Bool) :
    (encState (U.filter p)).length ≤ (encState U).length := by
  induction U with
  | nil => simp [encState_def]
  | cons a as ih =>
    simp only [List.filter_cons]
    split_ifs
    · simp only [encState_def, encList_cons, List.length_append] at ih ⊢
      omega
    · simp only [encState_def, encList_cons, List.length_append] at ih ⊢
      omega

private theorem poly_evalOneStratumB :
    ComputableInPolyTime
      (fun q : (((PDDLTask × ℕ) × List GroundAtom) × State) × ℕ =>
        evalOneStratumB q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encPDDLTask encUnary) encState) encState) encNat)
      encState := by
  unfold evalOneStratumB
  let eTPU := encPair (encPair encPDDLTask encUnary) encState
  let eTPUS := encPair eTPU encState
  let eIn := encPair eTPUS encNat
  have hTPU := (ComputableInPolyTime.fst eTPU encState).comp (ComputableInPolyTime.fst eTPUS encNat)
  have hMprev := (ComputableInPolyTime.snd eTPU encState).comp
    (ComputableInPolyTime.fst eTPUS encNat)
  have hk := ComputableInPolyTime.snd eTPUS encNat
  have hU := (ComputableInPolyTime.snd (encPair encPDDLTask encUnary) encState).comp hTPU
  have hiter := ComputableInPolyTime.iterateWith_spec
    (encIn := eIn)
    (encPar := encPair (encPair eTPU encNat) encState)
    (encState := encState)
    (par := fun q => ((q.1.1, q.2), q.1.2))
    (count := fun q => q.1.1.2.length)
    (init := fun q => q.1.2)
    (step := evalStratumStepB)
    ((hTPU.prod hk).prod hMprev)
    ((ComputableInPolyTime.length_list encGroundAtom).comp hU)
    hMprev
    poly_evalStratumStepB
    (invariant := fun q _ M =>
      (encState M).length ≤ (encState q.1.1.2).length + (encState q.1.2).length)
    (fun _ => by omega)
    (fun q _ M _ _ => by
      unfold evalStratumStepB
      exact le_trans (length_encState_filter_le q.1.1.2 _) (Nat.le_add_right _ _))
    (size := fun q => (encState q.1.1.2).length + (encState q.1.2).length)
    (by
      refine ⟨fun N => 2 * N, by fun_prop, fun q => ?_⟩
      simp only [eIn, eTPUS, eTPU, length_encPair]
      omega)
    (fun _ _ _ _ hinv => hinv)
  exact hiter.1

private theorem poly_ruleStrata :
    ComputableInPolyTime ruleStrata encPDDLDomain (encList encNat) := by
  unfold ruleStrata
  have hmap : ComputableInPolyTime
      (fun Δ : PDDLDomain => Δ.rules.map fun r => Δ.stratum r.head.pred)
      encPDDLDomain (encList encNat) :=
    ComputableInPolyTime.mapWith
      (f := fun p : PDDLDomain × DatalogRule => p.1.stratum p.2.head.pred)
      (poly_dom_stratum.comp ((ComputableInPolyTime.fst encPDDLDomain encDatalogRule).prod
        (poly_atom_pred.comp
          (poly_rule_head.comp (ComputableInPolyTime.snd encPDDLDomain encDatalogRule)))))
      ComputableInPolyTime.id' poly_dom_rules
  have hdedup := poly_eraseDupsEq hmap
  have hle : ComputableInPolyTime
      (fun p : (PDDLDomain × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
      (encCapturedComparison encPDDLDomain encNat) encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.snd (encPair encPDDLDomain encNat) encNat)
        ((ComputableInPolyTime.snd encPDDLDomain encNat).comp
          (ComputableInPolyTime.fst (encPair encPDDLDomain encNat) encNat)))).of_enc_eq
      fun p => congrArg encBool (by rw [Bool.eq_iff_iff]; simp)
  exact ComputableInPolyTime.insertionSortWithInput (r := fun _ a b => a ≤ b) hdedup hle

theorem poly_evalDatalogB :
    ComputableInPolyTime
      (fun q : ((PDDLTask × ℕ) × List GroundAtom) × State => evalDatalogB q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encPDDLTask encUnary) encState) encState) encState := by
  unfold evalDatalogB
  let eTPU := encPair (encPair encPDDLTask encUnary) encState
  let eIn := encPair eTPU encState
  have hTPU := ComputableInPolyTime.fst eTPU encState
  have hs := ComputableInPolyTime.snd eTPU encState
  have ht := (ComputableInPolyTime.fst encPDDLTask encUnary).comp
    ((ComputableInPolyTime.fst (encPair encPDDLTask encUnary) encState).comp hTPU)
  have hU := (ComputableInPolyTime.snd (encPair encPDDLTask encUnary) encState).comp hTPU
  have hinit : ComputableInPolyTime
      (fun q : ((PDDLTask × ℕ) × List GroundAtom) × State => q.1.2.filter fun a => q.2.contains a)
      eIn encState :=
    ComputableInPolyTime.filterWith (test := fun p : State × GroundAtom => p.1.contains p.2)
      (poly_list_contains (ComputableInPolyTime.fst encState encGroundAtom)
        (ComputableInPolyTime.snd encState encGroundAtom)) hs hU
  have hstrata := poly_ruleStrata.comp (poly_task_domain.comp ht)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := eTPU) (encA := encNat) (encB := encState)
    (par := fun q => q.1) (list := fun q => ruleStrata q.1.1.1.domain)
    (init := fun q => q.1.2.filter fun a => q.2.contains a)
    (step := evalOneStratumB)
    hTPU hstrata hinit poly_evalOneStratumB
    (invariant := fun q _ M => (encState M).length ≤ (encState q.1.2).length)
    (fun q => length_encState_filter_le q.1.2 _)
    (fun q acc k _ _ hacc => by
      unfold evalOneStratumB
      cases hlen : q.1.2.length with
      | zero => simpa [hlen] using hacc
      | succ m =>
        rw [Function.iterate_succ_apply']
        unfold evalStratumStepB
        exact length_encState_filter_le q.1.2 _)
    (size := fun q => (encState q.1.2).length)
    (by
      refine ⟨fun N => N, by fun_prop, fun q => ?_⟩
      simp only [eIn, eTPU, length_encPair]
      omega)
    (fun _ _ _ _ hinv => hinv)
  exact hfold.1

/-! ### Semantic Equivalence of `evalDatalogB` with `PDDLTask.derivedModel` -/

private theorem evalStratumStepB_eq (t : PDDLTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev M : State)
    (hMpU : ∀ a ∈ Mprev, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ t.objs.toFinset) →
      r.head.ground θ ∈ U)
    (hP : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ (ruleVarsList r).length ≤ P) :
    { a | a ∈ evalStratumStepB ((((t, P), U), k), Mprev) M } =
      stratumStep t.domain.rules t.domain.stratum k t.objs.toFinset
        { a | a ∈ Mprev } { a | a ∈ M } := by
  ext a
  simp only [Set.mem_ofPred_eq, evalStratumStepB, List.mem_filter, Bool.or_eq_true,
    List.contains_iff_mem, List.mem_flatMap, List.mem_range]
  have hmemStep :
      a ∈ stratumStep t.domain.rules t.domain.stratum k t.objs.toFinset
          { x | x ∈ Mprev } { x | x ∈ M } ↔
      a ∈ Mprev ∨ ∃ r ∈ t.domain.rules, t.domain.stratum r.head.pred = k ∧
        ∃ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ t.objs.toFinset) ∧
          (∀ l ∈ r.body, l.holdsAt { x | x ∈ Mprev } { x | x ∈ M } θ) ∧
          a = r.head.ground θ := Iff.rfl
  rw [hmemStep]
  set D := eraseDupsEq t.objs
  constructor
  · rintro ⟨_, hMp | ⟨r, ⟨hrMem, hrStrat⟩, idx, hidx, hmem⟩⟩
    · exact Or.inl hMp
    · right
      simp only [beq_iff_eq] at hrStrat
      unfold evalRuleInst at hmem
      dsimp only at hmem
      split_ifs at hmem with hbody
      · simp only [List.mem_singleton] at hmem
        set vs := ruleVarsList r
        set vals := decodeTuple 0 D vs.length idx
        set θ := envLookup (vs.zip vals)
        refine ⟨r, hrMem, hrStrat, θ, ?_, ?_, hmem⟩
        · intro v hv
          have hvVs : v ∈ vs := (mem_ruleVarsList r v).mpr hv
          have hvsPos : 0 < vs.length := List.length_pos_of_mem hvVs
          have hDne : D ≠ [] := by
            intro hDnil
            have hzero : D.length ^ vs.length = 0 := by
              rw [hDnil, List.length_nil, zero_pow (by omega)]
            have hpow0 : powCapped P D.length vs.length = 0 := by
              rw [powCapped_eq_of_le P D.length vs.length (by omega), hzero]
            rw [hpow0, Nat.min_eq_right (Nat.zero_le _)] at hidx
            omega
          have hlen : vals.length = vs.length := decodeTuple_length 0 D vs.length idx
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
            (mem_eraseDupsEq.mp (decodeTuple_mem 0 hDne vs.length idx
              (hmemVals vs vals v hlen.symm hvVs)))
        · intro l hl
          rw [List.all_eq_true] at hbody
          have hlb := hbody l hl
          dsimp only [Literal.holdsAt_def]
          cases hpos : l.pos
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hlb ⊢
            intro hmemMprev
            have hc : Mprev.contains (l.atom.ground θ) = true :=
              List.contains_iff_mem.mpr hmemMprev
            rw [hc] at hlb
            exact Bool.false_ne_true hlb.symm
          · simp only [hpos, ↓reduceIte, List.contains_iff_mem] at hlb ⊢
            exact hlb
      · simp at hmem
  · rintro (hMp | ⟨r, hrMem, hrStrat, θ, hθ, hbody, rfl⟩)
    · exact ⟨hMpU a hMp, Or.inl hMp⟩
    · refine ⟨hUrules r hrMem θ hθ, Or.inr ⟨r, ⟨hrMem, by simp [hrStrat]⟩, ?_⟩⟩
      set vs := ruleVarsList r
      let vals := vs.map θ
      have hvalsLen : vals.length = vs.length := List.length_map _
      have hvalsMem : ∀ x ∈ vals, x ∈ D := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact mem_eraseDupsEq.mpr (List.mem_toFinset.mp (hθ v ((mem_ruleVarsList r v).mp hv)))
      obtain ⟨idx, hidx, hdec⟩ := exists_decodeTuple_eq 0 D hvalsLen hvalsMem
      have hPr := hP r hrMem
      refine ⟨idx, ?_, ?_⟩
      · rw [powCapped_eq_of_le P D.length vs.length hPr, Nat.min_eq_right hPr]
        exact hidx
      · unfold evalRuleInst
        dsimp only
        rw [hdec]
        have hnd : vs.Nodup := nodup_eraseDupsEq _
        have hAgree : ∀ v ∈ r.vars, envLookup (vs.zip vals) v = θ v := fun v hv =>
          envLookup_zip_of_nodup hnd hvalsLen.symm
            (fun i hi => List.getElem_map θ)
            ((mem_ruleVarsList r v).mpr hv)
        have hheadEq : r.head.ground (envLookup (vs.zip vals)) = r.head.ground θ :=
          atom_ground_eq_of_vars_eq r.head fun v hv =>
            hAgree v ((mem_rule_vars_iff r v).mpr (Or.inl hv))
        have hbodyAll : (r.body.all fun l =>
            let ga := l.atom.ground (envLookup (vs.zip vals))
            if l.pos then M.contains ga else !Mprev.contains ga) = true := by
          rw [List.all_eq_true]
          intro l hl
          have hlEq : l.atom.ground (envLookup (vs.zip vals)) = l.atom.ground θ :=
            atom_ground_eq_of_vars_eq l.atom fun v hv =>
              hAgree v ((mem_rule_vars_iff r v).mpr (Or.inr ⟨l, hl, hv⟩))
          rw [hlEq]
          have hbl := hbody l hl
          dsimp only [Literal.holdsAt_def] at hbl
          cases hpos : l.pos
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hbl ⊢
            rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
            exact hbl
          · simp only [hpos, ↓reduceIte, List.contains_iff_mem] at hbl ⊢
            exact hbl
        dsimp only at hbodyAll
        rw [hbodyAll]
        simp only [↓reduceIte, List.mem_singleton]
        exact hheadEq.symm

private theorem evalStratumStepB_subset_U (t : PDDLTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev : State) (hMpU : ∀ a ∈ Mprev, a ∈ U) (n : ℕ) :
    ∀ a ∈ (evalStratumStepB ((((t, P), U), k), Mprev))^[n] Mprev, a ∈ U := by
  induction n with
  | zero => exact hMpU
  | succ m _ =>
    rw [Function.iterate_succ_apply']
    intro a ha
    unfold evalStratumStepB at ha
    exact (List.mem_filter.mp ha).1

private theorem evalStratumStepB_iter_eq (t : PDDLTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev : State)
    (hMpU : ∀ a ∈ Mprev, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ t.objs.toFinset) →
      r.head.ground θ ∈ U)
    (hP : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ (ruleVarsList r).length ≤ P) (n : ℕ) :
    { a | a ∈ (evalStratumStepB ((((t, P), U), k), Mprev))^[n] Mprev } =
      (stratumStep t.domain.rules t.domain.stratum k t.objs.toFinset { a | a ∈ Mprev })^[n]
        { a | a ∈ Mprev } := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [evalStratumStepB_eq t P U k Mprev _ hMpU hUrules hP, ih]

private theorem finset_chain_stabilizes {α : Type*}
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

private theorem evalOneStratumB_eq_lfp (t : PDDLTask) (P : ℕ) (U : List GroundAtom)
    (k : ℕ) (Mprev : State)
    (hMpU : ∀ a ∈ Mprev, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ t.objs.toFinset) →
      r.head.ground θ ∈ U)
    (hP : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ (ruleVarsList r).length ≤ P) :
    { a | a ∈ evalOneStratumB ((t, P), U) Mprev k } =
      OrderHom.lfp (stratumStep t.domain.rules t.domain.stratum k t.objs.toFinset
        { a | a ∈ Mprev }) := by
  set F := stratumStep t.domain.rules t.domain.stratum k t.objs.toFinset { a | a ∈ Mprev }
  set S₀ : Set GroundAtom := { a | a ∈ Mprev }
  unfold evalOneStratumB
  rw [evalStratumStepB_iter_eq t P U k Mprev hMpU hUrules hP U.length]
  have hinc : S₀ ⊆ F S₀ := fun a ha => Or.inl ha
  have hsub : ∀ n, F^[n] S₀ ⊆ (U.toFinset : Set GroundAtom) := by
    intro n a ha
    rw [← evalStratumStepB_iter_eq t P U k Mprev hMpU hUrules hP n] at ha
    exact List.mem_toFinset.mpr (evalStratumStepB_subset_U t P U k Mprev hMpU n a ha)
  have hfixCard : F (F^[U.toFinset.card] S₀) = F^[U.toFinset.card] S₀ :=
    finset_chain_stabilizes U.toFinset F S₀ hinc hsub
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

private theorem ruleStrata_pairwise_lt (Δ : PDDLDomain) :
    (ruleStrata Δ).Pairwise (· < ·) := by
  unfold ruleStrata
  set L := eraseDupsEq (Δ.rules.map fun r => Δ.stratum r.head.pred)
  have hsorted : (L.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_insertionSort (· ≤ ·) L
  have hperm : (L.insertionSort (· ≤ ·)).Perm L := List.perm_insertionSort (· ≤ ·) L
  have hnodup : (L.insertionSort (· ≤ ·)).Nodup := hperm.nodup_iff.mpr (nodup_eraseDupsEq _)
  exact (hsorted.and hnodup).imp fun {a b} ⟨hle, hne⟩ => Nat.lt_of_le_of_ne hle hne

private theorem mem_ruleStrata_iff (Δ : PDDLDomain) (k : ℕ) :
    k ∈ ruleStrata Δ ↔ ∃ r ∈ Δ.rules, Δ.stratum r.head.pred = k := by
  unfold ruleStrata
  rw [(List.perm_insertionSort (· ≤ ·) _).mem_iff, mem_eraseDupsEq, List.mem_map]

private theorem foldl_evalOneStratumB_eq (t : PDDLTask) (P : ℕ) (U : List GroundAtom)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ t.objs.toFinset) →
      r.head.ground θ ∈ U)
    (hP : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ (ruleVarsList r).length ≤ P)
    (ks : List ℕ) (M0 : State) (hM0 : ∀ a ∈ M0, a ∈ U) :
    (∀ a ∈ ks.foldl (evalOneStratumB ((t, P), U)) M0, a ∈ U) ∧
    { a | a ∈ ks.foldl (evalOneStratumB ((t, P), U)) M0 } =
      ks.foldl (fun S k => OrderHom.lfp
        (stratumStep t.domain.rules t.domain.stratum k t.objs.toFinset S))
        { a | a ∈ M0 } := by
  induction ks generalizing M0 with
  | nil => exact ⟨hM0, rfl⟩
  | cons k ks ih =>
    simp only [List.foldl_cons]
    have hM1U : ∀ a ∈ evalOneStratumB ((t, P), U) M0 k, a ∈ U :=
      evalStratumStepB_subset_U t P U k M0 hM0 U.length
    have hM1Eq := evalOneStratumB_eq_lfp t P U k M0 hM0 hUrules hP
    obtain ⟨hU', hEq'⟩ := ih (evalOneStratumB ((t, P), U) M0 k) hM1U
    rw [hM1Eq] at hEq'
    exact ⟨hU', hEq'⟩

private theorem evalStrata_eq_foldl_sorted (R : DatalogProgram) (strat : PredSym → ℕ)
    (O : Finset ℕ) (base : Set GroundAtom) :
    ∀ (m : ℕ) (ks : List ℕ),
      ks.Pairwise (· < ·) →
      (∀ k, k ∈ ks ↔ k < m ∧ ∃ r ∈ R, strat r.head.pred = k) →
      ks.foldl (fun S k => OrderHom.lfp (stratumStep R strat k O S)) base =
        R.evalStrata strat O base m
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
      have hinitMem : ∀ k, k ∈ init ↔ k < m ∧ ∃ r ∈ R, strat r.head.pred = k := by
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
      rw [evalStrata_eq_foldl_sorted R strat O base m init hpwSplit.1 hinitMem]
      rfl
    · have hmem' : ∀ k, k ∈ ks ↔ k < m ∧ ∃ r ∈ R, strat r.head.pred = k := by
        intro k
        exact ⟨fun hk => ⟨by have ⟨hlt, _⟩ := (hmem k).mp hk; have : k ≠ m := fun h => hm (h ▸ hk)
                             omega,
          ((hmem k).mp hk).2⟩, fun ⟨hlt, hex⟩ => (hmem k).mpr ⟨by omega, hex⟩⟩
      have hnoRule : ∀ r ∈ R, strat r.head.pred ≠ m := fun r hr heq =>
        hm ((hmem m).mpr ⟨Nat.lt_succ_self m, r, hr, heq⟩)
      have hidle : OrderHom.lfp (stratumStep R strat m O (R.evalStrata strat O base m)) =
          R.evalStrata strat O base m := le_antisymm (OrderHom.lfp_le _ fun a ha => by
        rcases ha with h1 | ⟨r, hr, hst, _⟩
        · exact h1
        · exact absurd hst (hnoRule r hr)) (by rw [← OrderHom.map_lfp]; exact fun _ => Or.inl)
      rw [evalStrata_eq_foldl_sorted R strat O base m ks hpw hmem']
      exact hidle.symm

/-- `evalDatalogB` computes `t.derivedModel` exactly whenever `s ⊆ U`, `t.WellFormed`,
and `P` is large enough to cover all rule-variable groundings. -/
theorem evalDatalogB_iff_derivedModel (t : PDDLTask) (P : ℕ) (U : List GroundAtom) (s : State)
    (hwf : t.WellFormed)
    (hsU : ∀ a ∈ s, a ∈ U)
    (hUrules : ∀ r ∈ t.domain.rules, ∀ θ : ℕ → ℕ, (∀ v ∈ r.vars, θ v ∈ t.objs.toFinset) →
      r.head.ground θ ∈ U)
    (hP : ∀ r ∈ t.domain.rules, (eraseDupsEq t.objs).length ^ (ruleVarsList r).length ≤ P) :
    { a | a ∈ evalDatalogB t P U s } = t.derivedModel { a | a ∈ s } := by
  dsimp only [evalDatalogB, PDDLTask.derivedModel_def]
  have hM0U : ∀ a ∈ U.filter fun a => s.contains a, a ∈ U := fun _ ha => (List.mem_filter.mp ha).1
  have hM0Eq : { a | a ∈ U.filter fun a => s.contains a } = { a | a ∈ s } := by
    ext a; simp only [Set.mem_ofPred_eq, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hsU a h, h⟩⟩
  have hfold := (foldl_evalOneStratumB_eq t P U hUrules hP (ruleStrata t.domain)
    (U.filter fun a => s.contains a) hM0U).2
  rw [hM0Eq] at hfold; rw [hfold]
  apply evalStrata_eq_foldl_sorted t.domain.rules t.domain.stratum t.objs.toFinset { a | a ∈ s }
    t.domain.numStrata (ruleStrata t.domain) (ruleStrata_pairwise_lt t.domain)
  intro k; rw [mem_ruleStrata_iff]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨h ▸ hwf.1.2.2.2.1 r hr, r, hr, h⟩, fun ⟨_, hex⟩ => hex⟩

end Papers.arxiv_2203_09361
