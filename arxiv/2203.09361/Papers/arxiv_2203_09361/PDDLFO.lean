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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Full FO-Rule PDDL Equivalence and Polynomial-Time Translation (Definition 2)

This module establishes the equivalence between stratified Datalog¬ PDDL domains/tasks
(`PDDLDomain`, `PDDLTask`) and full FO-body stratified PDDL domains/tasks (`PDDLFODomain`,
`PDDLFOTask`) remarked in `preliminaries.tex:190`:
- `datalogRuleToFORule`, `datalogToFODomain`, `datalogTaskToFOTask`: polynomial-time translation
  of stratified Datalog¬ PDDL rules into stratified FO-body rules `P(x⃗) ← φ(x⃗)`.
- `datalogToFODomain_wellFormed`, `datalogTaskToFOTask_wellFormed`: well-formedness preservation.
- `datalogTaskToFOTask_derivedModel_eq`, `datalogTaskToFOTask_isPlan_iff`,
  `datalogTaskToFOTask_hasPlan_iff`: exact derived-model and plan equivalence.
- `poly_datalogTaskToFOTask`: polynomial-time computability `encPDDLTask → encPDDLFOTask`.
- `normDatalogToFODomain`: arity/signature-normalizing variant for arbitrary `PDDLDomain`s, used by
  `genericCompilationSchemeFO`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Variable Shifting and Direct Datalog¬-to-FO Translation -/

/-- Shift all variable indices in a `Term` by `+ n`. -/
@[expose]
def shiftTerm (n : ℕ) : Term → Term
  | .var v => .var (v + n)
  | .const c => .const c

/-- Shift all variable indices in an `Atom` by `+ n`. -/
@[expose]
def shiftAtom (n : ℕ) (a : Atom) : Atom :=
  ⟨a.pred, a.args.map (shiftTerm n)⟩

/-- Indexed list `[(0, x₀), ..., (k-1, x_{k-1})]` computed by bounded iteration. -/
@[expose]
def zipWithIdx {α : Type*} (l : List α) : List (ℕ × α) :=
  (List.range l.length).zip l

/-- Translate a `DatalogRule` into an equivalent `PDDLFORule` by binding `List.range n` in the
head (`n = r.head.args.length`), equating them with shifted head arguments, conjoining shifted
body literals, and existentially quantifying all shifted rule variables. -/
@[expose]
def datalogRuleToFORule (r : DatalogRule) : PDDLFORule :=
  let n := r.head.args.length
  let headVars := List.range n
  let eqs := (zipWithIdx r.head.args).map fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)
  let lits := r.body.map fun l =>
    if l.pos then FOFormula.atom (shiftAtom n l.atom)
    else FOFormula.not (FOFormula.atom (shiftAtom n l.atom))
  let matrix := FOFormula.bigAnd (eqs ++ lits)
  let vs := (ruleVarsList r).map (· + n)
  ⟨r.head.pred, headVars, vs.foldr FOFormula.ex matrix⟩

/-- Translate a `PDDLDomain` into a `PDDLFODomain` rule by rule. -/
@[expose]
def datalogToFODomain (Δ : PDDLDomain) : PDDLFODomain :=
  ⟨Δ.basePreds, Δ.derPreds, Δ.actions, Δ.rules.map datalogRuleToFORule, Δ.numStrata, Δ.strataTable⟩

/-- Translate a `PDDLTask` into a `PDDLFOTask`. -/
@[expose]
def datalogTaskToFOTask (t : PDDLTask) : PDDLFOTask :=
  ⟨datalogToFODomain t.domain, t.objs, t.init, t.goal⟩

/-! ### Syntactic Properties of `datalogRuleToFORule` -/

private theorem mem_foldr_union_iff' {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

theorem shiftTerm_consts (n : ℕ) (t : Term) : (shiftTerm n t).consts = t.consts := by
  cases t <;> rfl

theorem shiftAtom_consts (n : ℕ) (a : Atom) : (shiftAtom n a).consts = a.consts := by
  dsimp only [shiftAtom, Atom.consts_def]
  induction a.args with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.foldr_cons, shiftTerm_consts, ih]

theorem shiftTerm_vars (n : ℕ) (t : Term) :
    (shiftTerm n t).vars = (t.vars).image (· + n) := by
  cases t with
  | var v => simp [shiftTerm, Term.vars_eq1]
  | const c => simp [shiftTerm, Term.vars_eq2]

theorem shiftAtom_vars (n : ℕ) (a : Atom) :
    (shiftAtom n a).vars = a.vars.image (· + n) := by
  dsimp only [shiftAtom, Atom.vars_def]
  induction a.args with
  | nil => simp
  | cons t ts ih => simp [shiftTerm_vars, ih, Finset.image_union]

theorem freeVars_bigAnd (fs : List FOFormula) :
    (FOFormula.bigAnd fs).freeVars = fs.foldr (fun f acc => f.freeVars ∪ acc) ∅ := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.freeVars ∪ (FOFormula.bigAnd fs).freeVars = _
    rw [ih]; rfl

theorem consts_bigAnd (fs : List FOFormula) :
    (FOFormula.bigAnd fs).consts = fs.foldr (fun f acc => f.consts ∪ acc) ∅ := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.consts ∪ (FOFormula.bigAnd fs).consts = _
    rw [ih]; rfl

theorem preds_bigAnd (fs : List FOFormula) :
    (FOFormula.bigAnd fs).preds = fs.foldr (fun f acc => f.preds ∪ acc) ∅ := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.preds ∪ (FOFormula.bigAnd fs).preds = _
    rw [ih]; rfl

theorem nnfPredOccs_bigAnd (fs : List FOFormula) (pos : Bool) :
    (FOFormula.bigAnd fs).nnfPredOccs pos = fs.flatMap (fun f => f.nnfPredOccs pos) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.nnfPredOccs pos ++ (FOFormula.bigAnd fs).nnfPredOccs pos = _
    rw [ih]; rfl

theorem freeVars_foldr_ex (vs : List ℕ) (φ : FOFormula) :
    (vs.foldr FOFormula.ex φ).freeVars = φ.freeVars \ vs.toFinset := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldr_cons, List.toFinset_cons]
    change (vs.foldr FOFormula.ex φ).freeVars.erase v = _
    rw [ih]
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto

theorem consts_foldr_ex (vs : List ℕ) (φ : FOFormula) :
    (vs.foldr FOFormula.ex φ).consts = φ.consts := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldr_cons]
    change (vs.foldr FOFormula.ex φ).consts = _
    exact ih

theorem preds_foldr_ex (vs : List ℕ) (φ : FOFormula) :
    (vs.foldr FOFormula.ex φ).preds = φ.preds := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldr_cons]
    change (vs.foldr FOFormula.ex φ).preds = _
    exact ih

theorem nnfPredOccs_foldr_ex (vs : List ℕ) (φ : FOFormula) (pos : Bool) :
    (vs.foldr FOFormula.ex φ).nnfPredOccs pos = φ.nnfPredOccs pos := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldr_cons]
    change (vs.foldr FOFormula.ex φ).nnfPredOccs pos = _
    exact ih

theorem mem_zipWithIdx_iff {α : Type*} (l : List α) (i : ℕ) (x : α) :
    (i, x) ∈ zipWithIdx l ↔ ∃ hi : i < l.length, l[i] = x := by
  dsimp only [zipWithIdx]
  constructor
  · intro h
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_zip, List.length_range, min_self] at hk
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact ⟨hk, rfl⟩
  · rintro ⟨hi, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i, by simp [hi], ?_⟩
    simp

theorem mem_zipWithIdx {α : Type*} {l : List α} {p : ℕ × α} (hp : p ∈ zipWithIdx l) :
    p.1 < l.length ∧ p.2 ∈ l := by
  dsimp only [zipWithIdx] at hp
  have h1 := List.of_mem_zip hp
  exact ⟨List.mem_range.mp h1.1, h1.2⟩

private theorem datalogRuleToFORule_wf_aux (r : DatalogRule) (P : Finset PredSym)
    (hpreds : ∀ l ∈ r.body, l.atom.pred ∈ P) :
    let rf := datalogRuleToFORule r
    rf.headVars.length = r.head.args.length ∧
    rf.headVars.Nodup ∧
    rf.body.freeVars ⊆ rf.headVars.toFinset ∧
    rf.body.preds ⊆ P ∧
    rf.consts = r.consts ∧
    (∀ qb ∈ rf.body.nnfPredOccs true, ∃ l ∈ r.body, qb = (l.atom.pred, l.pos)) := by
  intro rf
  refine ⟨List.length_range, List.nodup_range, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [rf, datalogRuleToFORule] at hx ⊢
    rw [freeVars_foldr_ex, Finset.mem_sdiff, freeVars_bigAnd, mem_foldr_union_iff'] at hx
    rcases hx with ⟨⟨f, hf, hfx⟩, hnx⟩
    simp only [List.mem_append, List.mem_map] at hf
    rcases hf with ⟨⟨i, t⟩, hit, rfl⟩ | ⟨l, hl, rfl⟩
    · have hi := (mem_zipWithIdx hit).1
      have ht := (mem_zipWithIdx hit).2
      change x ∈ ({i} ∪ (shiftTerm r.head.args.length t).vars) at hfx
      rw [Finset.mem_union, Finset.mem_singleton, shiftTerm_vars, Finset.mem_image] at hfx
      rcases hfx with rfl | ⟨v, hv, rfl⟩
      · exact List.mem_toFinset.mpr (List.mem_range.mpr hi)
      · exfalso; apply hnx
        simp only [List.mem_toFinset, List.mem_map, mem_ruleVarsList, DatalogRule.vars_def,
          Finset.mem_union]
        refine ⟨v, Or.inl ?_, rfl⟩
        rw [Atom.vars_def, mem_foldr_union_iff']
        exact ⟨t, ht, hv⟩
    · exfalso; apply hnx
      simp only [List.mem_toFinset, List.mem_map, mem_ruleVarsList, DatalogRule.vars_def,
        Finset.mem_union]
      by_cases hpos : l.pos = true
      · simp only [hpos, ↓reduceIte] at hfx
        change x ∈ (shiftAtom r.head.args.length l.atom).vars at hfx
        rw [shiftAtom_vars, Finset.mem_image] at hfx
        obtain ⟨v, hv, rfl⟩ := hfx
        refine ⟨v, Or.inr ?_, rfl⟩
        rw [mem_foldr_union_iff']
        exact ⟨l, hl, hv⟩
      · have hpf : l.pos = false := Bool.eq_false_iff.mpr hpos
        simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hfx
        change x ∈ (shiftAtom r.head.args.length l.atom).vars at hfx
        rw [shiftAtom_vars, Finset.mem_image] at hfx
        obtain ⟨v, hv, rfl⟩ := hfx
        refine ⟨v, Or.inr ?_, rfl⟩
        rw [mem_foldr_union_iff']
        exact ⟨l, hl, hv⟩
  · intro p hp
    dsimp only [rf, datalogRuleToFORule] at hp
    rw [preds_foldr_ex, preds_bigAnd, mem_foldr_union_iff'] at hp
    obtain ⟨f, hf, hpf⟩ := hp
    simp only [List.mem_append, List.mem_map] at hf
    rcases hf with ⟨⟨i, t⟩, _, rfl⟩ | ⟨l, hl, rfl⟩
    · simp [FOFormula.preds_eq4] at hpf
    · cases hpos : l.pos
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hpf
        change p ∈ ({l.atom.pred} : Finset PredSym) at hpf
        rw [Finset.mem_singleton] at hpf; subst hpf; exact hpreds l hl
      · simp only [hpos, ↓reduceIte] at hpf
        change p ∈ ({l.atom.pred} : Finset PredSym) at hpf
        rw [Finset.mem_singleton] at hpf; subst hpf; exact hpreds l hl
  · ext c
    rw [PDDLFORule.consts_def]
    dsimp only [rf, datalogRuleToFORule]
    rw [consts_foldr_ex, consts_bigAnd, mem_foldr_union_iff',
      DatalogRule.consts_def, Finset.mem_union]
    constructor
    · rintro ⟨f, hf, hcf⟩
      simp only [List.mem_append, List.mem_map] at hf
      rcases hf with ⟨⟨i, t⟩, hit, rfl⟩ | ⟨l, hl, rfl⟩
      · have ht := (mem_zipWithIdx hit).2
        change c ∈ (∅ ∪ (shiftTerm r.head.args.length t).consts) at hcf
        rw [Finset.empty_union, shiftTerm_consts] at hcf
        left; rw [Atom.consts_def, mem_foldr_union_iff']; exact ⟨t, ht, hcf⟩
      · right; rw [mem_foldr_union_iff']; refine ⟨l, hl, ?_⟩
        cases hpos : l.pos
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hcf
          change c ∈ (shiftAtom r.head.args.length l.atom).consts at hcf
          rwa [shiftAtom_consts] at hcf
        · simp only [hpos, ↓reduceIte] at hcf
          change c ∈ (shiftAtom r.head.args.length l.atom).consts at hcf
          rwa [shiftAtom_consts] at hcf
    · rintro (hc | hc)
      · rw [Atom.consts_def, mem_foldr_union_iff'] at hc
        obtain ⟨t, ht, hct⟩ := hc
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ht
        refine ⟨.eq (.var i) (shiftTerm r.head.args.length t), ?_, ?_⟩
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨(i, t), ?_, rfl⟩)
          exact (mem_zipWithIdx_iff _ _ _).mpr ⟨hi, hget⟩
        · change c ∈ (∅ ∪ (shiftTerm r.head.args.length t).consts)
          rw [Finset.empty_union, shiftTerm_consts]; exact hct
      · rw [mem_foldr_union_iff'] at hc
        obtain ⟨l, hl, hcl⟩ := hc
        refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), ?_⟩
        cases hpos : l.pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change c ∈ (shiftAtom r.head.args.length l.atom).consts
          rwa [shiftAtom_consts]
        · simp only [↓reduceIte]
          change c ∈ (shiftAtom r.head.args.length l.atom).consts
          rwa [shiftAtom_consts]
  · intro qb hqb
    dsimp only [rf, datalogRuleToFORule] at hqb
    rw [nnfPredOccs_foldr_ex, nnfPredOccs_bigAnd, List.mem_flatMap] at hqb
    obtain ⟨f, hf, hqf⟩ := hqb
    simp only [List.mem_append, List.mem_map] at hf
    rcases hf with ⟨⟨i, t⟩, _, rfl⟩ | ⟨l, hl, rfl⟩
    · simp [FOFormula.nnfPredOccs_eq4] at hqf
    · refine ⟨l, hl, ?_⟩
      cases hpos : l.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte,
        FOFormula.nnfPredOccs_eq3, FOFormula.nnfPredOccs_eq5, List.mem_singleton] at hqf
      · exact hqf
      · exact hqf

/-- `datalogToFODomain` preserves well-formedness when rule heads have matching arity and body
predicates lie in `Δ.basePreds ++ Δ.derPreds`. -/
theorem datalogToFODomain_wellFormed (Δ : PDDLDomain) (hwf : Δ.WellFormed)
    (har : ∀ r ∈ Δ.rules, r.head.args.length = r.head.pred.arity)
    (hbody : ∀ r ∈ Δ.rules, ∀ l ∈ r.body, l.atom.pred ∈ Δ.basePreds ++ Δ.derPreds) :
    (datalogToFODomain Δ).WellFormed := by
  refine ⟨hwf.1, hwf.2.1, fun rf hrf => ?_⟩
  simp only [datalogToFODomain, List.mem_map] at hrf
  obtain ⟨r, hr, rfl⟩ := hrf
  obtain ⟨_, hnd, hfv, hpreds, _, hoccs⟩ := datalogRuleToFORule_wf_aux r
    (Δ.basePreds ++ Δ.derPreds).toFinset (fun l hl => List.mem_toFinset.mpr (hbody r hr l hl))
  have hstr : ∀ p, (datalogToFODomain Δ).stratum p = Δ.stratum p := fun _ => rfl
  refine ⟨hwf.2.2.1 r hr, ?_, hnd, hfv, hpreds, ?_, ?_⟩
  · dsimp only [datalogRuleToFORule]; simp [har r hr]
  · exact hwf.2.2.2.1 r hr
  · intro qb hqb
    obtain ⟨l, hl, rfl⟩ := hoccs qb hqb
    rw [hstr, hstr]
    cases hpos : l.pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hwf.2.2.2.2.2 r hr l hl hpos
    · simp only [↓reduceIte]
      exact hwf.2.2.2.2.1 r hr l hl hpos

/-- `datalogTaskToFOTask` preserves well-formedness under matching rule head arities and known
body predicates. -/
theorem datalogTaskToFOTask_wellFormed (t : PDDLTask) (hwf : t.WellFormed)
    (har : ∀ r ∈ t.domain.rules, r.head.args.length = r.head.pred.arity)
    (hbody : ∀ r ∈ t.domain.rules, ∀ l ∈ r.body,
      l.atom.pred ∈ t.domain.basePreds ++ t.domain.derPreds) :
    (datalogTaskToFOTask t).WellFormed := by
  refine ⟨datalogToFODomain_wellFormed t.domain hwf.1 har hbody, fun rf hrf => ?_,
    hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  simp only [datalogTaskToFOTask, datalogToFODomain, List.mem_map] at hrf
  obtain ⟨r, hr, rfl⟩ := hrf
  have hc := (datalogRuleToFORule_wf_aux r (t.domain.basePreds ++ t.domain.derPreds).toFinset
    (fun l hl => List.mem_toFinset.mpr (hbody r hr l hl))).2.2.2.2.1
  rw [hc]
  exact fun x hx => hwf.2.1
    (by rw [DatalogProgram.consts_def, mem_foldr_union_iff']; exact ⟨r, hr, hx⟩)

/-! ### Semantic Equivalence of `datalogTaskToFOTask` -/

private theorem eval_shiftTerm (n : ℕ) (θ σ : ℕ → ℕ) (t : Term) :
    (shiftTerm n t).eval (fun x => if x < n then θ x else σ (x - n)) = t.eval σ := by
  cases t with
  | var v =>
    simp only [shiftTerm, Term.eval_eq1]
    split_ifs with h
    · omega
    · exact congrArg σ (Nat.add_sub_cancel v n)
  | const c => rfl

private theorem ground_shiftAtom (n : ℕ) (θ σ : ℕ → ℕ) (a : Atom) :
    (shiftAtom n a).ground (fun x => if x < n then θ x else σ (x - n)) = a.ground σ := by
  dsimp only [shiftAtom, Atom.ground_def]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _; exact eval_shiftTerm n θ σ t

theorem evalCW_bigAnd (O : Finset ℕ) (M : Set GroundAtom) (θ : ℕ → ℕ)
    (fs : List FOFormula) :
    (FOFormula.bigAnd fs).evalCW O M θ ↔ ∀ f ∈ fs, f.evalCW O M θ := by
  induction fs with
  | nil => simp [FOFormula.bigAnd_def, FOFormula.evalCW_eq1]
  | cons f fs ih =>
    change (f.evalCW O M θ ∧ (FOFormula.bigAnd fs).evalCW O M θ) ↔ _
    rw [ih]
    simp only [List.mem_cons, forall_eq_or_imp]

private theorem evalCW_congr_freeVars (O : Finset ℕ) (M : Set GroundAtom) (φ : FOFormula)
    {ν₁ ν₂ : ℕ → ℕ} (h : ∀ x ∈ φ.freeVars, ν₁ x = ν₂ x) :
    φ.evalCW O M ν₁ ↔ φ.evalCW O M ν₂ := by
  induction φ generalizing ν₁ ν₂ with
  | top | bot => exact Iff.rfl
  | atom a =>
    simp only [FOFormula.evalCW_eq3]
    have ha : a.ground ν₁ = a.ground ν₂ := by
      dsimp only [Atom.ground_def]; congr 1
      apply List.map_congr_left
      intro t ht
      cases t with
      | const _ => rfl
      | var v =>
        exact h v (by
          rw [FOFormula.freeVars_eq3, Atom.vars_def, mem_foldr_union_iff']
          exact ⟨.var v, ht, by simp [Term.vars_eq1]⟩)
    rw [ha]
  | eq t₁ t₂ =>
    simp only [FOFormula.evalCW_eq4]
    have ht : ∀ t : Term, t.vars ⊆ (FOFormula.eq t₁ t₂).freeVars → t.eval ν₁ = t.eval ν₂ := by
      intro t hsub; cases t with
      | const _ => rfl
      | var v => exact h v (hsub (by simp [Term.vars_eq1]))
    rw [ht t₁ Finset.subset_union_left, ht t₂ Finset.subset_union_right]
  | not φ ih =>
    simp only [FOFormula.evalCW_eq5]
    exact not_congr (ih h)
  | and φ ψ ih1 ih2 =>
    simp only [FOFormula.evalCW_eq6]
    exact and_congr
      (ih1 fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    simp only [FOFormula.evalCW_eq7]
    exact or_congr
      (ih1 fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 fun x hx => h x (Finset.mem_union_right _ hx))
  | ex v φ ih =>
    simp only [FOFormula.evalCW_eq8]
    refine exists_congr fun o => and_congr Iff.rfl (ih fun x hx => ?_)
    by_cases hxv : x = v
    · subst hxv; simp
    · simp only [Function.update_of_ne hxv]; exact h x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
  | all v φ ih =>
    simp only [FOFormula.evalCW_eq9]
    refine forall_congr' fun o => imp_congr Iff.rfl (ih fun x hx => ?_)
    by_cases hxv : x = v
    · subst hxv; simp
    · simp only [Function.update_of_ne hxv]; exact h x (Finset.mem_erase.mpr ⟨hxv, hx⟩)

theorem evalCW_foldr_ex (O : Finset ℕ) (M : Set GroundAtom) (ws : List ℕ)
    (φ : FOFormula) (θ : ℕ → ℕ) :
    (ws.foldr FOFormula.ex φ).evalCW O M θ ↔
      ∃ σ : ℕ → ℕ, (∀ w ∈ ws, σ w ∈ O) ∧ (∀ w, w ∉ ws → σ w = θ w) ∧ φ.evalCW O M σ := by
  induction ws generalizing θ with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      not_false_eq_true, true_and]
    exact ⟨fun h => ⟨θ, fun _ _ => rfl, h⟩, fun ⟨σ, hσ, hφ⟩ => by
      have : σ = θ := funext fun w => hσ w trivial; subst this; exact hφ⟩
  | cons w ws ih =>
    simp only [List.foldr_cons, FOFormula.evalCW_eq8]
    constructor
    · rintro ⟨o, ho, hrec⟩
      obtain ⟨σ, hσ1, hσ2, hφ⟩ := (ih (Function.update θ w o)).mp hrec
      refine ⟨σ, fun u hu => ?_, fun u hu => ?_, hφ⟩
      · rcases List.mem_cons.mp hu with rfl | hus
        · by_cases huw : u ∈ ws
          · exact hσ1 u huw
          · rw [hσ2 u huw, Function.update_self]; exact ho
        · exact hσ1 u hus
      · have hne : u ≠ w := fun h => hu (h ▸ List.mem_cons_self)
        have hnw : u ∉ ws := fun h => hu (List.mem_cons_of_mem _ h)
        rw [hσ2 u hnw, Function.update_of_ne hne]
    · rintro ⟨σ, hσ1, hσ2, hφ⟩
      refine ⟨σ w, hσ1 w List.mem_cons_self, (ih (Function.update θ w (σ w))).mpr ?_⟩
      refine ⟨σ, fun u hu => hσ1 u (List.mem_cons_of_mem _ hu), fun u hu => ?_, hφ⟩
      by_cases huw : u = w
      · subst huw; simp
      · rw [Function.update_of_ne huw]
        exact hσ2 u (fun h => by rcases List.mem_cons.mp h with rfl | h' <;> contradiction)

private theorem evalCW_datalogRuleToFORule (r : DatalogRule) (O : Finset ℕ)
    (Mprev M : Set GroundAtom) (stratum : PredSym → ℕ) (k : ℕ)
    (hsub : Mprev ⊆ M)
    (hgood : ∀ x ∈ M, stratum x.pred < k → x ∈ Mprev)
    (hstr_neg : ∀ l ∈ r.body, l.pos = false → stratum l.atom.pred < k)
    (θ : ℕ → ℕ) :
    (datalogRuleToFORule r).body.evalCW O
        { x | if stratum x.pred < k then x ∈ Mprev else x ∈ M } θ ↔
      ∃ σ : ℕ → ℕ, (∀ v ∈ r.vars, σ v ∈ O) ∧
        (r.head.ground σ).args = (List.range r.head.args.length).map θ ∧
        (∀ l ∈ r.body, l.holdsAt Mprev M σ) := by
  have hM_eq : { x | if stratum x.pred < k then x ∈ Mprev else x ∈ M } = M := by
    ext x
    simp only [Set.mem_ofPred_eq]
    split_ifs with hlt
    · exact ⟨fun hx => hsub hx, fun hx => hgood x hx hlt⟩
    · exact Iff.rfl
  rw [hM_eq]
  dsimp only [datalogRuleToFORule]
  set n := r.head.args.length
  rw [evalCW_foldr_ex]
  constructor
  · rintro ⟨τ, hτO, hτout, hmat⟩
    rw [evalCW_bigAnd] at hmat
    refine ⟨fun v => τ (v + n), fun v hv => ?_, ?_, fun l hl => ?_⟩
    · exact hτO (v + n) (List.mem_map.mpr ⟨v, (mem_ruleVarsList r v).mpr hv, rfl⟩)
    · dsimp only [Atom.ground_def]
      refine List.ext_getElem (by simp [n]) fun i hi1 hi2 => ?_
      have hi : i < r.head.args.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      have hit : (i, r.head.args[i]) ∈ zipWithIdx r.head.args :=
        (mem_zipWithIdx_iff _ _ _).mpr ⟨hi, rfl⟩
      have heq := hmat (.eq (.var i) (shiftTerm n r.head.args[i]))
        (List.mem_append_left _ (List.mem_map.mpr ⟨(i, r.head.args[i]), hit, rfl⟩))
      simp only [FOFormula.evalCW_eq4, Term.eval_eq1] at heq
      have hτi : τ i = θ i := hτout i (by
        simp only [List.mem_map]; rintro ⟨v, _, hv⟩; omega)
      have hsh : (shiftTerm n r.head.args[i]).eval τ =
          r.head.args[i].eval (fun v => τ (v + n)) := by
        cases r.head.args[i] <;> simp [shiftTerm, Term.eval_eq1, Term.eval_eq2]
      rw [← hsh, ← heq, hτi]
    · have hfl := hmat _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
      have hsh : (shiftAtom n l.atom).ground τ = l.atom.ground (fun v => τ (v + n)) := by
        dsimp only [shiftAtom, Atom.ground_def]; rw [List.map_map]
        congr 1; apply List.map_congr_left; intro t _
        cases t <;> simp [shiftTerm, Term.eval_eq1, Term.eval_eq2]
      rw [Literal.holdsAt_def]
      cases hpos : l.pos
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW_eq5,
          FOFormula.evalCW_eq3, hsh] at hfl ⊢
        exact fun hx => hfl (hsub hx)
      · simp only [hpos, ↓reduceIte, FOFormula.evalCW_eq3, hsh] at hfl ⊢
        exact hfl
  · rintro ⟨σ, hσO, hhead, hbody⟩
    classical
    let ws := (ruleVarsList r).map (· + n)
    let τ : ℕ → ℕ := fun x => if x ∈ ws then σ (x - n) else θ x
    refine ⟨τ, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · simp only [List.mem_map, mem_ruleVarsList] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hmem : v + n ∈ ws := List.mem_map.mpr ⟨v, (mem_ruleVarsList r v).mpr hv, rfl⟩
      simp only [τ, hmem, ↓reduceIte, Nat.add_sub_cancel]
      exact hσO v hv
    · dsimp only [τ]; split_ifs with hmem
      · exact absurd hmem hw
      · rfl
    · have hτ_lt : ∀ i, i < n → τ i = θ i := fun i hi => by
        have hni : i ∉ ws := by simp only [ws, List.mem_map]; rintro ⟨v, _, hv⟩; omega
        simp [τ, hni]
      have hτ_term : ∀ t : Term, t.vars ⊆ r.vars → (shiftTerm n t).eval τ = t.eval σ := by
        intro t ht
        cases t with
        | const _ => rfl
        | var v =>
          have hv : v ∈ r.vars := ht (by simp [Term.vars_eq1])
          have hmem : v + n ∈ ws := List.mem_map.mpr ⟨v, (mem_ruleVarsList r v).mpr hv, rfl⟩
          simp [shiftTerm, τ, hmem, Term.eval_eq1]
      have hτ_atom : ∀ a : Atom, a.vars ⊆ r.vars → (shiftAtom n a).ground τ = a.ground σ := by
        intro a ha
        dsimp only [shiftAtom, Atom.ground_def]; rw [List.map_map]; congr 1
        apply List.map_congr_left; intro t ht
        apply hτ_term t
        intro v hv; apply ha
        rw [Atom.vars_def, mem_foldr_union_iff']; exact ⟨t, ht, hv⟩
      rw [evalCW_bigAnd]
      intro f hf
      simp only [List.mem_append, List.mem_map] at hf
      rcases hf with ⟨⟨i, t⟩, hit, rfl⟩ | ⟨l, hl, rfl⟩
      · have hi := (mem_zipWithIdx hit).1
        have ht := (mem_zipWithIdx hit).2
        have hget := (mem_zipWithIdx_iff r.head.args i t).mp hit
        have htv : t.vars ⊆ r.vars := fun v hv => by
          rw [DatalogRule.vars_def, Finset.mem_union]; left
          rw [Atom.vars_def, mem_foldr_union_iff']; exact ⟨t, ht, hv⟩
        simp only [FOFormula.evalCW_eq4, Term.eval_eq1, hτ_lt i hi, hτ_term t htv]
        have hcon := congrArg (fun xs => xs[i]?) hhead
        rw [Atom.ground_def, List.getElem?_map, List.getElem?_eq_getElem hget.1, hget.2,
          Option.map_some, List.getElem?_map, List.getElem?_range hi, Option.map_some] at hcon
        exact (Option.some.inj hcon).symm
      · have hlv : l.atom.vars ⊆ r.vars := fun v hv => by
          rw [DatalogRule.vars_def, Finset.mem_union]; right
          rw [mem_foldr_union_iff']; exact ⟨l, hl, hv⟩
        have hbl := hbody l hl
        rw [Literal.holdsAt_def] at hbl
        cases hpos : l.pos
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW_eq5,
            FOFormula.evalCW_eq3, hτ_atom l.atom hlv] at hbl ⊢
          have hlt := hstr_neg l hl hpos
          exact fun hx => hbl (hgood _ hx hlt)
        · simp only [hpos, ↓reduceIte, FOFormula.evalCW_eq3, hτ_atom l.atom hlv] at hbl ⊢
          exact hbl

private theorem evalFOStrata_datalogToFODomain_eq (Δ : PDDLDomain)
    (hwf : Δ.WellFormed) (O : Finset ℕ) (hconsts : Δ.rules.consts ⊆ O)
    (base : Set GroundAtom) :
    ∀ k, evalFOStrata (datalogToFODomain Δ).rules (datalogToFODomain Δ).stratum O base k =
      Δ.rules.evalStrata Δ.stratum O base k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change OrderHom.lfp (stratumFOStep (datalogToFODomain Δ).rules (datalogToFODomain Δ).stratum
        k O (evalFOStrata (datalogToFODomain Δ).rules (datalogToFODomain Δ).stratum O base k)) =
      OrderHom.lfp (stratumStep Δ.rules Δ.stratum k O (Δ.rules.evalStrata Δ.stratum O base k))
    rw [ih]
    set Mprev := Δ.rules.evalStrata Δ.stratum O base k
    set T := stratumFOStep (datalogToFODomain Δ).rules (datalogToFODomain Δ).stratum k O Mprev
    set D := stratumStep Δ.rules Δ.stratum k O Mprev
    let Good : Set GroundAtom := { x | x ∈ Mprev ∨ Δ.stratum x.pred = k }
    have hT_good : T Good ≤ Good := by
      rintro a (ha | ⟨rf, hrf, hstr, _, θ, _, _, rfl⟩)
      · exact Or.inl ha
      · right
        simp only [datalogToFODomain, List.mem_map] at hrf
        obtain ⟨r, _, rfl⟩ := hrf
        exact hstr
    have hD_good : D Good ≤ Good := by
      rintro a (ha | ⟨r, _, hstr, _, _, _, rfl⟩)
      · exact Or.inl ha
      · exact Or.inr hstr
    have hLT_good : OrderHom.lfp T ⊆ Good := OrderHom.lfp_le T hT_good
    have hLD_good : OrderHom.lfp D ⊆ Good := OrderHom.lfp_le D hD_good
    have hMprev_LT : Mprev ⊆ OrderHom.lfp T := by
      intro x hx
      rw [← OrderHom.map_lfp T]
      exact Or.inl hx
    have hMprev_LD : Mprev ⊆ OrderHom.lfp D := by
      intro x hx
      rw [← OrderHom.map_lfp D]
      exact Or.inl hx
    have hTD_eq : ∀ M : Set GroundAtom, Mprev ⊆ M → M ⊆ Good → T M = D M := by
      intro M hsub hMgood
      have hgood : ∀ x ∈ M, Δ.stratum x.pred < k → x ∈ Mprev := by
        intro x hx hlt
        rcases hMgood hx with hm | heq
        · exact hm
        · omega
      ext a
      simp only [T, D, stratumFOStep_def, stratumStep_def, Set.mem_union, Set.mem_ofPred_eq]
      apply or_congr_right
      simp only [datalogToFODomain, List.mem_map]
      constructor
      · rintro ⟨rf, ⟨r, hr, rfl⟩, hstr, _, θ, hθO, hbody, rfl⟩
        have hev := (evalCW_datalogRuleToFORule r O Mprev M Δ.stratum k hsub hgood
          (fun l hl hn => hstr ▸ hwf.2.2.2.2.2 r hr l hl hn) θ).mp hbody
        obtain ⟨σ, hσO, hhead, hbody_d⟩ := hev
        refine ⟨r, hr, hstr, σ, hσO, hbody_d, ?_⟩
        dsimp only [datalogRuleToFORule]
        simp only [Atom.ground_def] at hhead ⊢
        exact congrArg (GroundAtom.mk r.head.pred) hhead.symm
      · rintro ⟨r, hr, hstr, σ, hσO, hbody_d, rfl⟩
        have hocc : ∀ qb ∈ (datalogRuleToFORule r).body.nnfPredOccs true,
            if qb.2 then Δ.stratum qb.1 ≤ k else Δ.stratum qb.1 < k := by
          intro qb hqb
          have h := (datalogRuleToFORule_wf_aux r ((r.body.map fun l => l.atom.pred).toFinset)
            (fun l hl => List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))).2.2.2.2.2 qb
            hqb
          obtain ⟨l, hl, rfl⟩ := h
          cases hpos : l.pos
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have := hwf.2.2.2.2.2 r hr l hl hpos
            rwa [hstr] at this
          · simp only [↓reduceIte]
            have := hwf.2.2.2.2.1 r hr l hl hpos
            rwa [hstr] at this
        let θ : ℕ → ℕ := fun i =>
          if hi : i < r.head.args.length then (r.head.args[i]).eval σ else 0
        have hhead : (r.head.ground σ).args = (List.range r.head.args.length).map θ := by
          dsimp only [Atom.ground_def]
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_range]
          simp only [List.length_map] at hi1
          simp only [θ, hi1, ↓reduceDIte]
        have hbody_fo := (evalCW_datalogRuleToFORule r O Mprev M Δ.stratum k hsub hgood
          (fun l hl hn => hstr ▸ hwf.2.2.2.2.2 r hr l hl hn) θ).mpr ⟨σ, hσO, hhead, hbody_d⟩
        refine ⟨datalogRuleToFORule r, ⟨r, hr, rfl⟩, hstr, hocc, θ, ?_, hbody_fo, ?_⟩
        · intro v hv
          dsimp only [datalogRuleToFORule] at hv
          rw [List.mem_range] at hv
          simp only [θ, hv, ↓reduceDIte]
          have hvs : r.head.args[v].vars ⊆ r.vars := fun x hx => by
            rw [DatalogRule.vars_def, Finset.mem_union]; left
            rw [Atom.vars_def, mem_foldr_union_iff']
            exact ⟨r.head.args[v], List.getElem_mem hv, hx⟩
          cases ht : r.head.args[v] with
          | var x => exact hσO x (hvs (by rw [ht]; simp [Term.vars_eq1]))
          | const c =>
            rw [Term.eval_eq2]
            apply hconsts
            rw [DatalogProgram.consts_def, mem_foldr_union_iff']
            refine ⟨r, hr, ?_⟩
            rw [DatalogRule.consts_def, Finset.mem_union]; left
            rw [Atom.consts_def, mem_foldr_union_iff']
            exact ⟨r.head.args[v], List.getElem_mem hv, by rw [ht]; simp [Term.consts_eq2]⟩
        · dsimp only [datalogRuleToFORule]
          simp only [Atom.ground_def] at hhead ⊢
          exact congrArg (GroundAtom.mk r.head.pred) hhead
    refine le_antisymm ?_ ?_
    · apply OrderHom.lfp_le T
      rw [hTD_eq _ hMprev_LD hLD_good, OrderHom.map_lfp D]
    · apply OrderHom.lfp_le D
      rw [← hTD_eq _ hMprev_LT hLT_good, OrderHom.map_lfp T]

/-- Exact `derivedModel` agreement between `datalogTaskToFOTask t` and `t`. -/
theorem datalogTaskToFOTask_derivedModel_eq (t : PDDLTask) (hwf : t.WellFormed)
    (s : Set GroundAtom) :
    (datalogTaskToFOTask t).derivedModel s = t.derivedModel s :=
  evalFOStrata_datalogToFODomain_eq t.domain hwf.1 t.objs.toFinset hwf.2.1 s t.domain.numStrata

/-- Exact plan equivalence between `datalogTaskToFOTask t` and `t`. -/
theorem datalogTaskToFOTask_isPlan_iff (t : PDDLTask) (hwf : t.WellFormed)
    (π : List PDDLGroundStep) :
    (datalogTaskToFOTask t).IsPlan π ↔ t.IsPlan π := by
  have hder : ∀ s, (datalogTaskToFOTask t).derivedModel s = t.derivedModel s :=
    datalogTaskToFOTask_derivedModel_eq t hwf
  have hder' : ∀ s, evalFOStrata (datalogToFODomain t.domain).rules
      (datalogToFODomain t.domain).stratum t.objs.toFinset s
      (datalogToFODomain t.domain).numStrata = t.derivedModel s := hder
  have hexec : ∀ π s s',
      (datalogTaskToFOTask t).Executes s π s' ↔ t.Executes s π s' := by
    intro π; induction π with
    | nil => intro s s'; rfl
    | cons g rest ih =>
      intro s s'
      have happ : (datalogTaskToFOTask t).Applicable s g ↔ t.Applicable s g := by
        change g.action ∈ t.domain.actions ∧ g.args.length = g.action.params.length ∧
            (∀ o ∈ g.args, o ∈ t.objs.toFinset) ∧ g.action.pre.evalCW t.objs.toFinset
              ((datalogTaskToFOTask t).derivedModel s)
              (assignParams g.action.params g.args fun _ => 0) ↔
            t.Applicable s g
        rw [hder]; rfl
      have happly : (datalogTaskToFOTask t).apply s g = t.apply s g := by
        ext α
        simp only [PDDLFOTask.apply_def, PDDLTask.apply_def, PDDLFOTask.EffectFires_def,
          PDDLTask.EffectFires_def, PDDLFOTask.derivedModel_def, datalogTaskToFOTask]
        rw [hder']
      refine and_congr happ ?_
      rw [happly]; exact ih _ _
  simp only [PDDLFOTask.IsPlan_def, PDDLTask.IsPlan_def, PDDLFOTask.derivedModel_def,
    datalogTaskToFOTask]
  exact exists_congr fun s' => and_congr (hexec π _ s') (by rw [hder'])

/-- Exact plan-existence equivalence between `datalogTaskToFOTask t` and `t`. -/
theorem datalogTaskToFOTask_hasPlan_iff (t : PDDLTask) (hwf : t.WellFormed) :
    (datalogTaskToFOTask t).HasPlan ↔ t.HasPlan :=
  exists_congr (datalogTaskToFOTask_isPlan_iff t hwf)

/-! ### Polynomial-Time Computability of `datalogTaskToFOTask` -/

private theorem poly_predSym_arity :
    ComputableInPolyTime PredSym.arity encPredSym encNat :=
  ((ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.of_eq (f := fun p : PredSym => (p.id, p.arity))
      (encIn := encPredSym) (encOut := encPair encNat encNat) fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem poly_predSym_id :
    ComputableInPolyTime PredSym.id encPredSym encNat :=
  ((ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.of_eq (f := fun p : PredSym => (p.id, p.arity))
      (encIn := encPredSym) (encOut := encPair encNat encNat) fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem poly_term_var :
    ComputableInPolyTime Term.var encNat encTerm :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false])
    (ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl)
  ).of_enc_eq fun _ => rfl

private theorem poly_shiftTerm :
    ComputableInPolyTime (fun p : ℕ × Term => shiftTerm p.1 p.2)
      (encPair encNat encTerm) encTerm := by
  let eIn := encPair encNat encTerm
  have hn := ComputableInPolyTime.fst encNat encTerm
  have ht := ComputableInPolyTime.snd encNat encTerm
  have hvar : ComputableInPolyTime (fun p : ℕ × Term => Term.var (termPayload p.2 + p.1))
      eIn encTerm :=
    poly_term_var.comp (ComputableInPolyTime.binary_add' (poly_termPayload.comp ht) hn)
  have hite := ComputableInPolyTime.ite (poly_termIsConst.comp ht) ht hvar
  exact hite.of_enc_eq fun ⟨n, t⟩ => by cases t <;> rfl

private theorem poly_shiftAtom :
    ComputableInPolyTime (fun p : ℕ × Atom => shiftAtom p.1 p.2)
      (encPair encNat encAtom) encAtom := by
  let eIn := encPair encNat encAtom
  have hn := ComputableInPolyTime.fst encNat encAtom
  have ha := ComputableInPolyTime.snd encNat encAtom
  have hpred := poly_atom_pred.comp ha
  have hargs := ComputableInPolyTime.mapWith poly_shiftTerm hn (poly_atom_args.comp ha)
  exact ((ComputableInPolyTime.of_eq
    (f := fun q : PredSym × List Term => Atom.mk q.1 q.2)
    (encIn := encPair encPredSym (encList encTerm)) (encOut := encAtom) fun _ => rfl).comp
    (hpred.prod hargs)).of_enc_eq fun _ => rfl

private theorem poly_fo_atom :
    ComputableInPolyTime FOFormula.atom encAtom encFOFormula :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, false, true, false])
    (ComputableInPolyTime.of_eq (f := encAtom) (encIn := encAtom) (encOut := encBits)
      fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem poly_fo_eq :
    ComputableInPolyTime (fun p : Term × Term => FOFormula.eq p.1 p.2)
      (encPair encTerm encTerm) encFOFormula :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, false, true, true])
    (ComputableInPolyTime.of_eq (f := encPair encTerm encTerm)
      (encIn := encPair encTerm encTerm) (encOut := encBits) fun _ => rfl)
  ).of_enc_eq fun _ => rfl

private theorem poly_fo_not :
    ComputableInPolyTime FOFormula.not encFOFormula encFOFormula :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, true, false, false])
    (ComputableInPolyTime.of_eq (f := encFOFormula) (encIn := encFOFormula) (encOut := encBits)
      fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem poly_fo_and :
    ComputableInPolyTime (fun p : FOFormula × FOFormula => FOFormula.and p.1 p.2)
      (encPair encFOFormula encFOFormula) encFOFormula :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, true, false, true])
    (ComputableInPolyTime.of_eq (f := encPair encFOFormula encFOFormula)
      (encIn := encPair encFOFormula encFOFormula) (encOut := encBits) fun _ => rfl)
  ).of_enc_eq fun _ => rfl

private theorem poly_fo_ex :
    ComputableInPolyTime (fun p : ℕ × FOFormula => FOFormula.ex p.1 p.2)
      (encPair encNat encFOFormula) encFOFormula :=
  (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, true, true, true])
    (ComputableInPolyTime.of_eq (f := encPair encNat encFOFormula)
      (encIn := encPair encNat encFOFormula) (encOut := encBits) fun _ => rfl)
  ).of_enc_eq fun _ => rfl

private theorem foldr_eq_foldl_reverse {α β : Type*} (f : α → β → β) (l : List α) (z : β) :
    l.foldr f z = l.reverse.foldl (fun acc x => f x acc) z := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih]

private theorem encList_take_length_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (i : ℕ) :
    (encList enc (l.take i)).length ≤ (encList enc l).length :=
  length_encList_sublist enc (List.take_sublist i l)

private theorem encFOFormula_eq (φ : FOFormula) : encFOFormula φ = serializeFO φ := rfl

private theorem length_encFO_bigAnd_le (fs : List FOFormula) :
    (encFOFormula (fs.foldl (fun a f => f.and a) .top)).length ≤
      5 * (encList encFOFormula fs).length + 4 := by
  have hstep : ∀ (xs : List FOFormula) (acc : FOFormula),
      (encFOFormula (xs.foldl (fun a f => f.and a) acc)).length ≤
        5 * (encList encFOFormula xs).length + (encFOFormula acc).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons f fs ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
      have hih := ih (f.and acc)
      have hand : (encFOFormula (f.and acc)).length =
          5 + 2 * (encFOFormula f).length + (encFOFormula acc).length := by
        rw [encFOFormula_eq (f.and acc), serializeFO_eq6]
        simp only [List.length_cons, List.length_append, length_frame]
        rw [← encFOFormula_eq f, ← encFOFormula_eq acc]
        omega
      omega
  have h0 := hstep fs .top
  rw [encFOFormula_eq .top, serializeFO_eq1] at h0
  exact h0

private theorem length_encFO_foldl_ex_le (vs : List ℕ) (mat : FOFormula) :
    (encFOFormula (vs.foldl (fun acc v => .ex v acc) mat)).length ≤
      5 * (encList encNat vs).length + (encFOFormula mat).length := by
  induction vs generalizing mat with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
    have hih := ih (.ex v mat)
    have hex : (encFOFormula (.ex v mat)).length =
        5 + 2 * (encNat v).length + (encFOFormula mat).length := by
      rw [encFOFormula_eq (.ex v mat), serializeFO_eq8]
      simp only [List.length_cons, List.length_append, length_frame]
      rw [← encFOFormula_eq mat]
      omega
    omega

private theorem poly_bigAnd :
    ComputableInPolyTime FOFormula.bigAnd (encList encFOFormula) encFOFormula := by
  have hrev := ComputableInPolyTime.listReverse encFOFormula
  obtain ⟨c, d, hc⟩ := hrev.polyBounded_length.exists_le
  have hB : PolyBounded (fun x : List FOFormula => (encList encFOFormula x).length)
      (fun x : List FOFormula => 5 * (c * ((encList encFOFormula x).length + 1) ^ d) + 4) :=
    ⟨fun N => 5 * (c * (N + 1) ^ d) + 4, by fun_prop, fun _ => le_rfl⟩
  have hfold := ComputableInPolyTime.foldl' (step := fun a f => f.and a) hrev
    (ComputableInPolyTime.const (encOut := encFOFormula) FOFormula.top)
    (poly_fo_and.comp ((ComputableInPolyTime.snd encFOFormula encFOFormula).prod
      (ComputableInPolyTime.fst encFOFormula encFOFormula)))
    hB
    (fun fs i _ => by
      have h1 := length_encFO_bigAnd_le (fs.reverse.take i)
      have h2 := encList_take_length_le encFOFormula fs.reverse i
      have h3 := hc fs
      omega)
  exact hfold.of_enc_eq fun fs => by
    rw [FOFormula.bigAnd_def, foldr_eq_foldl_reverse]

private theorem poly_foldr_ex :
    ComputableInPolyTime (fun p : List ℕ × FOFormula => p.1.foldr FOFormula.ex p.2)
      (encPair (encList encNat) encFOFormula) encFOFormula := by
  let eIn := encPair (encList encNat) encFOFormula
  have hrev : ComputableInPolyTime (fun p : List ℕ × FOFormula => p.1.reverse) eIn
      (encList encNat) :=
    (ComputableInPolyTime.listReverse encNat).comp (ComputableInPolyTime.fst _ _)
  have hmat := ComputableInPolyTime.snd (encList encNat) encFOFormula
  obtain ⟨c1, d1, h1⟩ := hrev.polyBounded_length.exists_le
  obtain ⟨c2, d2, h2⟩ := hmat.polyBounded_length.exists_le
  have hB : PolyBounded (fun x : List ℕ × FOFormula => (eIn x).length)
      (fun x : List ℕ × FOFormula =>
        5 * (c1 * ((eIn x).length + 1) ^ d1) + c2 * ((eIn x).length + 1) ^ d2) :=
    ⟨fun N => 5 * (c1 * (N + 1) ^ d1) + c2 * (N + 1) ^ d2, by fun_prop, fun _ => le_rfl⟩
  have hfold := ComputableInPolyTime.foldl' (step := fun acc v => FOFormula.ex v acc) hrev hmat
    (poly_fo_ex.comp ((ComputableInPolyTime.snd encFOFormula encNat).prod
      (ComputableInPolyTime.fst encFOFormula encNat)))
    hB
    (fun p i _ => by
      have hla := length_encFO_foldl_ex_le (p.1.reverse.take i) p.2
      have hlb := encList_take_length_le encNat p.1.reverse i
      have ha1 := h1 p
      have ha2 := h2 p
      dsimp only [eIn] at ha1 ha2 ⊢
      omega)
  exact hfold.of_enc_eq fun ⟨vs, mat⟩ => by
    dsimp only
    rw [foldr_eq_foldl_reverse]

private theorem poly_zipWithIdx_term :
    ComputableInPolyTime (zipWithIdx (α := Term)) (encList encTerm)
      (encList (encPair encNat encTerm)) := by
  have hlen : ComputableInPolyTime (fun l : List Term => l.length) (encList encTerm) encUnary :=
    ComputableInPolyTime.length_list encTerm
  have hrng : ComputableInPolyTime (fun l : List Term => List.range l.length) (encList encTerm)
      (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hrng_bin : ComputableInPolyTime (fun l : List Term => List.range l.length)
      (encList encTerm) (encList encNat) :=
    (ComputableInPolyTime.mapWith
      (f := fun q : Bool × ℕ => q.2)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBool encUnary))
      (ComputableInPolyTime.const (encOut := encBool) true)
      hrng).of_enc_eq fun l => by simp
  exact ((ComputableInPolyTime.zip encNat encTerm).comp
    (hrng_bin.prod ComputableInPolyTime.id')).of_enc_eq fun _ => rfl

theorem poly_datalogRuleToFORule :
    ComputableInPolyTime datalogRuleToFORule encDatalogRule encPDDLFORule := by
  unfold datalogRuleToFORule
  have hhead := poly_rule_head
  have hbody := poly_rule_body
  have hpred : ComputableInPolyTime (fun r : DatalogRule => r.head.pred)
      encDatalogRule encPredSym :=
    poly_atom_pred.comp hhead
  have hargs : ComputableInPolyTime (fun r : DatalogRule => r.head.args) encDatalogRule
      (encList encTerm) :=
    poly_atom_args.comp hhead
  have hn_u : ComputableInPolyTime (fun r : DatalogRule => r.head.args.length) encDatalogRule
      encUnary :=
    (ComputableInPolyTime.length_list encTerm).comp hargs
  have hn_bin : ComputableInPolyTime (fun r : DatalogRule => r.head.args.length) encDatalogRule
      encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hheadVars : ComputableInPolyTime (fun r : DatalogRule => List.range r.head.args.length)
      encDatalogRule (encList encNat) :=
    (ComputableInPolyTime.mapWith (f := fun q : Bool × ℕ => q.2)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBool encUnary))
      (ComputableInPolyTime.const (encOut := encBool) true)
      (ComputableInPolyTime.range.comp hn_u)).of_enc_eq fun _ => by simp
  have heqs : ComputableInPolyTime
      (fun r : DatalogRule =>
        (zipWithIdx r.head.args).map fun p =>
          FOFormula.eq (.var p.1) (shiftTerm r.head.args.length p.2))
      encDatalogRule (encList encFOFormula) := by
    have hz := poly_zipWithIdx_term.comp hargs
    have hstep : ComputableInPolyTime
        (fun q : ℕ × (ℕ × Term) => FOFormula.eq (.var q.2.1) (shiftTerm q.1 q.2.2))
        (encPair encNat (encPair encNat encTerm)) encFOFormula := by
      have hq1 := ComputableInPolyTime.fst encNat (encPair encNat encTerm)
      have hq2 := ComputableInPolyTime.snd encNat (encPair encNat encTerm)
      have hv := poly_term_var.comp ((ComputableInPolyTime.fst encNat encTerm).comp hq2)
      have hs := poly_shiftTerm.comp (hq1.prod ((ComputableInPolyTime.snd encNat encTerm).comp hq2))
      exact poly_fo_eq.comp (hv.prod hs)
    exact ComputableInPolyTime.mapWith hstep hn_bin hz
  have hlits : ComputableInPolyTime
      (fun r : DatalogRule =>
        r.body.map fun l =>
          if l.pos then FOFormula.atom (shiftAtom r.head.args.length l.atom)
          else FOFormula.not (FOFormula.atom (shiftAtom r.head.args.length l.atom)))
      encDatalogRule (encList encFOFormula) := by
    have hstep : ComputableInPolyTime
        (fun q : ℕ × Literal =>
          if q.2.pos then FOFormula.atom (shiftAtom q.1 q.2.atom)
          else FOFormula.not (FOFormula.atom (shiftAtom q.1 q.2.atom)))
        (encPair encNat encLiteral) encFOFormula := by
      have hn := ComputableInPolyTime.fst encNat encLiteral
      have hl := ComputableInPolyTime.snd encNat encLiteral
      have hat := poly_fo_atom.comp (poly_shiftAtom.comp (hn.prod (poly_literal_atom.comp hl)))
      exact ComputableInPolyTime.ite (poly_literal_pos.comp hl) hat (poly_fo_not.comp hat)
    exact ComputableInPolyTime.mapWith hstep hn_bin hbody
  have hmat : ComputableInPolyTime
      (fun r : DatalogRule =>
        FOFormula.bigAnd
          (((zipWithIdx r.head.args).map fun p =>
            FOFormula.eq (.var p.1) (shiftTerm r.head.args.length p.2)) ++
          (r.body.map fun l =>
            if l.pos then FOFormula.atom (shiftAtom r.head.args.length l.atom)
            else FOFormula.not (FOFormula.atom (shiftAtom r.head.args.length l.atom)))))
      encDatalogRule encFOFormula :=
    poly_bigAnd.comp ((ComputableInPolyTime.listAppend encFOFormula).comp (heqs.prod hlits))
  have hvs : ComputableInPolyTime
      (fun r : DatalogRule => (ruleVarsList r).map (· + r.head.args.length))
      encDatalogRule (encList encNat) :=
    ComputableInPolyTime.mapWith
      (f := fun q : ℕ × ℕ => q.2 + q.1)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))
      hn_bin poly_ruleVarsList
  have hbodyFO := poly_foldr_ex.comp (hvs.prod hmat)
  exact ((ComputableInPolyTime.of_eq
    (f := fun q : PredSym × (List ℕ × FOFormula) => PDDLFORule.mk q.1 q.2.1 q.2.2)
    (encIn := encPair encPredSym (encPair (encList encNat) encFOFormula))
    (encOut := encPDDLFORule) fun _ => rfl).comp
    (hpred.prod (hheadVars.prod hbodyFO))).of_enc_eq fun _ => rfl

theorem poly_datalogToFODomain :
    ComputableInPolyTime datalogToFODomain encPDDLDomain encPDDLFODomain := by
  unfold datalogToFODomain
  have hrules := ComputableInPolyTime.mapWith
    (f := fun q : Bool × DatalogRule => datalogRuleToFORule q.2)
    (poly_datalogRuleToFORule.comp (ComputableInPolyTime.snd encBool encDatalogRule))
    (ComputableInPolyTime.const (encOut := encBool) true)
    poly_dom_rules
  exact ((ComputableInPolyTime.of_eq
    (f := fun q : List PredSym × (List PredSym × (List PDDLAction ×
        (List PDDLFORule × (ℕ × List (PredSym × ℕ))))) =>
      PDDLFODomain.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    (encIn := encPair (encList encPredSym)
      (encPair (encList encPredSym)
        (encPair (encList encPDDLAction)
          (encPair (encList encPDDLFORule)
            (encPair encNat (encList (encPair encPredSym encNat)))))))
    (encOut := encPDDLFODomain) fun _ => rfl).comp
    (poly_dom_basePreds.prod (poly_dom_derPreds.prod
      (poly_dom_actions.prod (hrules.prod
        (poly_dom_numStrata.prod poly_dom_strataTable)))))).of_enc_eq fun _ => rfl

theorem poly_datalogTaskToFOTask :
    ComputableInPolyTime datalogTaskToFOTask encPDDLTask encPDDLFOTask := by
  unfold datalogTaskToFOTask
  exact ((ComputableInPolyTime.of_eq
    (f := fun q : PDDLFODomain × (List ℕ × (State × FOFormula)) =>
      PDDLFOTask.mk q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encIn := encPair encPDDLFODomain (encPair (encList encNat) (encPair encState encFOFormula)))
    (encOut := encPDDLFOTask) fun _ => rfl).comp
    ((poly_datalogToFODomain.comp poly_task_domain).prod
      (poly_task_objs.prod (poly_task_init.prod poly_task_goal)))).of_enc_eq fun _ => rfl

theorem shiftTerm_eq1 (n v : ℕ) : shiftTerm n (.var v) = .var (v + n) := rfl

theorem shiftTerm_eq2 (n c : ℕ) : shiftTerm n (.const c) = .const c := rfl

theorem zipWithIdx_def {α : Type*} (l : List α) :
    zipWithIdx l = (List.range l.length).zip l := rfl

end Papers.arxiv_2203_09361


