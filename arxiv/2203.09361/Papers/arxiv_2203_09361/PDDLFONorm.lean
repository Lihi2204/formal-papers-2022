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

public import Papers.arxiv_2203_09361.PDDLFO
import Mathlib.Data.List.Basic

/-!
# Arity/Signature-Normalizing FO Domain Translation

This module extends `Papers.arxiv_2203_09361.PDDLFO` with `normDatalogToFODomain`, which
normalizes any `PDDLDomain` into a `PDDLFODomain` whose derived-predicate rules satisfy
`PDDLFODomain.WellFormed` unconditionally (even when input Datalog rules use non-declared body
predicates or variable arities), while preserving plan existence and plan lengths on well-formed
tasks with arity-consistent initial and add-effect atoms.
-/

public section

namespace Papers.arxiv_2203_09361

private theorem mem_foldr_union_iff' {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private theorem mem_map_shiftTerm_vars {n : ℕ} {t : Term} {vs : List ℕ}
    (hsub : ∀ v ∈ t.vars, v ∈ vs) {x : ℕ} (hx : x ∈ (shiftTerm n t).vars) :
    x ∈ vs.map (· + n) := by
  rw [shiftTerm_vars, Finset.mem_image] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact List.mem_map.mpr ⟨v, hsub v hv, rfl⟩

/-- Fresh base ID strictly above all predicates in base/derived lists, rules, and strata table. -/
@[expose]
def normFreshId (Δ : PDDLDomain) : ℕ :=
  (Δ.basePreds.foldr (fun p acc => max p.id acc) 0) +
    (Δ.derPreds.foldr (fun p acc => max p.id acc) 0) +
    (Δ.rules.foldr (fun r acc =>
      max r.head.pred.id (r.body.foldr (fun l acc' => max l.atom.pred.id acc') acc)) 0) +
    (Δ.strataTable.foldr (fun e acc => max e.1.id acc) 0) + 1

/-- Map `(p, ar)` either to `p` (when `ar = p.arity` and `p ∈ known`) or to an injective fresh
predicate symbol of arity `ar` with ID `≥ M`. -/
@[expose]
def normPredSym (M : ℕ) (known : List PredSym) (p : PredSym) (ar : ℕ) : PredSym :=
  if ar = p.arity ∧ p ∈ known then p else ⟨M + Nat.pair (Nat.pair p.id p.arity) ar, ar⟩

/-- Map an `FOFormula` by normalizing every predicate occurrence to `(normPredSym M known p ar)`
matching its argument list length. -/
@[expose]
def normFOFormula (M : ℕ) (known : List PredSym) : FOFormula → FOFormula
  | .top => .top
  | .bot => .bot
  | .atom a => .atom ⟨normPredSym M known a.pred a.args.length, a.args⟩
  | .eq t₁ t₂ => .eq t₁ t₂
  | .not φ => .not (normFOFormula M known φ)
  | .and φ ψ => .and (normFOFormula M known φ) (normFOFormula M known ψ)
  | .or φ ψ => .or (normFOFormula M known φ) (normFOFormula M known ψ)
  | .ex v φ => .ex v (normFOFormula M known φ)
  | .all v φ => .all v (normFOFormula M known φ)

/-- Map a `PDDLAction` by normalizing predicates inside preconditions and effect conditions. -/
@[expose]
def normAction (M : ℕ) (known : List PredSym) (act : PDDLAction) : PDDLAction :=
  ⟨act.params, normFOFormula M known act.pre,
    act.effs.map fun e => ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩⟩

/-- Normalize a `DatalogRule` into a well-typed `PDDLFORule` using `normPredSym`. -/
@[expose]
def normDatalogRule (M : ℕ) (known : List PredSym) (r : DatalogRule) : PDDLFORule :=
  let n := r.head.args.length
  let headPred := normPredSym M known r.head.pred n
  let headVars := List.range n
  let eqs := (zipWithIdx r.head.args).map fun p => FOFormula.eq (.var p.1) (shiftTerm n p.2)
  let lits := r.body.map fun l =>
    let a' : Atom := ⟨normPredSym M known l.atom.pred l.atom.args.length,
      l.atom.args.map (shiftTerm n)⟩
    if l.pos then FOFormula.atom a' else FOFormula.not (FOFormula.atom a')
  let matrix := FOFormula.bigAnd (eqs ++ lits)
  let vs := (ruleVarsList r).map (· + n)
  ⟨headPred, headVars, vs.foldr FOFormula.ex matrix⟩

/-- Normalize any `PDDLDomain` into a `PDDLFODomain` preserving well-formedness unconditionally. -/
@[expose]
def normDatalogToFODomain (Δ : PDDLDomain) : PDDLFODomain :=
  let M := normFreshId Δ
  let known := Δ.basePreds ++ Δ.derPreds
  let extraEntries : List (PredSym × ℕ) :=
    eraseDupsEq <| Δ.rules.flatMap fun r =>
      let h := (normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred)
      let bs := r.body.map fun l =>
        (normPredSym M known l.atom.pred l.atom.args.length, Δ.stratum l.atom.pred)
      (h :: bs).filter fun e => !(e.1 ∈ known)
  let derPreds := Δ.derPreds ++ extraEntries.map Prod.fst
  let strataTable := Δ.strataTable ++ extraEntries
  ⟨Δ.basePreds, derPreds, Δ.actions.map (normAction M known),
    Δ.rules.map (normDatalogRule M known), Δ.numStrata, strataTable⟩

/-- Injectivity helper mapping a `GroundAtom` via `normPredSym`. -/
@[expose]
def normGA (Δ : PDDLDomain) (a : GroundAtom) : GroundAtom :=
  ⟨normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) a.pred a.args.length, a.args⟩

private theorem normPredSym_arity (M : ℕ) (known : List PredSym) (p : PredSym) (ar : ℕ) :
    (normPredSym M known p ar).arity = ar := by
  dsimp only [normPredSym]; split_ifs with h
  · exact h.1.symm
  · rfl

private theorem normFreshId_gt_base (Δ : PDDLDomain) {p : PredSym} (hp : p ∈ Δ.basePreds) :
    p.id < normFreshId Δ := by
  have h1 : p.id ≤ Δ.basePreds.foldr (fun q acc => max q.id acc) 0 := by
    generalize Δ.basePreds = l at hp ⊢
    induction l with
    | nil => cases hp
    | cons q qs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hqs
      · exact le_max_left _ _
      · exact (ih hqs).trans (le_max_right _ _)
  dsimp only [normFreshId]; omega

private theorem normFreshId_gt_der (Δ : PDDLDomain) {p : PredSym} (hp : p ∈ Δ.derPreds) :
    p.id < normFreshId Δ := by
  have h1 : p.id ≤ Δ.derPreds.foldr (fun q acc => max q.id acc) 0 := by
    generalize Δ.derPreds = l at hp ⊢
    induction l with
    | nil => cases hp
    | cons q qs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hqs
      · exact le_max_left _ _
      · exact (ih hqs).trans (le_max_right _ _)
  dsimp only [normFreshId]; omega

private theorem normFreshId_gt_tab (Δ : PDDLDomain) {e : PredSym × ℕ}
    (he : e ∈ Δ.strataTable) : e.1.id < normFreshId Δ := by
  have h1 : e.1.id ≤ Δ.strataTable.foldr (fun x acc => max x.1.id acc) 0 := by
    generalize Δ.strataTable = l at he ⊢
    induction l with
    | nil => cases he
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | hxs
      · exact le_max_left _ _
      · exact (ih hxs).trans (le_max_right _ _)
  dsimp only [normFreshId]; omega

private theorem normPredSym_inj_raw (M : ℕ) (known : List PredSym)
    (hknown : ∀ q ∈ known, q.id < M) {p₁ p₂ : PredSym} {a₁ a₂ : ℕ}
    (heq : normPredSym M known p₁ a₁ = normPredSym M known p₂ a₂) :
    p₁ = p₂ ∧ a₁ = a₂ := by
  dsimp only [normPredSym] at heq
  by_cases h1 : a₁ = p₁.arity ∧ p₁ ∈ known <;> by_cases h2 : a₂ = p₂.arity ∧ p₂ ∈ known <;>
    simp only [h1, h2, true_and, ↓reduceIte] at heq
  · refine ⟨heq, ?_⟩
    rw [h1.1, h2.1, heq]
  · have hlt := hknown p₁ h1.2
    have hid : p₁.id = M + Nat.pair (Nat.pair p₂.id p₂.arity) a₂ := by rw [heq]
    omega
  · have hlt := hknown p₂ h2.2
    have hid : M + Nat.pair (Nat.pair p₁.id p₁.arity) a₁ = p₂.id := by rw [← heq]
    omega
  · simp only [PredSym.mk.injEq] at heq
    have hp : Nat.pair (Nat.pair p₁.id p₁.arity) a₁ =
        Nat.pair (Nat.pair p₂.id p₂.arity) a₂ := by omega
    have hp2 := congrArg Nat.unpair hp
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp2
    have hp3 := congrArg Nat.unpair hp2.1
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp3
    cases p₁; cases p₂
    simp only at hp3
    exact ⟨congrArg₂ PredSym.mk hp3.1 hp3.2, heq.2⟩

private theorem normPredSym_inj (Δ : PDDLDomain) {p₁ p₂ : PredSym} {a₁ a₂ : ℕ}
    (heq : normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) p₁ a₁ =
      normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) p₂ a₂) :
    p₁ = p₂ ∧ a₁ = a₂ :=
  normPredSym_inj_raw (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) (fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact normFreshId_gt_base Δ hq
    · exact normFreshId_gt_der Δ hq) heq

theorem normGA_injective (Δ : PDDLDomain) : Function.Injective (normGA Δ) := by
  intro a b h
  simp only [normGA, GroundAtom.mk.injEq] at h
  have hpa := normPredSym_inj Δ h.1
  cases a; cases b
  simp only at hpa h
  exact congrArg₂ GroundAtom.mk hpa.1 h.2

theorem normGA_eq_self (Δ : PDDLDomain) {a : GroundAtom}
    (hp : a.pred ∈ Δ.basePreds ++ Δ.derPreds) (har : a.args.length = a.pred.arity) :
    normGA Δ a = a := by
  cases a with
  | mk p args =>
    simp only [normGA, normPredSym, GroundAtom.mk.injEq, and_true]
    simp only [har, hp, and_self, ↓reduceIte]

private theorem normDatalogToFODomain_stratum_known (Δ : PDDLDomain) {p : PredSym}
    (hp : p ∈ Δ.basePreds ++ Δ.derPreds) :
    (normDatalogToFODomain Δ).stratum p = Δ.stratum p := by
  dsimp only [normDatalogToFODomain]
  rw [PDDLFODomain.stratum_def, PDDLDomain.stratum_def]
  rw [List.find?_append]
  cases hf : Δ.strataTable.find? (fun entry => entry.1 == p) with
  | some e => rfl
  | none =>
    have hnone : (eraseDupsEq <| Δ.rules.flatMap fun r =>
        let h := (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) r.head.pred
          r.head.args.length, Δ.stratum r.head.pred)
        let bs := r.body.map fun l =>
          (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) l.atom.pred
            l.atom.args.length, Δ.stratum l.atom.pred)
        (h :: bs).filter fun e => !(e.1 ∈ Δ.basePreds ++ Δ.derPreds)).find?
        (fun entry => entry.1 == p) = none := by
      rw [List.find?_eq_none]
      intro e he hbeq
      rw [mem_eraseDupsEq, List.mem_flatMap] at he
      obtain ⟨r, _, he⟩ := he
      simp only [List.mem_filter, Bool.not_eq_true'] at he
      have heq : e.1 = p := beq_iff_eq.mp hbeq
      rw [heq] at he
      have : p ∈ Δ.basePreds ++ Δ.derPreds := hp
      simp [this] at he
    dsimp only
    rw [hnone]; rfl

private theorem normDatalogToFODomain_stratum_rule_occ (Δ : PDDLDomain) {r : DatalogRule}
    (hr : r ∈ Δ.rules) {p : PredSym} {ar : ℕ}
    (hocc : (p = r.head.pred ∧ ar = r.head.args.length) ∨
      ∃ l ∈ r.body, p = l.atom.pred ∧ ar = l.atom.args.length) :
    (normDatalogToFODomain Δ).stratum
      (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) p ar) = Δ.stratum p := by
  set M := normFreshId Δ
  set known := Δ.basePreds ++ Δ.derPreds
  set q := normPredSym M known p ar
  by_cases hkn : ar = p.arity ∧ p ∈ known
  · have hq : q = p := by dsimp only [q, normPredSym]; simp [hkn]
    rw [hq]
    exact normDatalogToFODomain_stratum_known Δ hkn.2
  · have hqkn : q ∉ known := by
      intro hmem
      have hlt : q.id < M := by
        rcases List.mem_append.mp hmem with hb | hd
        · exact normFreshId_gt_base Δ hb
        · exact normFreshId_gt_der Δ hd
      have hge : M ≤ q.id := by
        dsimp only [q, normPredSym]; simp only [hkn, ↓reduceIte]; exact Nat.le_add_right _ _
      omega
    have hnone_tab : Δ.strataTable.find? (fun entry => entry.1 == q) = none := by
      rw [List.find?_eq_none]
      intro e he hbeq
      have hlt := normFreshId_gt_tab Δ he
      have heq : e.1 = q := beq_iff_eq.mp hbeq
      have hge : M ≤ q.id := by
        dsimp only [q, normPredSym]; simp only [hkn, ↓reduceIte]; exact Nat.le_add_right _ _
      rw [heq] at hlt; omega
    set extraEntries := eraseDupsEq <| Δ.rules.flatMap fun r =>
      let h := (normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred)
      let bs := r.body.map fun l =>
        (normPredSym M known l.atom.pred l.atom.args.length, Δ.stratum l.atom.pred)
      (h :: bs).filter fun e => !(e.1 ∈ known)
    have hmem_ex : (q, Δ.stratum p) ∈ extraEntries := by
      rw [mem_eraseDupsEq, List.mem_flatMap]
      refine ⟨r, hr, ?_⟩
      simp only [List.mem_filter, Bool.not_eq_true']
      refine ⟨?_, decide_eq_false hqkn⟩
      rcases hocc with ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    cases hfind : extraEntries.find? (fun entry => entry.1 == q) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfind _ hmem_ex
      simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hfind
      have heq : e.1 = q := by simpa using List.find?_some hfind
      rw [mem_eraseDupsEq, List.mem_flatMap] at he_mem
      obtain ⟨r', _, he_mem⟩ := he_mem
      simp only [List.mem_filter, Bool.not_eq_true'] at he_mem
      dsimp only [normDatalogToFODomain]
      rw [PDDLFODomain.stratum_def, List.find?_append, hnone_tab, Option.none_or, hfind]
      rcases List.mem_cons.mp he_mem.1 with he_eq | he_bs
      · rw [he_eq] at heq ⊢
        exact congrArg Δ.stratum (normPredSym_inj Δ heq).1
      · obtain ⟨l', _, he_eq⟩ := List.mem_map.mp he_bs
        rw [← he_eq] at heq ⊢
        exact congrArg Δ.stratum (normPredSym_inj Δ heq).1

private theorem normDatalogRule_consts (M : ℕ) (known : List PredSym) (r : DatalogRule) :
    (normDatalogRule M known r).consts ⊆ r.consts := by
  intro c hc
  rw [PDDLFORule.consts_def] at hc
  dsimp only [normDatalogRule] at hc
  rw [consts_foldr_ex, consts_bigAnd, mem_foldr_union_iff'] at hc
  rw [DatalogRule.consts_def, Finset.mem_union]
  rcases hc with ⟨f, hf, hfc⟩
  simp only [List.mem_append, List.mem_map] at hf
  rcases hf with ⟨⟨i, t⟩, hit, rfl⟩ | ⟨l, hl, rfl⟩
  · left
    simp only [FOFormula.consts_eq4, Term.consts_eq1, Finset.empty_union, shiftTerm_consts] at hfc
    rw [Atom.consts_def, mem_foldr_union_iff']
    exact ⟨t, (mem_zipWithIdx hit).2, hfc⟩
  · right
    have hc' : c ∈ (FOFormula.atom ⟨normPredSym M known l.atom.pred l.atom.args.length,
        l.atom.args.map (shiftTerm r.head.args.length)⟩).consts := by
      cases hpos : l.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte,
        FOFormula.consts_eq5, FOFormula.consts_eq3] at hfc <;> exact hfc
    simp only [FOFormula.consts_eq3] at hc'
    have hceq : (Atom.mk (normPredSym M known l.atom.pred l.atom.args.length)
        (l.atom.args.map (shiftTerm r.head.args.length))).consts = l.atom.consts := by
      dsimp only [Atom.consts_def]
      induction l.atom.args with
      | nil => rfl
      | cons t ts ih => simp only [List.map_cons, List.foldr_cons, shiftTerm_consts, ih]
    rw [hceq] at hc'
    rw [mem_foldr_union_iff']; exact ⟨l, hl, hc'⟩

private theorem normDatalogRule_nnfPredOccs (M : ℕ) (known : List PredSym) (r : DatalogRule) :
    ∀ qb ∈ (normDatalogRule M known r).body.nnfPredOccs true,
      ∃ l ∈ r.body,
        qb = (normPredSym M known l.atom.pred l.atom.args.length, l.pos) := by
  intro qb hqb
  dsimp only [normDatalogRule] at hqb
  rw [nnfPredOccs_foldr_ex, nnfPredOccs_bigAnd, List.mem_flatMap] at hqb
  rcases hqb with ⟨f, hf, hfqb⟩
  simp only [List.mem_append, List.mem_map] at hf
  rcases hf with ⟨⟨i, t⟩, _, rfl⟩ | ⟨l, hl, rfl⟩
  · simp [FOFormula.nnfPredOccs_eq4] at hfqb
  · refine ⟨l, hl, ?_⟩
    cases hpos : l.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte,
      FOFormula.nnfPredOccs_eq3, FOFormula.nnfPredOccs_eq5, List.mem_singleton] at hfqb <;>
      exact hfqb

private theorem normDatalogRule_wf_aux (M : ℕ) (known : List PredSym) (r : DatalogRule)
    (extraPreds : List PredSym)
    (_hhead_mem : normPredSym M known r.head.pred r.head.args.length ∈ known ++ extraPreds)
    (hbody_mem : ∀ l ∈ r.body,
      normPredSym M known l.atom.pred l.atom.args.length ∈ known ++ extraPreds) :
    (normDatalogRule M known r).headVars.length = (normDatalogRule M known r).headPred.arity ∧
    (normDatalogRule M known r).headVars.Nodup ∧
    (normDatalogRule M known r).body.freeVars ⊆ (normDatalogRule M known r).headVars.toFinset ∧
    (normDatalogRule M known r).body.preds ⊆ (known ++ extraPreds).toFinset ∧
    ((normDatalogRule M known r).consts ⊆ r.consts) ∧
    (∀ qb ∈ (normDatalogRule M known r).body.nnfPredOccs true,
      ∃ l ∈ r.body,
        qb = (normPredSym M known l.atom.pred l.atom.args.length, l.pos)) := by
  dsimp only [normDatalogRule]
  set n := r.head.args.length
  refine ⟨?_, ?_, ?_, ?_, normDatalogRule_consts M known r,
    normDatalogRule_nnfPredOccs M known r⟩
  · simp [normPredSym_arity]
  · exact List.nodup_range
  · intro x hx
    rw [freeVars_foldr_ex, Finset.mem_sdiff, freeVars_bigAnd, mem_foldr_union_iff'] at hx
    rcases hx with ⟨⟨f, hf, hfx⟩, hx_nvs⟩
    rw [List.mem_toFinset, List.mem_range]
    simp only [List.mem_append, List.mem_map] at hf
    rcases hf with ⟨⟨i, t⟩, hit, rfl⟩ | ⟨l, hl, rfl⟩
    · simp only [FOFormula.freeVars_eq4, Term.vars_eq1, Finset.mem_union,
        Finset.mem_singleton] at hfx
      rcases hfx with rfl | hx_t
      · exact (mem_zipWithIdx hit).1
      · exfalso; apply hx_nvs
        have htv : t.vars ⊆ r.vars := fun y hy => by
          rw [DatalogRule.vars_def, Finset.mem_union]; left
          rw [Atom.vars_def, mem_foldr_union_iff']
          exact ⟨t, (mem_zipWithIdx hit).2, hy⟩
        rw [shiftTerm_vars, Finset.mem_image] at hx_t
        obtain ⟨v, hv, hvn⟩ := hx_t
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨v, (mem_ruleVarsList r v).mpr (htv hv), by simpa [n] using hvn⟩
    · exfalso; apply hx_nvs
      have hlv : l.atom.vars ⊆ r.vars := fun y hy => by
        rw [DatalogRule.vars_def, Finset.mem_union]; right
        rw [mem_foldr_union_iff']; exact ⟨l, hl, hy⟩
      have hfx' : x ∈ (FOFormula.atom ⟨normPredSym M known l.atom.pred l.atom.args.length,
          l.atom.args.map (shiftTerm n)⟩).freeVars := by
        cases hpos : l.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte,
          FOFormula.freeVars_eq3, FOFormula.freeVars_eq5] at hfx <;> exact hfx
      simp only [FOFormula.freeVars_eq3, Atom.vars_def, mem_foldr_union_iff'] at hfx'
      rcases hfx' with ⟨t', ht', hxt'⟩
      rw [List.mem_map] at ht'
      rcases ht' with ⟨t, ht, rfl⟩
      rw [shiftTerm_vars, Finset.mem_image] at hxt'
      obtain ⟨v, hv, hvn⟩ := hxt'
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨v, (mem_ruleVarsList r v).mpr
        (hlv (by rw [Atom.vars_def, mem_foldr_union_iff']; exact ⟨t, ht, hv⟩)),
        by simpa [n] using hvn⟩
  · intro p hp
    rw [preds_foldr_ex, preds_bigAnd, mem_foldr_union_iff'] at hp
    rcases hp with ⟨f, hf, hfp⟩
    simp only [List.mem_append, List.mem_map] at hf
    rcases hf with ⟨⟨i, t⟩, _, rfl⟩ | ⟨l, hl, rfl⟩
    · simp [FOFormula.preds_eq4] at hfp
    · cases hpos : l.pos <;> simp only [hpos, Bool.false_eq_true, ↓reduceIte,
        FOFormula.preds_eq3, FOFormula.preds_eq5, Finset.mem_singleton] at hfp
      · rw [hfp, List.mem_toFinset]; exact hbody_mem l hl
      · rw [hfp, List.mem_toFinset]; exact hbody_mem l hl

theorem normDatalogToFODomain_wellFormed (Δ : PDDLDomain) (hwf : Δ.WellFormed) :
    (normDatalogToFODomain Δ).WellFormed := by
  rw [PDDLFODomain.WellFormed_def]
  dsimp only [normDatalogToFODomain]
  set M := normFreshId Δ
  set known := Δ.basePreds ++ Δ.derPreds
  set extraEntries := eraseDupsEq <| Δ.rules.flatMap fun r =>
    let h := (normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred)
    let bs := r.body.map fun l =>
      (normPredSym M known l.atom.pred l.atom.args.length, Δ.stratum l.atom.pred)
    (h :: bs).filter fun e => !(e.1 ∈ known)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hmem
    rw [List.mem_append, List.mem_map] at hmem
    rcases hmem with hder | ⟨e, he, rfl⟩
    · exact hwf.1 p hp hder
    · rw [mem_eraseDupsEq, List.mem_flatMap] at he
      obtain ⟨r, _, he⟩ := he
      simp only [List.mem_filter, Bool.not_eq_true'] at he
      have : e.1 ∈ known := List.mem_append_left _ hp
      simp [this] at he
  · intro act hact e he
    rw [List.mem_map] at hact
    obtain ⟨act', hact', rfl⟩ := hact
    dsimp only [normAction] at he
    rw [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hwf.2.1 act' hact' e' he'
  · intro rf hrf
    rw [List.mem_map] at hrf
    obtain ⟨r, hr, rfl⟩ := hrf
    have hin_extra : ∀ {p : PredSym} {ar : ℕ}
        (hocc : (p = r.head.pred ∧ ar = r.head.args.length) ∨
          ∃ l ∈ r.body, p = l.atom.pred ∧ ar = l.atom.args.length),
        normPredSym M known p ar ∈ known ++ extraEntries.map Prod.fst := by
      intro p ar hocc
      by_cases hkn : normPredSym M known p ar ∈ known
      · exact List.mem_append_left _ hkn
      · apply List.mem_append_right
        rw [List.mem_map]
        refine ⟨(normPredSym M known p ar, Δ.stratum p), ?_, rfl⟩
        rw [mem_eraseDupsEq, List.mem_flatMap]
        refine ⟨r, hr, ?_⟩
        simp only [List.mem_filter, Bool.not_eq_true']
        refine ⟨?_, decide_eq_false hkn⟩
        rcases hocc with ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    have hhead_in : normPredSym M known r.head.pred r.head.args.length ∈
        Δ.derPreds ++ extraEntries.map Prod.fst := by
      by_cases hkn : normPredSym M known r.head.pred r.head.args.length ∈ known
      · apply List.mem_append_left
        dsimp only [normPredSym] at hkn ⊢
        by_cases h : r.head.args.length = r.head.pred.arity ∧ r.head.pred ∈ known
        · simp only [h, and_self, ↓reduceIte]; exact hwf.2.2.1 r hr
        · simp only [h, ↓reduceIte] at hkn
          exfalso
          have hlt : (⟨M + Nat.pair (Nat.pair r.head.pred.id r.head.pred.arity)
              r.head.args.length, r.head.args.length⟩ : PredSym).id < M := by
            rcases List.mem_append.mp hkn with hb | hd
            · exact normFreshId_gt_base Δ hb
            · exact normFreshId_gt_der Δ hd
          simp at hlt
      · apply List.mem_append_right
        rw [List.mem_map]
        refine ⟨(normPredSym M known r.head.pred r.head.args.length, Δ.stratum r.head.pred),
          ?_, rfl⟩
        rw [mem_eraseDupsEq, List.mem_flatMap]
        exact ⟨r, hr, List.mem_filter.mpr ⟨List.mem_cons_self, by simp [hkn]⟩⟩
    have haux := normDatalogRule_wf_aux M known r (extraEntries.map Prod.fst)
      (hin_extra (Or.inl ⟨rfl, rfl⟩))
      (fun l hl => hin_extra (Or.inr ⟨l, hl, rfl, rfl⟩))
    have hstr_head := normDatalogToFODomain_stratum_rule_occ Δ hr (Or.inl ⟨rfl, rfl⟩)
    refine ⟨hhead_in, haux.1, haux.2.1, haux.2.2.1, ?_, ?_, ?_⟩
    · intro p hp
      have hp' := haux.2.2.2.1 hp
      rw [List.mem_toFinset, List.mem_append] at hp' ⊢
      rcases hp' with hkn' | hex
      · rcases List.mem_append.mp hkn' with hb | hd
        · exact Or.inl hb
        · exact Or.inr (List.mem_append_left _ hd)
      · exact Or.inr (List.mem_append_right _ hex)
    · change (normDatalogToFODomain Δ).stratum (normPredSym M known r.head.pred
          r.head.args.length) < Δ.numStrata
      rw [hstr_head]
      exact hwf.2.2.2.1 r hr
    · intro qb hqb
      obtain ⟨l, hl, rfl⟩ := haux.2.2.2.2.2 qb hqb
      have hstr_b := normDatalogToFODomain_stratum_rule_occ Δ hr
        (Or.inr ⟨l, hl, rfl, rfl⟩)
      change if l.pos then
          (normDatalogToFODomain Δ).stratum
            (normPredSym M known l.atom.pred l.atom.args.length) ≤
            (normDatalogToFODomain Δ).stratum
              (normPredSym M known r.head.pred r.head.args.length)
        else
          (normDatalogToFODomain Δ).stratum
            (normPredSym M known l.atom.pred l.atom.args.length) <
            (normDatalogToFODomain Δ).stratum
              (normPredSym M known r.head.pred r.head.args.length)
      rw [hstr_head, hstr_b]
      cases hpos : l.pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hwf.2.2.2.2.2 r hr l hl hpos
      · simp only [↓reduceIte]
        exact hwf.2.2.2.2.1 r hr l hl hpos

theorem normDatalogTaskToFOTask_consts_ok (t : PDDLTask) (hwf : t.WellFormed) :
    ∀ r ∈ (normDatalogToFODomain t.domain).rules, r.consts ⊆ t.objs.toFinset := by
  intro rf hrf
  dsimp only [normDatalogToFODomain] at hrf
  rw [List.mem_map] at hrf
  obtain ⟨r, hr, rfl⟩ := hrf
  have hsub := normDatalogRule_consts (normFreshId t.domain)
    (t.domain.basePreds ++ t.domain.derPreds) r
  intro c hc
  apply hwf.2.1
  rw [DatalogProgram.consts_def, mem_foldr_union_iff']
  exact ⟨r, hr, hsub hc⟩

private theorem evalCW_normDatalogRule (Δ : PDDLDomain) {r : DatalogRule} (_hr : r ∈ Δ.rules)
    (O : Finset ℕ) (Mprev M : Set GroundAtom) (k : ℕ)
    (hsub : Mprev ⊆ M)
    (hgoodD : ∀ x ∈ M, Δ.stratum x.pred < k → x ∈ Mprev)
    (hgoodN : ∀ x ∈ M, (normDatalogToFODomain Δ).stratum (normGA Δ x).pred < k → x ∈ Mprev)
    (hstr_neg : ∀ l ∈ r.body, l.pos = false → Δ.stratum l.atom.pred < k)
    (θ : ℕ → ℕ) :
    (normDatalogRule (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) r).body.evalCW O
      { x | if (normDatalogToFODomain Δ).stratum x.pred < k then
        x ∈ normGA Δ '' Mprev else x ∈ normGA Δ '' M } θ ↔
    ∃ σ : ℕ → ℕ, (∀ v ∈ r.vars, σ v ∈ O) ∧
      (r.head.ground σ).args = (List.range r.head.args.length).map θ ∧
      ∀ l ∈ r.body, l.holdsAt Mprev M σ := by
  set MF := normFreshId Δ
  set known := Δ.basePreds ++ Δ.derPreds
  set M' : Set GroundAtom := { x | if (normDatalogToFODomain Δ).stratum x.pred < k then
    x ∈ normGA Δ '' Mprev else x ∈ normGA Δ '' M }
  have hM'_eq : M' = normGA Δ '' M := by
    ext x
    simp only [M', Set.mem_ofPred_eq]
    split_ifs with hlt
    · constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hsub hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hgoodN y hy hlt, rfl⟩
    · exact Iff.rfl
  rw [hM'_eq]
  set n := r.head.args.length
  have hnorm_in : ∀ (a : Atom) (σ : ℕ → ℕ),
      (⟨normPredSym MF known a.pred a.args.length, a.args.map (shiftTerm n)⟩ : Atom).ground σ ∈
        normGA Δ '' M ↔
      a.ground (fun v => σ (v + n)) ∈ M := by
    intro a σ
    have hsh : (⟨normPredSym MF known a.pred a.args.length,
        a.args.map (shiftTerm n)⟩ : Atom).ground σ =
        normGA Δ (a.ground (fun v => σ (v + n))) := by
      dsimp only [normGA, Atom.ground_def]
      rw [List.length_map, List.map_map]
      congr 1; apply List.map_congr_left; intro t _
      cases t <;> rfl
    rw [hsh, (normGA_injective Δ).mem_set_image]
  dsimp only [normDatalogRule]
  rw [evalCW_foldr_ex]
  constructor
  · rintro ⟨τ, hτO, hτeq, hmat⟩
    rw [evalCW_bigAnd] at hmat
    refine ⟨fun v => τ (v + n), fun v hv => hτO (v + n)
      (List.mem_map.mpr ⟨v, (mem_ruleVarsList r v).mpr hv, rfl⟩), ?_, ?_⟩
    · dsimp only [Atom.ground_def]
      refine List.ext_getElem (by simp [n]) fun i hi1 hi2 => ?_
      have hi : i < r.head.args.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      have hzip : (i, r.head.args[i]) ∈ zipWithIdx r.head.args :=
        (mem_zipWithIdx_iff r.head.args i r.head.args[i]).mpr ⟨hi, rfl⟩
      have hfl := hmat _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(i, r.head.args[i]), hzip, rfl⟩))
      simp only [FOFormula.evalCW_eq4, Term.eval_eq1] at hfl
      have hτi : τ i = θ i := hτeq i fun hmem => by
        simp only [List.mem_map] at hmem; rcases hmem with ⟨v, _, hv⟩; omega
      have heq : (shiftTerm n r.head.args[i]).eval τ =
          r.head.args[i].eval (fun v => τ (v + n)) := by
        cases r.head.args[i] <;> simp [shiftTerm_eq1, shiftTerm_eq2, Term.eval_eq1, Term.eval_eq2]
      rw [← heq, ← hfl, hτi]
    · intro l hl
      have hfl := hmat _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
      have hin := hnorm_in l.atom τ
      rw [Literal.holdsAt_def]
      cases hpos : l.pos
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW_eq5,
          FOFormula.evalCW_eq3] at hfl ⊢
        exact fun h => hfl (hin.mpr (hsub h))
      · simp only [hpos, ↓reduceIte, FOFormula.evalCW_eq3] at hfl ⊢
        exact hin.mp hfl
  · rintro ⟨σ, hσO, hhead, hbody⟩
    classical
    let ws := (ruleVarsList r).map (· + n)
    let τ : ℕ → ℕ := fun x => if x ∈ ws then σ (x - n) else θ x
    refine ⟨τ, fun w hw => ?_, fun w hw => by
      dsimp only [τ]; split_ifs with h
      · exact absurd h hw
      · rfl, ?_⟩
    · simp only [List.mem_map, mem_ruleVarsList] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hmem : v + n ∈ ws := List.mem_map.mpr ⟨v, (mem_ruleVarsList r v).mpr hv, rfl⟩
      dsimp only [τ]
      split_ifs with h
      · rw [Nat.add_sub_cancel]; exact hσO v hv
      · exact absurd hmem h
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
          simp only [shiftTerm_eq1, Term.eval_eq1, τ]
          by_cases h : v + n ∈ ws
          · simp only [h, ↓reduceIte, Nat.add_sub_cancel]
          · exact absurd hmem h
      have hτ_atom : ∀ a : Atom, a.vars ⊆ r.vars →
          (⟨normPredSym MF known a.pred a.args.length, a.args.map (shiftTerm n)⟩ : Atom).ground τ =
          normGA Δ (a.ground σ) := by
        intro a ha
        dsimp only [normGA, Atom.ground_def]; rw [List.length_map, List.map_map]; congr 1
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
        simp only [FOFormula.evalCW_eq4, Term.eval_eq1]
        rw [hτ_lt i hi, hτ_term t htv]
        have hcon := congrArg (fun xs => xs[i]?) hhead
        simp only [Atom.ground_def] at hcon
        rw [List.getElem?_map, List.getElem?_eq_getElem hget.1, hget.2,
          List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)] at hcon
        simp only [List.getElem_range, Option.map_some, Option.some.injEq] at hcon
        exact hcon.symm
      · have hlv : l.atom.vars ⊆ r.vars := fun v hv => by
          rw [DatalogRule.vars_def, Finset.mem_union]; right
          rw [mem_foldr_union_iff']; exact ⟨l, hl, hv⟩
        have hbl := hbody l hl
        rw [Literal.holdsAt_def] at hbl
        cases hpos : l.pos
        · rw [hpos] at hbl
          simp only [Bool.false_eq_true, ↓reduceIte, FOFormula.evalCW_eq5,
            FOFormula.evalCW_eq3] at hbl ⊢
          rw [hτ_atom l.atom hlv, (normGA_injective Δ).mem_set_image]
          exact fun h => hbl (hgoodD _ h (hstr_neg l hl hpos))
        · rw [hpos] at hbl
          simp only [↓reduceIte, FOFormula.evalCW_eq3] at hbl ⊢
          rw [hτ_atom l.atom hlv]
          exact ⟨l.atom.ground σ, hbl, rfl⟩

theorem evalFOStrata_normDatalogToFODomain_eq (Δ : PDDLDomain) (hwf : Δ.WellFormed)
    (O : Finset ℕ) (hconsts : Δ.rules.consts ⊆ O) (base : Set GroundAtom) :
    ∀ k, evalFOStrata (normDatalogToFODomain Δ).rules (normDatalogToFODomain Δ).stratum O
        (normGA Δ '' base) k =
      normGA Δ '' (Δ.rules.evalStrata Δ.stratum O base k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change OrderHom.lfp (stratumFOStep (normDatalogToFODomain Δ).rules
        (normDatalogToFODomain Δ).stratum k O
        (evalFOStrata (normDatalogToFODomain Δ).rules (normDatalogToFODomain Δ).stratum O
          (normGA Δ '' base) k)) =
      normGA Δ '' OrderHom.lfp (stratumStep Δ.rules Δ.stratum k O
        (Δ.rules.evalStrata Δ.stratum O base k))
    rw [ih]
    set Mprev := Δ.rules.evalStrata Δ.stratum O base k
    set T := stratumFOStep (normDatalogToFODomain Δ).rules (normDatalogToFODomain Δ).stratum k O
      (normGA Δ '' Mprev)
    set D := stratumStep Δ.rules Δ.stratum k O Mprev
    let GoodD : Set GroundAtom := { x | x ∈ Mprev ∨ ∃ r ∈ Δ.rules,
      Δ.stratum r.head.pred = k ∧ x.pred = r.head.pred ∧ x.args.length = r.head.args.length }
    have hD_good : D GoodD ≤ GoodD := by
      rintro a (ha | ⟨r, hr, hstr, σ, _, _, rfl⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨r, hr, hstr, rfl, by simp [Atom.ground_def]⟩
    have hLD_good : OrderHom.lfp D ⊆ GoodD := OrderHom.lfp_le D hD_good
    have hMprev_LD : Mprev ⊆ OrderHom.lfp D := by
      intro x hx; rw [← OrderHom.map_lfp D]; exact Or.inl hx
    have hTD_comm : ∀ M : Set GroundAtom, Mprev ⊆ M → M ⊆ GoodD →
        T (normGA Δ '' M) = normGA Δ '' (D M) := by
      intro M hsub hMgood
      have hgoodD : ∀ x ∈ M, Δ.stratum x.pred < k → x ∈ Mprev := by
        intro x hx hlt
        rcases hMgood hx with hm | ⟨r, _, hstr, hpred, _⟩
        · exact hm
        · rw [hpred, hstr] at hlt; omega
      have hgoodN : ∀ x ∈ M, (normDatalogToFODomain Δ).stratum (normGA Δ x).pred < k →
          x ∈ Mprev := by
        intro x hx hlt
        rcases hMgood hx with hm | ⟨r, hr, hstr, hpred, har⟩
        · exact hm
        · have hstr_occ := normDatalogToFODomain_stratum_rule_occ Δ hr (Or.inl ⟨rfl, rfl⟩)
          dsimp only [normGA] at hlt
          rw [hpred, har, hstr_occ, hstr] at hlt
          omega
      ext b
      simp only [T, D, stratumFOStep_def, stratumStep_def, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_image, normDatalogToFODomain, List.mem_map]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨rf, ⟨r, hr, rfl⟩, hstr, _, θ, hθO, hbody, rfl⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · have hstr_head := normDatalogToFODomain_stratum_rule_occ Δ hr (Or.inl ⟨rfl, rfl⟩)
          change (normDatalogToFODomain Δ).stratum
            (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds)
              r.head.pred r.head.args.length) = k at hstr
          rw [hstr_head] at hstr
          have hev := (evalCW_normDatalogRule Δ hr O Mprev M k hsub hgoodD hgoodN
            (fun l hl hn => hstr ▸ hwf.2.2.2.2.2 r hr l hl hn) θ).mp hbody
          obtain ⟨σ, hσO, hhead, hbody_d⟩ := hev
          refine ⟨r.head.ground σ, Or.inr ⟨r, hr, hstr, σ, hσO, hbody_d, rfl⟩, ?_⟩
          dsimp only [normDatalogRule, normGA, Atom.ground_def]
          rw [List.length_map]
          exact congrArg (GroundAtom.mk _) (by simpa [Atom.ground_def] using hhead)
      · rintro ⟨a, ha | ⟨r, hr, hstr, σ, hσO, hbody_d, rfl⟩, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · right
          have hstr_head := normDatalogToFODomain_stratum_rule_occ Δ hr (Or.inl ⟨rfl, rfl⟩)
          have hocc : ∀ qb ∈ (normDatalogRule (normFreshId Δ)
              (Δ.basePreds ++ Δ.derPreds) r).body.nnfPredOccs true,
              if qb.2 then (normDatalogToFODomain Δ).stratum qb.1 ≤ k else
                (normDatalogToFODomain Δ).stratum qb.1 < k := by
            intro qb hqb
            have h := normDatalogRule_nnfPredOccs (normFreshId Δ)
              (Δ.basePreds ++ Δ.derPreds) r qb hqb
            obtain ⟨l, hl, rfl⟩ := h
            have hstr_b := normDatalogToFODomain_stratum_rule_occ Δ hr (Or.inr ⟨l, hl, rfl, rfl⟩)
            change if l.pos then (normDatalogToFODomain Δ).stratum
                (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) l.atom.pred
                  l.atom.args.length) ≤ k
              else (normDatalogToFODomain Δ).stratum
                (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) l.atom.pred
                  l.atom.args.length) < k
            rw [hstr_b]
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
          have hbody_fo := (evalCW_normDatalogRule Δ hr O Mprev M k hsub hgoodD hgoodN
            (fun l hl hn => hstr ▸ hwf.2.2.2.2.2 r hr l hl hn) θ).mpr
            ⟨σ, hσO, hhead, hbody_d⟩
          refine ⟨normDatalogRule (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) r,
            ⟨r, hr, rfl⟩, ?_, hocc, θ, ?_, hbody_fo, ?_⟩
          · change (normDatalogToFODomain Δ).stratum
              (normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds)
                r.head.pred r.head.args.length) = k
            rw [hstr_head, hstr]
          · intro v hv
            dsimp only [normDatalogRule] at hv
            rw [List.mem_range] at hv
            simp only [θ, hv, ↓reduceDIte]
            have hvs : r.head.args[v].vars ⊆ r.vars := fun x hx => by
              rw [DatalogRule.vars_def, Finset.mem_union]; left
              rw [Atom.vars_def, mem_foldr_union_iff']
              exact ⟨r.head.args[v], List.getElem_mem hv, hx⟩
            cases ht : r.head.args[v] with
            | var x => exact hσO x (hvs (by rw [ht]; simp [Term.vars_eq1]))
            | const c =>
              simp only [Term.eval_eq2]
              apply hconsts
              rw [DatalogProgram.consts_def, mem_foldr_union_iff']
              refine ⟨r, hr, ?_⟩
              rw [DatalogRule.consts_def, Finset.mem_union]; left
              rw [Atom.consts_def, mem_foldr_union_iff']
              exact ⟨r.head.args[v], List.getElem_mem hv, by simp [ht, Term.consts_eq2]⟩
          · dsimp only [normDatalogRule, normGA, Atom.ground_def]
            rw [List.length_map]
            exact congrArg (GroundAtom.mk _) (by simpa [Atom.ground_def] using hhead)
    have hLT_le : OrderHom.lfp T ≤ normGA Δ '' OrderHom.lfp D := by
      apply OrderHom.lfp_le T
      rw [hTD_comm (OrderHom.lfp D) hMprev_LD hLD_good, OrderHom.map_lfp D]
    let S : Set GroundAtom := { y | normGA Δ y ∈ OrderHom.lfp T }
    have hS_sub_LD : S ⊆ OrderHom.lfp D := by
      intro y hy
      obtain ⟨z, hz, heq⟩ := hLT_le hy
      rwa [← normGA_injective Δ heq]
    have hS_good : S ⊆ GoodD := fun y hy => hLD_good (hS_sub_LD hy)
    have hMprev_S : Mprev ⊆ S := by
      intro y hy
      change normGA Δ y ∈ OrderHom.lfp T
      rw [← OrderHom.map_lfp T]
      exact Or.inl ⟨y, hy, rfl⟩
    have hImS : normGA Δ '' S = OrderHom.lfp T := by
      ext b
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hb
        obtain ⟨y, _, rfl⟩ := hLT_le hb
        exact ⟨y, hb, rfl⟩
    have hLD_le_S : OrderHom.lfp D ≤ S := by
      apply OrderHom.lfp_le D
      intro y hy
      change normGA Δ y ∈ OrderHom.lfp T
      rw [← OrderHom.map_lfp T, ← hImS]
      change normGA Δ y ∈ T (normGA Δ '' S)
      rw [hTD_comm S hMprev_S hS_good]
      exact ⟨y, hy, rfl⟩
    have hIm_le : normGA Δ '' OrderHom.lfp D ≤ OrderHom.lfp T := by
      rintro b ⟨y, hy, rfl⟩
      exact hLD_le_S hy
    exact le_antisymm hLT_le hIm_le

theorem normFOFormula_evalCW (Δ : PDDLDomain) (O : Finset ℕ) (S : Set GroundAtom)
    (φ : FOFormula) (θ : ℕ → ℕ) :
    (normFOFormula (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) φ).evalCW O (normGA Δ '' S) θ ↔
    φ.evalCW O S θ := by
  induction φ generalizing θ with
  | top => simp [normFOFormula, FOFormula.evalCW_eq1]
  | bot => simp [normFOFormula, FOFormula.evalCW_eq2]
  | atom a =>
    simp only [normFOFormula, FOFormula.evalCW_eq3]
    have hsh : (⟨normPredSym (normFreshId Δ) (Δ.basePreds ++ Δ.derPreds) a.pred a.args.length,
        a.args⟩ : Atom).ground θ = normGA Δ (a.ground θ) := by
      simp [normGA, Atom.ground_def]
    rw [hsh]
    exact (normGA_injective Δ).mem_set_image
  | eq t₁ t₂ => simp [normFOFormula, FOFormula.evalCW_eq4]
  | not φ ih => simp [normFOFormula, FOFormula.evalCW_eq5, ih]
  | and φ ψ ih₁ ih₂ => simp [normFOFormula, FOFormula.evalCW_eq6, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [normFOFormula, FOFormula.evalCW_eq7, ih₁, ih₂]
  | ex v φ ih =>
    simp only [normFOFormula, FOFormula.evalCW_eq8]
    exact exists_congr fun o => and_congr_right fun _ => ih _
  | all v φ ih =>
    simp only [normFOFormula, FOFormula.evalCW_eq9]
    exact forall_congr' fun o => imp_congr_right fun _ => ih _

/-- List of all atomic formulas occurring in an `FOFormula`. -/
@[expose]
def FOFormula.atoms : FOFormula → List Atom
  | .top | .bot | .eq _ _ => []
  | .atom a => [a]
  | .not φ | .ex _ φ | .all _ φ => φ.atoms
  | .and φ ψ | .or φ ψ => φ.atoms ++ ψ.atoms

theorem evalCW_normGA_eq_of_preds (Δ : PDDLDomain) (O : Finset ℕ) (S : Set GroundAtom)
    (φ : FOFormula)
    (hφ : ∀ a ∈ φ.atoms,
      a.pred ∈ Δ.basePreds ++ Δ.derPreds ∧ a.args.length = a.pred.arity) :
    ∀ θ, φ.evalCW O (normGA Δ '' S) θ ↔ φ.evalCW O S θ := by
  induction φ with
  | top => intro _; simp [FOFormula.evalCW_eq1]
  | bot => intro _; simp [FOFormula.evalCW_eq2]
  | eq _ _ => intro _; simp [FOFormula.evalCW_eq4]
  | atom a =>
    intro θ
    simp only [FOFormula.evalCW_eq3]
    have ha := hφ a (by simp [FOFormula.atoms])
    have heq : a.ground θ = normGA Δ (a.ground θ) :=
      (normGA_eq_self Δ ha.1 (by simpa [Atom.ground_def] using ha.2)).symm
    nth_rw 1 [heq]
    exact (normGA_injective Δ).mem_set_image
  | not φ ih =>
    intro θ; simp only [FOFormula.evalCW_eq5]
    exact not_congr (ih (fun a ha => hφ a (by simpa [FOFormula.atoms] using ha)) θ)
  | and φ ψ ih₁ ih₂ =>
    intro θ; simp only [FOFormula.evalCW_eq6]
    exact and_congr
      (ih₁ (fun a ha => hφ a (by simp [FOFormula.atoms, ha])) θ)
      (ih₂ (fun a ha => hφ a (by simp [FOFormula.atoms, ha])) θ)
  | or φ ψ ih₁ ih₂ =>
    intro θ; simp only [FOFormula.evalCW_eq7]
    exact or_congr
      (ih₁ (fun a ha => hφ a (by simp [FOFormula.atoms, ha])) θ)
      (ih₂ (fun a ha => hφ a (by simp [FOFormula.atoms, ha])) θ)
  | ex v φ ih =>
    intro θ; simp only [FOFormula.evalCW_eq8]
    exact exists_congr fun o => and_congr_right fun _ =>
      ih (fun a ha => hφ a (by simpa [FOFormula.atoms] using ha)) _
  | all v φ ih =>
    intro θ; simp only [FOFormula.evalCW_eq9]
    exact forall_congr' fun o => imp_congr_right fun _ =>
      ih (fun a ha => hφ a (by simpa [FOFormula.atoms] using ha)) _

theorem normDatalogToFODomain_isPlan_iff (t : PDDLTask) (hwf : t.WellFormed)
    (ht_init_ar : ∀ a ∈ t.init, a.args.length = a.pred.arity)
    (ht_add_ar : ∀ act ∈ t.domain.actions, ∀ e ∈ act.effs,
      ∀ at_ ∈ e.add, at_.args.length = at_.pred.arity)
    (ht_goal_ok : ∀ a ∈ t.goal.atoms,
      a.pred ∈ t.domain.basePreds ++ t.domain.derPreds ∧ a.args.length = a.pred.arity) :
    let ft : PDDLFOTask := ⟨normDatalogToFODomain t.domain, t.objs, t.init, t.goal⟩
    (∀ π, t.IsPlan π → ∃ π', ft.IsPlan π' ∧ π'.length = π.length) ∧
    (ft.HasPlan ↔ t.HasPlan) := by
  intro ft
  set M := normFreshId t.domain
  set known := t.domain.basePreds ++ t.domain.derPreds
  have hder : ∀ s : Set GroundAtom,
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      ft.derivedModel s = normGA t.domain '' t.derivedModel s := by
    intro s hs
    have him : normGA t.domain '' s = s := by
      ext a; constructor
      · rintro ⟨b, hb, rfl⟩
        have hb' := hs b hb
        rwa [normGA_eq_self t.domain (List.mem_append_left _ hb'.1) hb'.2]
      · intro ha
        have ha' := hs a ha
        exact ⟨a, ha, normGA_eq_self t.domain (List.mem_append_left _ ha'.1) ha'.2⟩
    rw [PDDLFOTask.derivedModel_def, PDDLTask.derivedModel_def]
    change evalFOStrata (normDatalogToFODomain t.domain).rules
        (normDatalogToFODomain t.domain).stratum t.objs.toFinset s t.domain.numStrata =
      normGA t.domain '' (t.domain.rules.evalStrata t.domain.stratum t.objs.toFinset s
        t.domain.numStrata)
    rw [← evalFOStrata_normDatalogToFODomain_eq t.domain hwf.1 t.objs.toFinset hwf.2.1 s
      t.domain.numStrata, him]
  have hinj_fo : Function.Injective (normFOFormula M known) := by
    intro φ₁ φ₂ h
    induction φ₁ generalizing φ₂ with
    | top => cases φ₂ with | top => rfl | _ => simp [normFOFormula] at h
    | bot => cases φ₂ with | bot => rfl | _ => simp [normFOFormula] at h
    | atom a₁ =>
      cases φ₂ with
      | atom a₂ =>
        simp only [normFOFormula, FOFormula.atom.injEq, Atom.mk.injEq] at h
        have hp := (normPredSym_inj t.domain h.1).1
        cases a₁; cases a₂; simp only at hp h; rw [hp, h.2]
      | _ => simp [normFOFormula] at h
    | eq s₁ t₁ =>
      cases φ₂ with
      | eq s₂ t₂ => simp only [normFOFormula, FOFormula.eq.injEq] at h; rw [h.1, h.2]
      | _ => simp [normFOFormula] at h
    | not φ₁ ih =>
      cases φ₂ with
      | not φ₂ =>
        simp only [normFOFormula, FOFormula.not.injEq] at h; exact congrArg FOFormula.not (ih h)
      | _ => simp [normFOFormula] at h
    | and φ₁ ψ₁ ih₁ ih₂ =>
      cases φ₂ with
      | and φ₂ ψ₂ =>
        simp only [normFOFormula, FOFormula.and.injEq] at h
        exact congrArg₂ FOFormula.and (ih₁ h.1) (ih₂ h.2)
      | _ => simp [normFOFormula] at h
    | or φ₁ ψ₁ ih₁ ih₂ =>
      cases φ₂ with
      | or φ₂ ψ₂ =>
        simp only [normFOFormula, FOFormula.or.injEq] at h
        exact congrArg₂ FOFormula.or (ih₁ h.1) (ih₂ h.2)
      | _ => simp [normFOFormula] at h
    | ex v₁ φ₁ ih =>
      cases φ₂ with
      | ex v₂ φ₂ =>
        simp only [normFOFormula, FOFormula.ex.injEq] at h
        exact congrArg₂ FOFormula.ex h.1 (ih h.2)
      | _ => simp [normFOFormula] at h
    | all v₁ φ₁ ih =>
      cases φ₂ with
      | all v₂ φ₂ =>
        simp only [normFOFormula, FOFormula.all.injEq] at h
        exact congrArg₂ FOFormula.all h.1 (ih h.2)
      | _ => simp [normFOFormula] at h
  have hinj_act : Function.Injective (normAction M known) := by
    intro a₁ a₂ h
    cases a₁ with | mk p₁ pre₁ effs₁ =>
    cases a₂ with | mk p₂ pre₂ effs₂ =>
    simp only [normAction, PDDLAction.mk.injEq] at h
    have hpre := hinj_fo h.2.1
    have heffs : effs₁ = effs₂ := by
      clear hpre
      revert effs₂ h
      induction effs₁ with
      | nil =>
        intro effs₂ h; cases effs₂
        · rfl
        · simp at h
      | cons e₁ es₁ ih =>
        intro effs₂ h
        cases effs₂ with
        | nil => simp at h
        | cons e₂ es₂ =>
          simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨hpar, hpre', he₁, hes⟩
          cases e₁; cases e₂
          simp only [PDDLEffect.mk.injEq] at he₁
          congr 1
          · rw [he₁.1, hinj_fo he₁.2.1, he₁.2.2.1, he₁.2.2.2]
          · exact ih es₂ ⟨hpar, hpre', hes⟩
    rw [h.1, hpre, heffs]
  have happ : ∀ s g, (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      (ft.Applicable s ⟨normAction M known g.action, g.args⟩ ↔ t.Applicable s g) := by
    intro s g hs
    rw [PDDLFOTask.Applicable_def, PDDLTask.Applicable_def]
    rw [hder s hs]
    dsimp only [ft, normDatalogToFODomain]
    refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    · rw [List.mem_map]
      exact ⟨fun ⟨a, ha, heq⟩ => hinj_act heq ▸ ha, fun hg => ⟨g.action, hg, rfl⟩⟩
    · dsimp only [normAction]
      exact normFOFormula_evalCW t.domain t.objs.toFinset (t.derivedModel s) g.action.pre _
  have heff : ∀ s g e σ,
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      (ft.EffectFires s ⟨normAction M known g.action, g.args⟩
        ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩ σ ↔
        t.EffectFires s g e σ) := by
    intro s g e σ hs
    rw [PDDLFOTask.EffectFires_def, PDDLTask.EffectFires_def]
    dsimp only [normAction]
    rw [hder s hs, normFOFormula_evalCW]
    refine and_congr ?_ Iff.rfl
    rw [List.mem_map]
    constructor
    · rintro ⟨e', he', heq⟩
      cases e; cases e'
      simp only [PDDLEffect.mk.injEq] at heq
      have hcond := hinj_fo heq.2.1
      simp only [heq.1, hcond, heq.2.2.1, heq.2.2.2] at he'
      exact he'
    · intro he; exact ⟨e, he, rfl⟩
  have happly : ∀ s g,
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      ft.apply s ⟨normAction M known g.action, g.args⟩ = t.apply s g := by
    intro s g hs
    ext α
    rw [PDDLFOTask.apply_def, PDDLTask.apply_def]
    apply or_congr
    · constructor
      · rintro ⟨e', σ, hfire, hat⟩
        have he_mem := hfire.1
        dsimp only [normAction] at he_mem
        rw [List.mem_map] at he_mem
        obtain ⟨e, he, rfl⟩ := he_mem
        exact ⟨e, σ, (heff s g e σ hs).mp hfire, hat⟩
      · rintro ⟨e, σ, hfire, hat⟩
        exact ⟨_, σ, (heff s g e σ hs).mpr hfire, hat⟩
    · apply and_congr Iff.rfl
      constructor
      · intro hdel e σ hfire
        exact hdel ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩ σ
          ((heff s g e σ hs).mpr hfire)
      · intro hdel e' σ hfire
        have he_mem := hfire.1
        dsimp only [normAction] at he_mem
        rw [List.mem_map] at he_mem
        obtain ⟨e, he, rfl⟩ := he_mem
        exact hdel e σ ((heff s g e σ hs).mp hfire)
  have hstep_ok : ∀ s g,
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      g.action ∈ t.domain.actions →
      ∀ a ∈ t.apply s g, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity := by
    intro s g hs hact a ha
    rcases ha with ⟨e, σ, hfire, at_, hat, rfl⟩ | ⟨ha, _⟩
    · refine ⟨hwf.1.2.1 g.action hact e hfire.1 |>.1 at_ hat, ?_⟩
      simp only [Atom.ground_def, List.length_map]
      exact ht_add_ar g.action hact e hfire.1 at_ hat
    · exact hs a ha
  have hexec_fwd : ∀ π s s',
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      t.Executes s π s' →
      ft.Executes s (π.map fun g => ⟨normAction M known g.action, g.args⟩) s' := by
    intro π; induction π with
    | nil => intro s s' _ h; exact h
    | cons g gs ih =>
      intro s s' hs ⟨happ_g, hrest⟩
      refine ⟨(happ s g hs).mpr happ_g, ?_⟩
      rw [happly s g hs]
      exact ih _ _ (hstep_ok s g hs happ_g.1) hrest
  have hexec_bwd : ∀ π' s s',
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      ft.Executes s π' s' →
      ∃ π : List PDDLGroundStep, π' = π.map (fun g => ⟨normAction M known g.action, g.args⟩) ∧
        t.Executes s π s' := by
    intro π'; induction π' with
    | nil => intro s s' _ h; exact ⟨[], rfl, h⟩
    | cons g' gs' ih =>
      intro s s' hs ⟨happ_g', hrest⟩
      have hm := happ_g'.1
      dsimp only [ft, normDatalogToFODomain] at hm
      rw [List.mem_map] at hm
      obtain ⟨act, hact, hact_eq⟩ := hm
      let g : PDDLGroundStep := ⟨act, g'.args⟩
      have hg'_eq : g' = ⟨normAction M known g.action, g.args⟩ := by
        cases g'; simp only [g] at hact_eq ⊢; rw [hact_eq]
      rw [hg'_eq] at happ_g' hrest
      have happ_g := (happ s g hs).mp happ_g'
      rw [happly s g hs] at hrest
      obtain ⟨gs, hgs_eq, hgs_exec⟩ := ih _ _ (hstep_ok s g hs happ_g.1) hrest
      refine ⟨g :: gs, ?_, happ_g, hgs_exec⟩
      simp only [List.map_cons, hgs_eq, hg'_eq]
  have hs'_ok : ∀ π s s',
      (∀ a ∈ s, a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity) →
      t.Executes s π s' →
      ∀ a ∈ s', a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity := by
    intro π; induction π with
    | nil => intro s s' hs h; rw [PDDLTask.Executes_eq1] at h; rwa [h]
    | cons g gs ih =>
      intro s s' hs ⟨happ_g, hrest⟩
      exact ih _ _ (hstep_ok s g hs happ_g.1) hrest
  have hinit_ok : ∀ a ∈ ({ a | a ∈ t.init } : Set GroundAtom),
      a.pred ∈ t.domain.basePreds ∧ a.args.length = a.pred.arity :=
    fun a ha => ⟨hwf.2.2.2.2 a ha, ht_init_ar a ha⟩
  have hfwd : ∀ π, t.IsPlan π →
      ∃ π', ft.IsPlan π' ∧ π'.length = π.length := by
    intro π ⟨s', hexec, hgoal⟩
    refine ⟨π.map fun g => ⟨normAction M known g.action, g.args⟩,
      ⟨s', hexec_fwd π _ s' hinit_ok hexec, ?_⟩, List.length_map _⟩
    rw [hder s' (hs'_ok π _ s' hinit_ok hexec)]
    exact (evalCW_normGA_eq_of_preds t.domain t.objs.toFinset (t.derivedModel s') t.goal
      ht_goal_ok _).mpr hgoal
  refine ⟨hfwd, ?_⟩
  constructor
  · rintro ⟨π', s', hexec', hgoal'⟩
    obtain ⟨π, rfl, hexec⟩ := hexec_bwd π' _ s' hinit_ok hexec'
    refine ⟨π, s', hexec, ?_⟩
    rw [hder s' (hs'_ok π _ s' hinit_ok hexec)] at hgoal'
    exact (evalCW_normGA_eq_of_preds t.domain t.objs.toFinset (t.derivedModel s') t.goal
      ht_goal_ok _).mp hgoal'
  · rintro ⟨π, hπ⟩
    obtain ⟨π', hπ', _⟩ := hfwd π hπ
    exact ⟨π', hπ'⟩

theorem normFreshId_def (Δ : PDDLDomain) :
    normFreshId Δ =
      (Δ.basePreds.foldr (fun p acc => max p.id acc) 0) +
        (Δ.derPreds.foldr (fun p acc => max p.id acc) 0) +
        (Δ.rules.foldr (fun r acc =>
          max r.head.pred.id (r.body.foldr (fun l acc' => max l.atom.pred.id acc') acc)) 0) +
        (Δ.strataTable.foldr (fun e acc => max e.1.id acc) 0) + 1 := rfl

theorem normPredSym_def (M : ℕ) (known : List PredSym) (p : PredSym) (ar : ℕ) :
    normPredSym M known p ar =
      (if ar = p.arity ∧ p ∈ known then p
       else ⟨M + Nat.pair (Nat.pair p.id p.arity) ar, ar⟩) := rfl

theorem normFOFormula_eq1 (M : ℕ) (known : List PredSym) :
    normFOFormula M known .top = .top := rfl
theorem normFOFormula_eq2 (M : ℕ) (known : List PredSym) :
    normFOFormula M known .bot = .bot := rfl
theorem normFOFormula_eq3 (M : ℕ) (known : List PredSym) (a : Atom) :
    normFOFormula M known (.atom a) = .atom ⟨normPredSym M known a.pred a.args.length, a.args⟩ :=
  rfl
theorem normFOFormula_eq4 (M : ℕ) (known : List PredSym) (t₁ t₂ : Term) :
    normFOFormula M known (.eq t₁ t₂) = .eq t₁ t₂ := rfl
theorem normFOFormula_eq5 (M : ℕ) (known : List PredSym) (φ : FOFormula) :
    normFOFormula M known (.not φ) = .not (normFOFormula M known φ) := rfl
theorem normFOFormula_eq6 (M : ℕ) (known : List PredSym) (φ ψ : FOFormula) :
    normFOFormula M known (.and φ ψ) =
      .and (normFOFormula M known φ) (normFOFormula M known ψ) := rfl
theorem normFOFormula_eq7 (M : ℕ) (known : List PredSym) (φ ψ : FOFormula) :
    normFOFormula M known (.or φ ψ) =
      .or (normFOFormula M known φ) (normFOFormula M known ψ) := rfl
theorem normFOFormula_eq8 (M : ℕ) (known : List PredSym) (v : ℕ) (φ : FOFormula) :
    normFOFormula M known (.ex v φ) = .ex v (normFOFormula M known φ) := rfl
theorem normFOFormula_eq9 (M : ℕ) (known : List PredSym) (v : ℕ) (φ : FOFormula) :
    normFOFormula M known (.all v φ) = .all v (normFOFormula M known φ) := rfl

theorem normAction_def (M : ℕ) (known : List PredSym) (act : PDDLAction) :
    normAction M known act =
      ⟨act.params, normFOFormula M known act.pre,
        act.effs.map fun e => ⟨e.vars, normFOFormula M known e.cond, e.add, e.del⟩⟩ := rfl

theorem FOFormula.atoms_eq1 : FOFormula.top.atoms = [] := rfl
theorem FOFormula.atoms_eq2 : FOFormula.bot.atoms = [] := rfl
theorem FOFormula.atoms_eq3 (a : Atom) : (FOFormula.atom a).atoms = [a] := rfl
theorem FOFormula.atoms_eq4 (t₁ t₂ : Term) : (FOFormula.eq t₁ t₂).atoms = [] := rfl
theorem FOFormula.atoms_eq5 (φ : FOFormula) : φ.not.atoms = φ.atoms := rfl
theorem FOFormula.atoms_eq6 (φ ψ : FOFormula) : (φ.and ψ).atoms = φ.atoms ++ ψ.atoms := rfl
theorem FOFormula.atoms_eq7 (φ ψ : FOFormula) : (φ.or ψ).atoms = φ.atoms ++ ψ.atoms := rfl
theorem FOFormula.atoms_eq8 (v : ℕ) (φ : FOFormula) : (FOFormula.ex v φ).atoms = φ.atoms := rfl
theorem FOFormula.atoms_eq9 (v : ℕ) (φ : FOFormula) : (FOFormula.all v φ).atoms = φ.atoms := rfl

end Papers.arxiv_2203_09361
