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

public import Papers.arxiv_2203_09361.GenericCompilationDef

/-!
# Derived-Model Namespace Simulation for Definition 5

This module proves that the stratified derived-predicate rules of `compileDomain` faithfully
simulate `D.rwBot` (for inconsistency `P_⊥`) and every UCQ rewriting `D.rwUCQ` on lifted states
`liftState O {a | a ∈ s} hasS`.
-/

public section

namespace Papers.arxiv_2203_09361

/-- A semantic eKAB state `s` lifted to PDDL, together with `Orig(o)` for `o ∈ O` and optional
flag `S`. -/
@[expose]
def liftState (O : Finset ℕ) (s : Set GroundAtom) (hasS : Bool) : Set GroundAtom :=
  { a | (∃ a0 ∈ s, a = a0.mapPred shiftBase) ∨
        (∃ o ∈ O, a = ⟨predOrig, [o]⟩) ∨
        (hasS = true ∧ a = ⟨predS, []⟩) }

private theorem liftState_no_derived (O : Finset ℕ) (s : Set GroundAtom) (hasS : Bool)
    (a : GroundAtom) (ha : a ∈ liftState O s hasS) :
    a.pred ≠ predPBot ∧ (∀ k p, a.pred ≠ renameRewPred k p) ∧ ∀ k, a.pred ≠ rwDomPred k := by
  rcases ha with ⟨a0, _, rfl⟩ | ⟨o, _, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨shiftBase_ne_predPBot a0.pred, fun k p => shiftBase_ne_renameRewPred k a0.pred p,
      fun k => shiftBase_ne_rwDomPred k a0.pred⟩
  · exact ⟨predOrig_ne_predPBot, fun k p => predOrig_ne_renameRewPred k p,
      fun k => predOrig_ne_rwDomPred k⟩
  · exact ⟨predS_ne_predPBot, fun k p => predS_ne_renameRewPred k p,
      fun k => predS_ne_rwDomPred k⟩

private theorem compileDomain_rule_head_ne_base (Δ : EKABDomain) (D : DomainRewriting Δ)
    {r : DatalogRule} (hr : r ∈ (compileDomain Δ D).rules) :
    r.head.pred ≠ predS ∧ r.head.pred ≠ predOrig ∧ ∀ p, r.head.pred ≠ shiftBase p := by
  simp only [compileDomain_def, List.mem_append, List.mem_map, guardRule_def, domRules_def,
    List.mem_cons, copyRules_def, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((((⟨_, _, rfl⟩ | (rfl | ⟨_, _, rfl⟩)) | ⟨_, _, rfl⟩) |
      ⟨_, _, (⟨_, _, rfl⟩ | (rfl | ⟨_, _, rfl⟩)) | ⟨_, _, rfl⟩⟩) | rfl))
  · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
      fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
  · exact ⟨(predS_ne_rwDomPred _).symm, (predOrig_ne_rwDomPred _).symm,
      fun q => (shiftBase_ne_rwDomPred _ q).symm⟩
  · exact ⟨(predS_ne_rwDomPred _).symm, (predOrig_ne_rwDomPred _).symm,
      fun q => (shiftBase_ne_rwDomPred _ q).symm⟩
  · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
      fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
  · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
      fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
  · exact ⟨(predS_ne_rwDomPred _).symm, (predOrig_ne_rwDomPred _).symm,
      fun q => (shiftBase_ne_rwDomPred _ q).symm⟩
  · exact ⟨(predS_ne_rwDomPred _).symm, (predOrig_ne_rwDomPred _).symm,
      fun q => (shiftBase_ne_rwDomPred _ q).symm⟩
  · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
      fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
  · exact ⟨predS_ne_predPBot.symm, predOrig_ne_predPBot.symm,
      fun q => (shiftBase_ne_predPBot q).symm⟩

/-- Base predicates (never in any rule head of `compileDomain`) are unchanged in `derivedModel`. -/
theorem derivedModel_base_iff (Δ : EKABDomain) (D : DomainRewriting Δ)
    (O' : Finset ℕ) (base : Set GroundAtom)
    {a : GroundAtom} (hbase : a.pred = predS ∨ a.pred = predOrig ∨ ∃ p, a.pred = shiftBase p) :
    ∀ k, a ∈ (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base k ↔
      a ∈ base := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    constructor
    · intro h
      have hle : OrderHom.lfp (stratumStep (compileDomain Δ D).rules (compileDomain Δ D).stratum k
            O' ((compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base k)) ≤
          { x | x ∈ (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base k ∨
                (x.pred ≠ predS ∧ x.pred ≠ predOrig ∧ ∀ p, x.pred ≠ shiftBase p) } := by
        apply OrderHom.lfp_le
        intro x hx
        rcases hx with hp | ⟨r, hr, -, θ, -, -, rfl⟩
        · exact Or.inl hp
        · exact Or.inr (compileDomain_rule_head_ne_base Δ D hr)
      rcases hle h with hprev | hne
      · exact ih.mp hprev
      · rcases hbase with hs | ho | ⟨p, hp⟩
        · exact False.elim (hne.1 hs)
        · exact False.elim (hne.2.1 ho)
        · exact False.elim (hne.2.2 p hp)
    · intro h
      exact evalStrata_mono_step _ _ _ _ k (ih.mpr h)

private theorem exists_theta_varTerms {p : PredSym} {args : List ℕ} {O' : Finset ℕ}
    (hargs : ∀ c ∈ args, c ∈ O') :
    ∃ θ : ℕ → ℕ, (∀ v ∈ (Atom.mk p (varTerms args.length)).vars, θ v ∈ O') ∧
      (varTerms args.length).map (Term.eval θ) = args := by
  refine ⟨fun i => if h : i < args.length then args[i] else 0, fun v hv => ?_, ?_⟩
  · rw [Atom.mem_vars_iff] at hv
    simp only [varTerms_def, List.mem_map, Term.var.injEq, List.mem_range] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    simp only [hi, ↓reduceDIte]
    exact hargs _ (List.getElem_mem hi)
  · dsimp only [varTerms_def]
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
      Term.eval_eq1, h2, ↓reduceDIte]

private theorem vars_foldr_append (bs₁ bs₂ : List Literal) :
    (bs₁ ++ bs₂).foldr (fun l acc => l.atom.vars ∪ acc) ∅ =
    bs₁.foldr (fun l acc => l.atom.vars ∪ acc) ∅ ∪
    bs₂.foldr (fun l acc => l.atom.vars ∪ acc) ∅ := by
  induction bs₁ with
  | nil => simp
  | cons b bs ih => simp only [List.cons_append, List.foldr_cons, ih, Finset.union_assoc]

private theorem vars_mapPred_atom (f : PredSym → PredSym) (a : Atom) :
    (a.mapPred f).vars = a.vars := rfl

private theorem vars_mapPred_body (f : PredSym → PredSym) (bs : List Literal) :
    (bs.map (Literal.mapPred f)).foldr (fun l acc => l.atom.vars ∪ acc) ∅ =
    bs.foldr (fun l acc => l.atom.vars ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, Literal.mapPred_def, vars_mapPred_atom, ih]

private theorem vars_guardRule (k : ℕ) (r : DatalogRule) :
    (guardRule k r).vars = r.vars := by
  have hvar : ∀ l : List ℕ, (l.map fun v => Literal.mk true ⟨rwDomPred k, [.var v]⟩).foldr
      (fun l acc => l.atom.vars ∪ acc) ∅ = l.toFinset := by
    intro l; induction l with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons, List.foldr_cons, List.toFinset_cons]
      have hv : (Atom.mk (rwDomPred k) [.var v]).vars = {v} := by
        simp [Atom.vars_def, Term.vars_eq1]
      change (Atom.mk (rwDomPred k) [.var v]).vars ∪ _ = _
      rw [hv, ih]; ext x; simp
  change (r.head.mapPred (renameRewPred k)).vars ∪
    ((r.body.map (Literal.mapPred (renameRewPred k)) ++
      r.vars.toList.map fun v => Literal.mk true ⟨rwDomPred k, [.var v]⟩).foldr
        (fun l acc => l.atom.vars ∪ acc) ∅) = r.vars
  rw [vars_mapPred_atom, vars_foldr_append, vars_mapPred_body, hvar]
  ext x
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
  constructor
  · rintro (h | h | h)
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
    · exact h
  · intro h; exact Or.inr (Or.inr h)

private theorem evalStrata_clamped_eq {sig : Finset PredSym} {T : TBox} {q : UCQ} {fv : List ℕ}
    (rw : DatalogNegRewriting sig T q fv) (O' : Finset ℕ) (base : Set GroundAtom) :
    ∀ k ≤ rw.strat.numStrata, rw.prog.evalStrata (clampedStratum rw) O' base k =
      rw.prog.evalStrata rw.strat.stratum O' base k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkeq : rw.prog.evalStrata (clampedStratum rw) O' base k =
        rw.prog.evalStrata rw.strat.stratum O' base k := ih (Nat.le_of_succ_le hk)
    change OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) k O' _) =
      OrderHom.lfp (stratumStep rw.prog rw.strat.stratum k O' _)
    rw [hkeq]
    congr 1
    ext M a
    simp only [stratumStep_def]
    apply or_congr_right
    constructor
    · rintro ⟨r, hr, hstr, rest⟩
      have hlt := rw.strat.head_lt r hr
      rw [clampedStratum_eq_of_lt rw hlt] at hstr
      exact ⟨r, hr, hstr, rest⟩
    · rintro ⟨r, hr, hstr, rest⟩
      have hlt := rw.strat.head_lt r hr
      exact ⟨r, hr, by rw [clampedStratum_eq_of_lt rw hlt]; exact hstr, rest⟩

private theorem evalStrata_step_idle {sig : Finset PredSym} {T : TBox} {q : UCQ} {fv : List ℕ}
    (rw : DatalogNegRewriting sig T q fv) (O' : Finset ℕ) (base : Set GroundAtom) :
    rw.prog.evalStrata (clampedStratum rw) O' base (rw.strat.numStrata + 1) =
    rw.prog.evalStrata rw.strat.stratum O' base rw.strat.numStrata := by
  have heq := evalStrata_clamped_eq rw O' base rw.strat.numStrata le_rfl
  change OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) rw.strat.numStrata O' _) = _
  rw [heq]
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le
    intro a ha
    rcases ha with hp | ⟨r, hr, hstr, -⟩
    · exact hp
    · have hlt := rw.strat.head_lt r hr
      rw [clampedStratum_eq_of_lt rw hlt] at hstr
      omega
  · intro a ha
    rw [← OrderHom.map_lfp]
    exact Or.inl ha

private theorem rwDomPred_evalStrata_iff (Δ : EKABDomain) (D : DomainRewriting Δ)
    (k : ℕ) (cs : Finset ℕ)
    (hdom_in_orig : ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩ ∈
      (compileDomain Δ D).rules)
    (hdom_in_const : ∀ c ∈ cs, ⟨⟨rwDomPred k, [.const c]⟩, []⟩ ∈ (compileDomain Δ D).rules)
    (hdom_only : ∀ r ∈ (compileDomain Δ D).rules, r.head.pred = rwDomPred k →
      r ∈ domRules k cs)
    (hdom_str : (compileDomain Δ D).stratum (rwDomPred k) = 0)
    {O O' : Finset ℕ} (hOO' : O ⊆ O') {s : Set GroundAtom} (hasS : Bool) :
    ∀ m, (1 ≤ m → ∀ args,
      ⟨rwDomPred k, args⟩ ∈ (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
        (liftState O s hasS) m ↔ ∃ c ∈ O ∪ cs, args = [c]) := by
  have hbase_step : ∀ args,
      ⟨rwDomPred k, args⟩ ∈ (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
        (liftState O s hasS) 1 ↔ ∃ c ∈ O ∪ cs, args = [c] := by
    intro args
    constructor
    · intro h
      have hle : OrderHom.lfp (stratumStep (compileDomain Δ D).rules
            (compileDomain Δ D).stratum 0 O' (liftState O s hasS)) ≤
          { x | (x.pred = predOrig → x ∈ liftState O s hasS) ∧
                (∀ args', x = ⟨rwDomPred k, args'⟩ → ∃ c ∈ O ∪ cs, args' = [c]) } := by
        apply OrderHom.lfp_le
        intro x hx
        rcases hx with hp | ⟨r, hr, -, θ, -, hbody, rfl⟩
        · exact ⟨fun _ => hp, fun args' hxa =>
            False.elim ((liftState_no_derived O s hasS x hp).2.2 k (congrArg GroundAtom.pred hxa))⟩
        · refine ⟨fun hpo => False.elim ((compileDomain_rule_head_ne_base Δ D hr).2.1 hpo),
            fun args' hxa => ?_⟩
          have hrpred : r.head.pred = rwDomPred k := by
            have := congrArg GroundAtom.pred hxa
            simpa only [Atom.ground_def] using this
          have hmem := hdom_only r hr hrpred
          simp only [domRules_def, List.mem_cons, List.mem_map] at hmem
          rcases hmem with rfl | ⟨c, hc, rfl⟩
          · have hbl := hbody ⟨true, ⟨predOrig, [.var 0]⟩⟩ List.mem_cons_self
            dsimp only [Literal.holdsAt_def] at hbl
            simp only [↓reduceIte, Atom.ground_def, List.map_cons, List.map_nil,
              Term.eval_eq1] at hbl
            have horig := hbl.1 rfl
            rcases horig with ⟨a0, _, heq⟩ | ⟨o, ho, heq⟩ | ⟨_, heq⟩
            · exact False.elim (shiftBase_ne_predOrig a0.pred (congrArg GroundAtom.pred heq).symm)
            · have hθ0 : θ 0 = o := by
                simpa only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] using heq
              refine ⟨o, Finset.mem_union_left _ ho, ?_⟩
              have hargs : args' = [θ 0] := by
                simpa [Atom.ground_def, Term.eval_eq1] using (congrArg GroundAtom.args hxa).symm
              rw [hargs, hθ0]
            · exact False.elim (predS_ne_predOrig (congrArg GroundAtom.pred heq).symm)
          · refine ⟨c, Finset.mem_union_right _ (Finset.mem_toList.mp hc), ?_⟩
            simpa [Atom.ground_def, Term.eval_eq2] using (congrArg GroundAtom.args hxa).symm
      exact (hle h).2 args rfl
    · rintro ⟨c, hc, rfl⟩
      change ⟨rwDomPred k, [c]⟩ ∈ OrderHom.lfp (stratumStep (compileDomain Δ D).rules
        (compileDomain Δ D).stratum 0 O' (liftState O s hasS))
      rw [← OrderHom.map_lfp]
      rcases Finset.mem_union.mp hc with hcO | hccs
      · refine Or.inr ⟨⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩,
          hdom_in_orig, hdom_str, fun _ => c, ?_, ?_,
          by simp [Atom.ground_def, Term.eval_eq1]⟩
        · intro v hv
          simp only [DatalogRule.vars_def, Atom.vars_def, List.foldr_cons, List.foldr_nil,
            Term.vars_eq1, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hv
          exact hOO' hcO
        · intro l hl
          simp only [List.mem_singleton] at hl; subst hl
          dsimp only [Literal.holdsAt_def]
          simp only [↓reduceIte, Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1]
          rw [← OrderHom.map_lfp]
          exact Or.inl (Or.inr (Or.inl ⟨c, hcO, rfl⟩))
      · refine Or.inr ⟨(⟨⟨rwDomPred k, [.const c]⟩, []⟩ : DatalogRule),
          hdom_in_const c hccs, hdom_str,
          fun _ => 0, (fun v hv => by
            simp [DatalogRule.vars_def, Atom.vars_def, Term.vars_eq2] at hv),
          (fun _ hl => nomatch hl), by simp [Atom.ground_def, Term.eval_eq2]⟩
  intro m hm args
  rw [evalStrata_iff_of_stratum_lt _ _ _ _ hm (by rw [hdom_str]; decide)]
  exact hbase_step args

private def augState (Δ : EKABDomain) (O : Finset ℕ) (s : Set GroundAtom) : Set GroundAtom :=
  s ∪ { a | ∃ o ∈ O, a = ⟨Δ.domPred, [o]⟩ }

private def augStateList (Δ : EKABDomain) (objs : List ℕ) (s : State) : State :=
  s ++ objs.map (fun o => ⟨Δ.domPred, [o]⟩)

private theorem augState_eq_list (Δ : EKABDomain) (objs : List ℕ) (s : State) :
    augState Δ objs.toFinset { a | a ∈ s } = { a | a ∈ augStateList Δ objs s } := by
  ext a
  simp only [augState, augStateList, Set.mem_union, Set.mem_ofPred_eq, List.mem_append,
    List.mem_map, List.mem_toFinset]
  constructor
  · rintro (hs | ⟨o, ho, rfl⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨o, ho, rfl⟩
  · rintro (hs | ⟨o, ho, rfl⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨o, ho, rfl⟩

private theorem namespace_simulation (Δ : EKABDomain) (D : DomainRewriting Δ)
    {T_q : UCQ} {fv : List ℕ} (k : ℕ) (rw : DatalogNegRewriting Δ.rewSig Δ.tbox T_q fv)
    (hstr_match : ∀ p, (p = rw.ansPred ∨ p ∈ rw.prog.preds ∨ p ∈ Δ.rewPreds) →
      (compileDomain Δ D).stratum (renameRewPred k p) = clampedStratum rw p)
    (hrules_in : ∀ r ∈ rw.prog, guardRule k r ∈ (compileDomain Δ D).rules)
    (hdom_in_orig : ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩ ∈
      (compileDomain Δ D).rules)
    (hdom_in_const : ∀ c ∈ rw.prog.consts,
      ⟨⟨rwDomPred k, [.const c]⟩, []⟩ ∈ (compileDomain Δ D).rules)
    (hdom_only : ∀ r ∈ (compileDomain Δ D).rules, r.head.pred = rwDomPred k →
      r ∈ domRules k rw.prog.consts)
    (hdom_str : (compileDomain Δ D).stratum (rwDomPred k) = 0)
    (hcopy_in : ∀ p ∈ Δ.rewPreds, copyRule Δ k p ∈ (compileDomain Δ D).rules)
    (hrules_only : ∀ r ∈ (compileDomain Δ D).rules, ∀ p, r.head.pred = renameRewPred k p →
      (∃ r0 ∈ rw.prog, r = guardRule k r0) ∨ (p ∈ Δ.rewPreds ∧ r = copyRule Δ k p))
    {O O' : Finset ℕ} (hOO' : O ⊆ O') (hRc : rw.prog.consts ⊆ O')
    {s : Set GroundAtom} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ Δ.preds ∧ a.args.length = a.pred.arity ∧ ∀ c ∈ a.args, c ∈ O) :
    ∀ m ≤ rw.strat.numStrata + 1, ∀ a : GroundAtom, (clampedStratum rw a.pred < m →
        (a.mapPred (renameRewPred k) ∈
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) m ↔
         a ∈ rw.prog.evalStrata (clampedStratum rw) (O ∪ rw.prog.consts) (augState Δ O s) m)) ∧
      (m ≤ clampedStratum rw a.pred →
        a.mapPred (renameRewPred k) ∉
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) m) := by
  intro m hm
  set Orw := O ∪ rw.prog.consts
  have hOrwO' : Orw ⊆ O' := Finset.union_subset hOO' hRc
  have hdom_iff := rwDomPred_evalStrata_iff Δ D k rw.prog.consts hdom_in_orig hdom_in_const
    hdom_only hdom_str hOO' (s := s) hasS
  induction m with
  | zero =>
    intro a
    refine ⟨fun hlt => by omega, fun _ hin => ?_⟩
    exact (liftState_no_derived O s hasS _ hin).2.1 k a.pred rfl
  | succ m ih =>
    have hm_le : m ≤ rw.strat.numStrata + 1 := Nat.le_of_succ_le hm
    set Pprev := (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
      (liftState O s hasS) m
    set Rprev := rw.prog.evalStrata (clampedStratum rw) Orw (augState Δ O s) m
    have hge_not : ∀ a : GroundAtom, m + 1 ≤ clampedStratum rw a.pred →
        a.mapPred (renameRewPred k) ∉
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) (m + 1) := by
      have hle : OrderHom.lfp (stratumStep (compileDomain Δ D).rules
            (compileDomain Δ D).stratum m O' Pprev) ≤
          { x | ∀ a : GroundAtom, x = a.mapPred (renameRewPred k) →
                clampedStratum rw a.pred < m + 1 } := by
        apply OrderHom.lfp_le
        intro x hx a hxa
        subst hxa
        rcases hx with hp | ⟨r, hr, hstr, θ, -, -, hhead⟩
        · by_contra hnot
          have hge : m ≤ clampedStratum rw a.pred := by omega
          exact (ih hm_le a).2 hge hp
        · have hpred : r.head.pred = renameRewPred k a.pred :=
            (congrArg GroundAtom.pred hhead).symm
          rcases hrules_only r hr a.pred hpred with ⟨r0, hr0, rfl⟩ | ⟨hp, rfl⟩
          · have hpeq : r0.head.pred = a.pred := renameRewPred_injective k hpred
            rw [← hpeq]
            change (compileDomain Δ D).stratum (renameRewPred k r0.head.pred) = m at hstr
            rw [hstr_match r0.head.pred (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))] at hstr
            omega
          · rw [copyRule_def, hstr_match a.pred (Or.inr (Or.inr hp))] at hstr
            omega
      intro a hge hin
      have := hle hin a rfl
      omega
    have hfwd_all :
        OrderHom.lfp (stratumStep (compileDomain Δ D).rules
          (compileDomain Δ D).stratum m O' Pprev) ≤
        { x | (∀ a0 : GroundAtom, x = ⟨Δ.srcPred a0.pred, a0.args⟩ → a0 ∈ augState Δ O s) ∧
              (∀ args, x = ⟨rwDomPred k, args⟩ → ∃ c ∈ Orw, args = [c]) ∧
              (∀ a : GroundAtom, x = a.mapPred (renameRewPred k) →
                clampedStratum rw a.pred < m + 1 →
                a ∈ rw.prog.evalStrata (clampedStratum rw) Orw (augState Δ O s) (m + 1)) } := by
      apply OrderHom.lfp_le
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · intro a0 hxa0
        subst hxa0
        have hsrc_base : Δ.srcPred a0.pred = predS ∨ Δ.srcPred a0.pred = predOrig ∨
            ∃ q, Δ.srcPred a0.pred = shiftBase q := by
          dsimp only [EKABDomain.srcPred_def]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨a0.pred, rfl⟩)
        rcases hx with hp | ⟨r, hr, -, θ, -, -, hhead⟩
        · have hmem := (derivedModel_base_iff Δ D O' (liftState O s hasS) hsrc_base m).mp hp
          dsimp only [EKABDomain.srcPred_def] at hmem
          split_ifs at hmem with hdom
          · rcases hmem with ⟨a1, _, heq⟩ | ⟨o, ho, heq⟩ | ⟨_, heq⟩
            · exact False.elim (shiftBase_ne_predOrig a1.pred (congrArg GroundAtom.pred heq).symm)
            · have hargs_eq : a0.args = [o] := congrArg GroundAtom.args heq
              right; refine ⟨o, ho, ?_⟩
              cases a0; simp only at hdom hargs_eq; rw [hdom, hargs_eq]
            · exact False.elim (predS_ne_predOrig (congrArg GroundAtom.pred heq).symm)
          · rcases hmem with ⟨a1, ha1, heq⟩ | ⟨o, _, heq⟩ | ⟨_, heq⟩
            · cases a0; cases a1
              simp only [GroundAtom.mapPred_def, GroundAtom.mk.injEq] at heq
              have hp_eq := shiftBase_injective heq.1
              have hargs_eq := heq.2
              subst hp_eq; subst hargs_eq; exact Or.inl ha1
            · exact False.elim (shiftBase_ne_predOrig a0.pred (congrArg GroundAtom.pred heq))
            · exact False.elim (shiftBase_ne_predS a0.pred (congrArg GroundAtom.pred heq))
        · exfalso
          have hne := compileDomain_rule_head_ne_base Δ D hr
          have hphead : r.head.pred = Δ.srcPred a0.pred := (congrArg GroundAtom.pred hhead).symm
          rcases hsrc_base with h | h | ⟨q0, h⟩
          · exact hne.1 (hphead.trans h)
          · exact hne.2.1 (hphead.trans h)
          · exact hne.2.2 q0 (hphead.trans h)
      · intro args hxa
        subst hxa
        rcases hx with hp | ⟨r, hr, hstr, θ, -, hbody, hhead⟩
        · cases m with
          | zero =>
            exact False.elim ((liftState_no_derived O s hasS _ hp).2.2 k rfl)
          | succ m' =>
            exact (hdom_iff (m' + 1) (Nat.succ_pos m') args).mp hp
        · have hrpred : r.head.pred = rwDomPred k := (congrArg GroundAtom.pred hhead).symm
          have hmem := hdom_only r hr hrpred
          simp only [domRules_def, List.mem_cons, List.mem_map] at hmem
          rcases hmem with rfl | ⟨c, hc, rfl⟩
          · have hbl := hbody ⟨true, ⟨predOrig, [.var 0]⟩⟩ List.mem_cons_self
            dsimp only [Literal.holdsAt_def] at hbl
            simp only [↓reduceIte, Atom.ground_def, List.map_cons, List.map_nil,
              Term.eval_eq1] at hbl
            have haug_dom := hbl.1 ⟨Δ.domPred, [θ 0]⟩ (by simp [EKABDomain.srcPred_def])
            rcases haug_dom with hs_dom | ⟨o, ho, heq⟩
            · exact False.elim (Δ.domPred_not_mem_preds ((hs_wf _ hs_dom).1))
            · have hθ0 : θ 0 = o := by
                simpa only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] using heq
              refine ⟨o, Finset.mem_union_left _ ho, ?_⟩
              have hargs : args = [θ 0] := by
                simpa [Atom.ground_def, Term.eval_eq1] using congrArg GroundAtom.args hhead
              rw [hargs, hθ0]
          · refine ⟨c, Finset.mem_union_right _ (Finset.mem_toList.mp hc), ?_⟩
            simpa [Atom.ground_def, Term.eval_eq2] using congrArg GroundAtom.args hhead
      · intro a hxa hlt
        subst hxa
        rcases hx with hp | ⟨r, hr, hstr, θ, hθ, hbody, hhead⟩
        · have hltm : clampedStratum rw a.pred < m := by
            by_contra hnot
            exact (ih hm_le a).2 (by omega) hp
          exact evalStrata_mono_step _ _ _ _ m (((ih hm_le a).1 hltm).mp hp)
        · have hpred : r.head.pred = renameRewPred k a.pred :=
            (congrArg GroundAtom.pred hhead).symm
          rcases hrules_only r hr a.pred hpred with ⟨r0, hr0, rfl⟩ | ⟨hpΔ, rfl⟩
          · have haeq : a = r0.head.ground θ := by
              cases a with
              | mk pa argsa =>
                simp only [GroundAtom.mapPred_def, guardRule_def, Atom.mapPred_def,
                  Atom.ground_def, GroundAtom.mk.injEq] at hhead
                exact congrArg₂ GroundAtom.mk (renameRewPred_injective k hhead.1) hhead.2
            have hθ_Orw : ∀ v ∈ r0.vars, θ v ∈ Orw := by
              intro v hv
              have hgl : Literal.mk true ⟨rwDomPred k, [.var v]⟩ ∈ (guardRule k r0).body := by
                simp only [guardRule_def, List.mem_append, List.mem_map, Finset.mem_toList]
                exact Or.inr ⟨v, hv, rfl⟩
              have hbl := hbody _ hgl
              dsimp only [Literal.holdsAt_def] at hbl
              simp only [↓reduceIte, Atom.ground_def, List.map_cons, List.map_nil,
                Term.eval_eq1] at hbl
              obtain ⟨c, hc, heq⟩ := hbl.2.1 [θ v] rfl
              simp only [List.cons.injEq, and_true] at heq
              rw [heq]; exact hc
            rw [haeq]
            change r0.head.ground θ ∈
              OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) m Orw Rprev)
            rw [← OrderHom.map_lfp]
            refine Or.inr ⟨r0, hr0, ?_, θ, hθ_Orw, fun l0 hl0 => ?_, rfl⟩
            · rw [← hstr_match r0.head.pred (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
              exact hstr
            · have hgl : l0.mapPred (renameRewPred k) ∈ (guardRule k r0).body := by
                simp only [guardRule_def, List.mem_append, List.mem_map]
                exact Or.inl ⟨l0, hl0, rfl⟩
              have hbl := hbody _ hgl
              dsimp only [Literal.holdsAt_def] at hbl ⊢
              have hhead_lt := rw.strat.head_lt r0 hr0
              have hm_eq : clampedStratum rw r0.head.pred = m := by
                rw [← hstr_match r0.head.pred (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
                exact hstr
              cases hpos : l0.pos
              · simp only [Literal.mapPred_def, hpos, Bool.false_eq_true, ↓reduceIte] at hbl ⊢
                have hneg_lt := rw.strat.neg_lt r0 hr0 l0 hl0 hpos
                have hl_lt : clampedStratum rw l0.atom.pred < m := by
                  rw [clampedStratum_eq_of_lt rw (by omega)]
                  rw [clampedStratum_eq_of_lt rw hhead_lt] at hm_eq
                  omega
                intro hin
                exact hbl (((ih hm_le (l0.atom.ground θ)).1 hl_lt).mpr hin)
              · simp only [Literal.mapPred_def, hpos, ↓reduceIte] at hbl ⊢
                have hpos_le := rw.strat.pos_le r0 hr0 l0 hl0 hpos
                have hl_le : clampedStratum rw l0.atom.pred < m + 1 := by
                  rw [clampedStratum_eq_of_lt rw (by omega)]
                  rw [clampedStratum_eq_of_lt rw hhead_lt] at hm_eq
                  omega
                exact hbl.2.2 (l0.atom.ground θ) rfl hl_le
          · have hbl := hbody ⟨true, ⟨Δ.srcPred a.pred, varTerms a.pred.arity⟩⟩
              List.mem_cons_self
            dsimp only [Literal.holdsAt_def] at hbl
            simp only [↓reduceIte] at hbl
            have ha_args : a.args = (varTerms a.pred.arity).map (Term.eval θ) := by
              have := congrArg GroundAtom.args hhead
              simpa only [GroundAtom.mapPred_def, copyRule_def, Atom.ground_def] using this
            have ha_mem : a ∈ augState Δ O s := by
              apply hbl.1 a
              simp only [Atom.ground_def, ha_args]
            exact base_subset_evalStrata rw.prog (clampedStratum rw) Orw (augState Δ O s) (m + 1)
              ha_mem
    have hbwd : ∀ a : GroundAtom, clampedStratum rw a.pred < m + 1 →
        a ∈ rw.prog.evalStrata (clampedStratum rw) Orw (augState Δ O s) (m + 1) →
        a.mapPred (renameRewPred k) ∈
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) (m + 1) := by
      have hle : OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) m Orw Rprev) ≤
          { a | clampedStratum rw a.pred < m + 1 →
                a.mapPred (renameRewPred k) ∈
                  (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
                    (liftState O s hasS) (m + 1) } := by
        apply OrderHom.lfp_le
        intro a ha hlt
        rcases ha with hp | ⟨r0, hr0, hstr, θ, hθ, hbody, rfl⟩
        · by_cases hltm : clampedStratum rw a.pred < m
          · exact evalStrata_mono_step _ _ _ _ m (((ih hm_le a).1 hltm).mpr hp)
          · have heqm : clampedStratum rw a.pred = m := by omega
            have ha_in_aug : a ∈ augState Δ O s := by
              have hbase_or : ∀ j,
                  a ∈ rw.prog.evalStrata (clampedStratum rw) Orw (augState Δ O s) j →
                  j ≤ clampedStratum rw a.pred → a ∈ augState Δ O s := by
                intro j
                induction j with
                | zero => intro h _; exact h
                | succ j ihj =>
                  intro hj hle_j
                  have hsub : OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) j Orw
                        (rw.prog.evalStrata (clampedStratum rw) Orw (augState Δ O s) j)) ≤
                      { x | x ∈ rw.prog.evalStrata (clampedStratum rw) Orw (augState Δ O s) j ∨
                            clampedStratum rw x.pred = j } := by
                    apply OrderHom.lfp_le
                    intro x hx
                    rcases hx with h1 | ⟨r, -, hs', -, -, -, rfl⟩
                    · exact Or.inl h1
                    · exact Or.inr hs'
                  rcases hsub hj with hprev | hstr_eq
                  · exact ihj hprev (Nat.le_of_succ_le hle_j)
                  · omega
              exact hbase_or m hp (by omega)
            have haug_wf : a.pred ∈ Δ.rewPreds ∧ a.args.length = a.pred.arity ∧
                (∀ c ∈ a.args, c ∈ O) ∧
                ⟨Δ.srcPred a.pred, a.args⟩ ∈ liftState O s hasS := by
              rcases ha_in_aug with ha_s | ⟨o, ho, rfl⟩
              · obtain ⟨hpΔ, har, hargs⟩ := hs_wf a ha_s
                have hne : a.pred ≠ Δ.domPred := fun h => Δ.domPred_not_mem_preds (h ▸ hpΔ)
                refine ⟨List.mem_cons_of_mem _ hpΔ, har, hargs, ?_⟩
                simp only [EKABDomain.srcPred_def, hne, ↓reduceIte]
                exact Or.inl ⟨a, ha_s, rfl⟩
              · refine ⟨List.mem_cons_self, rfl, fun c hc => by
                    simp only [List.mem_singleton] at hc; subst hc; exact ho, ?_⟩
                simp only [EKABDomain.srcPred_def, ↓reduceIte]
                exact Or.inr (Or.inl ⟨o, ho, rfl⟩)
            obtain ⟨hpΔ, har, hargs, hlift⟩ := haug_wf
            obtain ⟨θ, hθv, hθeq⟩ := exists_theta_varTerms (p := Δ.srcPred a.pred)
              (fun c hc => hOO' (hargs c hc))
            change a.mapPred (renameRewPred k) ∈
              OrderHom.lfp (stratumStep (compileDomain Δ D).rules
                (compileDomain Δ D).stratum m O' Pprev)
            rw [← OrderHom.map_lfp]
            refine Or.inr ⟨copyRule Δ k a.pred, hcopy_in a.pred hpΔ, ?_, θ, ?_, ?_, ?_⟩
            · rw [copyRule_def, hstr_match a.pred (Or.inr (Or.inr hpΔ))]; exact heqm
            · intro v hv
              dsimp only [DatalogRule.vars_def, copyRule_def] at hv
              simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty,
                Finset.mem_union] at hv
              have hv' : v ∈ (Atom.mk (Δ.srcPred a.pred) (varTerms a.args.length)).vars := by
                rw [har]
                rcases hv with h1 | h2
                · simpa only [Atom.vars_def] using h1
                · exact h2
              exact hθv v hv'
            · intro l hl
              simp only [copyRule_def, List.mem_singleton] at hl
              subst hl
              dsimp only [Literal.holdsAt_def]
              simp only [↓reduceIte]
              have hge : (Atom.mk (Δ.srcPred a.pred) (varTerms a.pred.arity)).ground θ =
                  ⟨Δ.srcPred a.pred, a.args⟩ := by
                simp only [Atom.ground_def, GroundAtom.mk.injEq, true_and]
                rw [← har]; exact hθeq
              rw [hge]
              have hsrc_base : Δ.srcPred a.pred = predS ∨ Δ.srcPred a.pred = predOrig ∨
                  ∃ q, Δ.srcPred a.pred = shiftBase q := by
                dsimp only [EKABDomain.srcPred_def]
                split_ifs
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr ⟨a.pred, rfl⟩)
              exact (derivedModel_base_iff Δ D O' (liftState O s hasS) hsrc_base (m + 1)).mpr hlift
            · cases a with
              | mk pa argsa =>
                simp only [copyRule_def, Atom.ground_def, GroundAtom.mapPred_def,
                  GroundAtom.mk.injEq, true_and]
                rw [← har]; exact hθeq.symm
        · change (r0.head.ground θ).mapPred (renameRewPred k) ∈
            OrderHom.lfp (stratumStep (compileDomain Δ D).rules
              (compileDomain Δ D).stratum m O' Pprev)
          rw [← OrderHom.map_lfp]
          refine Or.inr ⟨guardRule k r0, hrules_in r0 hr0, ?_, θ, ?_, ?_, rfl⟩
          · change (compileDomain Δ D).stratum (renameRewPred k r0.head.pred) = m
            rw [hstr_match r0.head.pred (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
            exact hstr
          · intro v hv
            rw [vars_guardRule] at hv
            exact hOrwO' (hθ v hv)
          · intro l hl
            simp only [guardRule_def, List.mem_append, List.mem_map, Finset.mem_toList] at hl
            rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, hv, rfl⟩
            · have hbl := hbody l0 hl0
              dsimp only [Literal.holdsAt_def] at hbl ⊢
              have hhead_lt := rw.strat.head_lt r0 hr0
              cases hpos : l0.pos
              · simp only [Literal.mapPred_def, hpos, Bool.false_eq_true, ↓reduceIte] at hbl ⊢
                have hneg_lt := rw.strat.neg_lt r0 hr0 l0 hl0 hpos
                have hl_lt : clampedStratum rw l0.atom.pred < m := by
                  rw [clampedStratum_eq_of_lt rw (by omega)]
                  rw [clampedStratum_eq_of_lt rw hhead_lt] at hstr
                  omega
                intro hin
                exact hbl (((ih hm_le (l0.atom.ground θ)).1 hl_lt).mp hin)
              · simp only [Literal.mapPred_def, hpos, ↓reduceIte] at hbl ⊢
                have hpos_le := rw.strat.pos_le r0 hr0 l0 hl0 hpos
                have hl_le : clampedStratum rw l0.atom.pred < m + 1 := by
                  rw [clampedStratum_eq_of_lt rw (by omega)]
                  rw [clampedStratum_eq_of_lt rw hhead_lt] at hstr
                  omega
                exact hbl hl_le
            · dsimp only [Literal.holdsAt_def]
              simp only [↓reduceIte, Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1]
              exact (hdom_iff (m + 1) (Nat.succ_pos m) [θ v]).mpr ⟨θ v, hθ v hv, rfl⟩
      exact fun a hlt hin => hle hin hlt
    intro a
    exact ⟨fun hlt => ⟨fun h => (hfwd_all h).2.2 a rfl hlt, fun h => hbwd a hlt h⟩, hge_not a⟩

private theorem state_adom_subset {s : State} {O : Finset ℕ}
    (h : ∀ a ∈ s, ∀ c ∈ a.args, c ∈ O) : s.adom ⊆ O := by
  intro c hc
  rw [State.adom_def] at hc
  induction s with
  | nil => simp at hc
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset] at hc
    rcases hc with hhd | htl
    · exact h hd List.mem_cons_self c hhd
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) htl

private theorem augStateList_mem_adom {Δ : EKABDomain} {objs : List ℕ} {s : State}
    {o : ℕ} (ho : o ∈ objs.toFinset) : o ∈ (augStateList Δ objs s).adom := by
  have hmem : ⟨Δ.domPred, [o]⟩ ∈ augStateList Δ objs s :=
    List.mem_append_right s (List.mem_map.mpr ⟨o, List.mem_toFinset.mp ho, rfl⟩)
  exact mem_adom_of_mem_state hmem List.mem_cons_self

private theorem augStateList_wf {Δ : EKABDomain} {objs : List ℕ} {s : State}
    (hs_wf : ∀ a ∈ s, a.pred ∈ Δ.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ objs.toFinset) :
    (∀ a ∈ augStateList Δ objs s, a.pred ∈ Δ.rewSig ∧ a.args.length = a.pred.arity) ∧
    (augStateList Δ objs s).adom = objs.toFinset := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with hs | hex
    · obtain ⟨hp, har, _⟩ := hs_wf a hs
      exact ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hp), har⟩
    · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hex
      exact ⟨List.mem_toFinset.mpr List.mem_cons_self, rfl⟩
  · apply Finset.Subset.antisymm
    · apply state_adom_subset
      intro a ha c hc
      rcases List.mem_append.mp ha with hs | hex
      · exact (hs_wf a hs).2.2 c hc
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hex
        simp only [List.mem_singleton] at hc; subst hc
        exact List.mem_toFinset.mpr ho
    · intro o ho
      exact augStateList_mem_adom ho

private theorem namespace_final_iff (Δ : EKABDomain) (D : DomainRewriting Δ)
    {T_q : UCQ} {fv : List ℕ} (k : ℕ) (rw : DatalogNegRewriting Δ.rewSig Δ.tbox T_q fv)
    (hstr_match : ∀ p, (p = rw.ansPred ∨ p ∈ rw.prog.preds ∨ p ∈ Δ.rewPreds) →
      (compileDomain Δ D).stratum (renameRewPred k p) = clampedStratum rw p)
    (hrules_in : ∀ r ∈ rw.prog, guardRule k r ∈ (compileDomain Δ D).rules)
    (hdom_in_orig : ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩ ∈
      (compileDomain Δ D).rules)
    (hdom_in_const : ∀ c ∈ rw.prog.consts,
      ⟨⟨rwDomPred k, [.const c]⟩, []⟩ ∈ (compileDomain Δ D).rules)
    (hdom_only : ∀ r ∈ (compileDomain Δ D).rules, r.head.pred = rwDomPred k →
      r ∈ domRules k rw.prog.consts)
    (hdom_str : (compileDomain Δ D).stratum (rwDomPred k) = 0)
    (hcopy_in : ∀ p ∈ Δ.rewPreds, copyRule Δ k p ∈ (compileDomain Δ D).rules)
    (hrules_only : ∀ r ∈ (compileDomain Δ D).rules, ∀ p, r.head.pred = renameRewPred k p →
      (∃ r0 ∈ rw.prog, r = guardRule k r0) ∨ (p ∈ Δ.rewPreds ∧ r = copyRule Δ k p))
    (hnum_le : rw.strat.numStrata + 1 ≤ maxRewStrata D)
    {objs : List ℕ} {O' : Finset ℕ} (hOO' : objs.toFinset ⊆ O') (hRc : rw.prog.consts ⊆ O')
    {s : State} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ Δ.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ objs.toFinset)
    (args : List ℕ) :
    ⟨renameRewPred k rw.ansPred, args⟩ ∈
        (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
          (liftState objs.toFinset { a | a ∈ s } hasS) (compileDomain Δ D).numStrata ↔
      ⟨rw.ansPred, args⟩ ∈ rw.prog.herbrandModel rw.strat (augStateList Δ objs s) := by
  have hlt : (compileDomain Δ D).stratum (renameRewPred k rw.ansPred) <
      rw.strat.numStrata + 1 := by
    rw [hstr_match rw.ansPred (Or.inl rfl)]
    exact Nat.lt_succ_of_le (clampedStratum_le rw rw.ansPred)
  have hle_num : rw.strat.numStrata + 1 ≤ (compileDomain Δ D).numStrata := by
    change rw.strat.numStrata + 1 ≤ maxRewStrata D + 1; omega
  rw [evalStrata_iff_of_stratum_lt _ _ _ _ hle_num hlt]
  have hsim := (namespace_simulation Δ D k rw hstr_match hrules_in hdom_in_orig hdom_in_const
    hdom_only hdom_str hcopy_in hrules_only (s := { a | a ∈ s }) hOO' hRc hasS hs_wf
    (rw.strat.numStrata + 1) le_rfl ⟨rw.ansPred, args⟩).1
    (Nat.lt_succ_of_le (clampedStratum_le rw rw.ansPred))
  change (GroundAtom.mk rw.ansPred args).mapPred (renameRewPred k) ∈ _ ↔ _
  rw [hsim, evalStrata_step_idle, augState_eq_list]
  have hadom_eq := (augStateList_wf hs_wf).2
  rw [DatalogProgram.herbrandModel_def, DatalogProgram.model_def, hadom_eq]

/-- `predPBot` holds in `derivedModel` iff `s ∪ T` is inconsistent. -/
theorem derivedModel_pbot_iff (task : EKABTask) (D : DomainRewriting task.domain)
    {s : State} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ⟨predPBot, []⟩ ∈ pddlTask.derivedModel (liftState task.objs.toFinset { a | a ∈ s } hasS) ↔
      ¬ Consistent s task.domain.tbox := by
  intro pddlTask
  set O := task.objs.toFinset
  set O' := pddlTask.objs.toFinset
  have hOO' : O ⊆ O' := by
    simp only [O, O', pddlTask, List.toFinset_append]; exact Finset.subset_union_left
  have hRc : D.rwBot.prog.consts ⊆ O' := by
    intro c hc
    simp only [O', pddlTask, List.toFinset_append, Finset.mem_union, DomainRewriting.allConsts_def,
      List.mem_toFinset]
    exact Or.inr (Or.inl (Finset.mem_toList.mpr hc))
  have haug := augStateList_wf hs_wf
  have hdom_head : ∀ k cs r, r ∈ domRules k cs → r.head.pred = rwDomPred k := by
    intro k cs r hr
    simp only [domRules_def, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hdom_only : ∀ r ∈ (compileDomain task.domain D).rules, r.head.pred = rwDomPred 0 →
      r ∈ domRules 0 D.rwBot.prog.consts := by
    intro r hr hp
    simp only [compileDomain_def, List.mem_append, List.mem_singleton, List.mem_map, copyRules_def,
      List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
    rcases hr with (((⟨r0, _, rfl⟩ | hdom) | ⟨p, _, rfl⟩) |
        ⟨u, hu, (⟨r0, _, rfl⟩ | hdom) | ⟨p, _, rfl⟩⟩) | rfl
    · exact False.elim ((rwDomPred_ne_renameRewPred 0 0 r0.head.pred).symm hp)
    · exact hdom
    · exact False.elim ((rwDomPred_ne_renameRewPred 0 0 p).symm hp)
    · exact False.elim ((rwDomPred_ne_renameRewPred 0 _ r0.head.pred).symm hp)
    · have hpos := (ucqIndex_pos hu).1
      rw [hdom_head _ _ _ hdom] at hp
      exact False.elim (rwDomPred_ne_of_ne (by omega) hp.symm)
    · exact False.elim ((rwDomPred_ne_renameRewPred 0 _ p).symm hp)
    · exact False.elim (predPBot_ne_rwDomPred 0 hp)
  have hbot_only : ∀ r ∈ (compileDomain task.domain D).rules, ∀ p, r.head.pred = renameRewPred 0 p →
      (∃ r0 ∈ D.rwBot.prog, r = guardRule 0 r0) ∨
        (p ∈ task.domain.rewPreds ∧ r = copyRule task.domain 0 p) := by
    intro r hr p hp
    simp only [compileDomain_def, List.mem_append, List.mem_singleton, List.mem_map, copyRules_def,
      List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
    rcases hr with (((⟨r0, hr0, rfl⟩ | hdom) | ⟨q, hq, rfl⟩) |
        ⟨u, hu, (⟨r0, _, rfl⟩ | hdom) | ⟨q, _, rfl⟩⟩) | rfl
    · exact Or.inl ⟨r0, hr0, rfl⟩
    · rw [hdom_head _ _ _ hdom] at hp
      exact False.elim (rwDomPred_ne_renameRewPred 0 0 p hp)
    · have hqp := renameRewPred_injective 0 hp; subst hqp; exact Or.inr ⟨hq, rfl⟩
    · have hpos := (ucqIndex_pos hu).1
      exact False.elim (renameRewPred_ne_of_ne (by omega) r0.head.pred p hp)
    · rw [hdom_head _ _ _ hdom] at hp
      exact False.elim (rwDomPred_ne_renameRewPred _ 0 p hp)
    · have hpos := (ucqIndex_pos hu).1
      exact False.elim (renameRewPred_ne_of_ne (by omega) q p hp)
    · exact False.elim (predPBot_ne_renameRewPred 0 p hp)
  have hpbot_iff_ans :
      ⟨predPBot, []⟩ ∈ pddlTask.derivedModel (liftState O { a | a ∈ s } hasS) ↔
      ⟨renameRewPred 0 D.rwBot.ansPred, []⟩ ∈
        pddlTask.derivedModel (liftState O { a | a ∈ s } hasS) := by
    set prev := (compileDomain task.domain D).rules.evalStrata (compileDomain task.domain D).stratum
      O' (liftState O { a | a ∈ s } hasS) (maxRewStrata D)
    have hlt_ans : (compileDomain task.domain D).stratum (renameRewPred 0 D.rwBot.ansPred) <
        maxRewStrata D := by
      rw [compileDomain_stratum_bot task.domain D (Or.inl rfl)]
      have h1 := clampedStratum_le D.rwBot D.rwBot.ansPred
      have h2 := maxRewStrata_ge_bot D
      omega
    have hprev_eq :
        ⟨renameRewPred 0 D.rwBot.ansPred, []⟩ ∈
          (compileDomain task.domain D).rules.evalStrata
            (compileDomain task.domain D).stratum O'
            (liftState O { a | a ∈ s } hasS) (maxRewStrata D + 1) ↔
        ⟨renameRewPred 0 D.rwBot.ansPred, []⟩ ∈ prev :=
      evalStrata_eq_of_stratum_lt _ _ _ _ hlt_ans
    have hnot_pbot_prev : ∀ y ∈ prev, y.pred ≠ predPBot := by
      have hnot : ∀ j ≤ maxRewStrata D, ∀ y ∈ (compileDomain task.domain D).rules.evalStrata
          (compileDomain task.domain D).stratum O' (liftState O { a | a ∈ s } hasS) j,
          y.pred ≠ predPBot := by
        intro j hj
        induction j with
        | zero => intro y hy; exact (liftState_no_derived _ _ _ y hy).1
        | succ j ihj =>
          have hsub : OrderHom.lfp (stratumStep (compileDomain task.domain D).rules
                (compileDomain task.domain D).stratum j O'
                ((compileDomain task.domain D).rules.evalStrata
                  (compileDomain task.domain D).stratum O'
                  (liftState O { a | a ∈ s } hasS) j)) ≤
              { y | y.pred ≠ predPBot } := by
            apply OrderHom.lfp_le
            intro y hy
            rcases hy with h1 | ⟨r', -, hstr', -, -, -, rfl⟩
            · exact ihj (Nat.le_of_succ_le hj) y h1
            · intro hpeq
              change r'.head.pred = predPBot at hpeq
              rw [hpeq, compileDomain_stratum_pbot] at hstr'
              omega
          exact fun y hy => hsub hy
      exact hnot (maxRewStrata D) le_rfl
    constructor
    · intro h
      have hle : OrderHom.lfp (stratumStep (compileDomain task.domain D).rules
            (compileDomain task.domain D).stratum (maxRewStrata D) O' prev) ≤
          { x | (x.pred ≠ predPBot → x ∈ prev) ∧
                (x.pred = predPBot → ⟨renameRewPred 0 D.rwBot.ansPred, []⟩ ∈ prev) } := by
        apply OrderHom.lfp_le
        intro x hx
        rcases hx with hp | ⟨r, hr, hstr, θ, -, hbody, rfl⟩
        · exact ⟨fun _ => hp, fun heq => False.elim (hnot_pbot_prev x hp heq)⟩
        · simp only [compileDomain_def, List.mem_append, List.mem_singleton, List.mem_map,
            copyRules_def, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
          rcases hr with (((⟨r0, hr0, rfl⟩ | hdom) | ⟨p, hp, rfl⟩) |
              ⟨u, hu, (⟨r0, hr0, rfl⟩ | hdom) | ⟨p, hp, rfl⟩⟩) | rfl
          · exfalso
            change (compileDomain task.domain D).stratum (renameRewPred 0 r0.head.pred) =
              maxRewStrata D at hstr
            rw [compileDomain_stratum_bot task.domain D
              (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))] at hstr
            have h1 := clampedStratum_le D.rwBot r0.head.pred
            have h2 := maxRewStrata_ge_bot D; omega
          · exfalso
            rw [hdom_head _ _ _ hdom, compileDomain_stratum_rwDomPred_bot] at hstr
            have h2 := maxRewStrata_ge_bot D; omega
          · exfalso
            change (compileDomain task.domain D).stratum (renameRewPred 0 p) =
              maxRewStrata D at hstr
            rw [compileDomain_stratum_bot task.domain D (Or.inr (Or.inr hp))] at hstr
            have h1 := clampedStratum_le D.rwBot p
            have h2 := maxRewStrata_ge_bot D; omega
          · exfalso
            have h2 := maxRewStrata_ge_ucq D hu
            change (compileDomain task.domain D).stratum
              (renameRewPred (ucqIndex task.domain u.1 u.2) r0.head.pred) = maxRewStrata D at hstr
            rw [compileDomain_stratum_ucq task.domain D hu
              (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))] at hstr
            have h1 := clampedStratum_le (D.rwUCQ u hu) r0.head.pred; omega
          · exfalso
            rw [hdom_head _ _ _ hdom, compileDomain_stratum_rwDomPred_ucq task.domain D hu] at hstr
            have h2 := maxRewStrata_ge_ucq D hu; omega
          · exfalso
            have h2 := maxRewStrata_ge_ucq D hu
            change (compileDomain task.domain D).stratum
              (renameRewPred (ucqIndex task.domain u.1 u.2) p) = maxRewStrata D at hstr
            rw [compileDomain_stratum_ucq task.domain D hu (Or.inr (Or.inr hp))] at hstr
            have h1 := clampedStratum_le (D.rwUCQ u hu) p; omega
          · refine ⟨fun hne => False.elim (hne rfl), fun _ => ?_⟩
            have hbl := hbody ⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩ List.mem_cons_self
            dsimp only [Literal.holdsAt_def] at hbl
            simp only [↓reduceIte, Atom.ground_def, List.map_nil] at hbl
            exact hbl.1 (predPBot_ne_renameRewPred 0 D.rwBot.ansPred).symm
      exact hprev_eq.mpr ((hle h).2 rfl)
    · intro h
      have h' := hprev_eq.mp h
      change ⟨predPBot, []⟩ ∈ OrderHom.lfp (stratumStep (compileDomain task.domain D).rules
        (compileDomain task.domain D).stratum (maxRewStrata D) O' prev)
      rw [← OrderHom.map_lfp]
      refine Or.inr ⟨⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩,
        by simp [compileDomain_def], compileDomain_stratum_pbot task.domain D,
        fun _ => 0, fun v hv => by simp [DatalogRule.vars_def, Atom.vars_def] at hv,
        fun l hl => ?_, rfl⟩
      simp only [List.mem_singleton] at hl
      subst hl
      dsimp only [Literal.holdsAt_def]
      simp only [↓reduceIte, Atom.ground_def, List.map_nil]
      exact evalStrata_mono_step _ _ _ _ (maxRewStrata D) h'
  rw [hpbot_iff_ans]
  dsimp only [PDDLTask.derivedModel_def, pddlTask]
  have hsim := namespace_final_iff task.domain D 0 D.rwBot
    (fun p hp => compileDomain_stratum_bot task.domain D hp)
    (fun r hr => by
      simp only [compileDomain_def, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩))))
    (by
      simp only [compileDomain_def, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [domRules_def])))))
    (fun c hc => by
      simp only [compileDomain_def, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      simp only [domRules_def, List.mem_cons, List.mem_map]
      exact Or.inr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)
    hdom_only (compileDomain_stratum_rwDomPred_bot task.domain D)
    (fun p hp => by
      simp only [compileDomain_def, List.mem_append, copyRules_def, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
    hbot_only (maxRewStrata_ge_bot D) hOO' hRc hasS hs_wf []
  rw [hsim]
  have hcorr := D.rwBot.correct (augStateList task.domain task.objs s) (fun _ => 0)
    haug.1 (fun _ h => by cases h)
  simp only [List.map_nil] at hcorr
  rw [← hcorr]
  have hfresh : EntailsUCQ (augStateList task.domain task.objs s) task.domain.tbox (fun _ => 0)
      botUCQ ↔ EntailsUCQ s task.domain.tbox (fun _ => 0) botUCQ := by
    apply entailsUCQ_append_fresh
    intro a ha
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨task.domain.domPred_not_mem_tbox, by simp [botUCQ_def, UCQ.preds_def, CQ.preds_def,
      CQAtom.preds_eq2]⟩
  rw [hfresh]
  exact entails_botUCQ_iff_not_consistent s task.domain.tbox (fun _ => 0)

private theorem compileDomain_ucq_mem (Δ : EKABDomain) (D : DomainRewriting Δ)
    {q : UCQ} {fv : List ℕ} (hu : (q, fv) ∈ Δ.allUCQs) {x : DatalogRule}
    (hx : x ∈ ((D.rwUCQ (q, fv) hu).prog.map (guardRule (ucqIndex Δ q fv)) ++
        domRules (ucqIndex Δ q fv) (D.rwUCQ (q, fv) hu).prog.consts) ++
        copyRules Δ (ucqIndex Δ q fv)) :
    x ∈ (compileDomain Δ D).rules := by
  simp only [compileDomain_def, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists]
  rw [List.mem_append, List.mem_append] at hx
  exact Or.inl (Or.inr ⟨(q, fv), hu, hx⟩)

private theorem compileDomain_ucq_domOnly (Δ : EKABDomain) (D : DomainRewriting Δ)
    {q : UCQ} {fv : List ℕ} (hu : (q, fv) ∈ Δ.allUCQs)
    (hdom_head : ∀ j cs r, r ∈ domRules j cs → r.head.pred = rwDomPred j) :
    ∀ r ∈ (compileDomain Δ D).rules, r.head.pred = rwDomPred (ucqIndex Δ q fv) →
      r ∈ domRules (ucqIndex Δ q fv) (D.rwUCQ (q, fv) hu).prog.consts := by
  have huk_pos := (ucqIndex_pos hu).1
  have huk_uniq := (ucqIndex_pos hu).2
  intro r hr hp
  simp only [compileDomain_def, List.mem_append, List.mem_singleton, List.mem_map, copyRules_def,
    List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
  rcases hr with (((⟨r0, _, rfl⟩ | hdom) | ⟨p0, _, rfl⟩) |
      ⟨u, hu', (⟨r0, _, rfl⟩ | hdom) | ⟨p0, _, rfl⟩⟩) | rfl
  · exact False.elim ((rwDomPred_ne_renameRewPred _ 0 r0.head.pred).symm hp)
  · rw [hdom_head _ _ _ hdom] at hp
    exact False.elim (rwDomPred_ne_of_ne (by omega) hp.symm)
  · exact False.elim ((rwDomPred_ne_renameRewPred _ 0 p0).symm hp)
  · exact False.elim ((rwDomPred_ne_renameRewPred _ _ r0.head.pred).symm hp)
  · by_cases heq : u = (q, fv)
    · subst heq; exact hdom
    · have hne := huk_uniq u hu' heq
      rw [hdom_head _ _ _ hdom] at hp
      exact False.elim (rwDomPred_ne_of_ne hne hp)
  · exact False.elim ((rwDomPred_ne_renameRewPred _ _ p0).symm hp)
  · exact False.elim (predPBot_ne_rwDomPred _ hp)

private theorem compileDomain_ucq_rulesOnly (Δ : EKABDomain) (D : DomainRewriting Δ)
    {q : UCQ} {fv : List ℕ} (hu : (q, fv) ∈ Δ.allUCQs)
    (hdom_head : ∀ j cs r, r ∈ domRules j cs → r.head.pred = rwDomPred j) :
    ∀ r ∈ (compileDomain Δ D).rules, ∀ p,
      r.head.pred = renameRewPred (ucqIndex Δ q fv) p →
      (∃ r0 ∈ (D.rwUCQ (q, fv) hu).prog, r = guardRule (ucqIndex Δ q fv) r0) ∨
        (p ∈ Δ.rewPreds ∧ r = copyRule Δ (ucqIndex Δ q fv) p) := by
  have huk_pos := (ucqIndex_pos hu).1
  have huk_uniq := (ucqIndex_pos hu).2
  intro r hr p hp
  simp only [compileDomain_def, List.mem_append, List.mem_singleton, List.mem_map, copyRules_def,
    List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
  rcases hr with (((⟨r0, _, rfl⟩ | hdom) | ⟨p0, _, rfl⟩) |
      ⟨u, hu', (⟨r0, hr0, rfl⟩ | hdom) | ⟨p0, hp0, rfl⟩⟩) | rfl
  · exact False.elim (renameRewPred_ne_of_ne (by omega) r0.head.pred p hp)
  · rw [hdom_head _ _ _ hdom] at hp
    exact False.elim (rwDomPred_ne_renameRewPred 0 _ p hp)
  · exact False.elim (renameRewPred_ne_of_ne (by omega) p0 p hp)
  · by_cases heq : u = (q, fv)
    · subst heq; exact Or.inl ⟨r0, hr0, rfl⟩
    · have hne := huk_uniq u hu' heq
      exact False.elim (renameRewPred_ne_of_ne hne r0.head.pred p hp)
  · rw [hdom_head _ _ _ hdom] at hp
    exact False.elim (rwDomPred_ne_renameRewPred _ _ p hp)
  · by_cases heq : u = (q, fv)
    · subst heq; have hp_eq := renameRewPred_injective _ hp; subst hp_eq; exact Or.inr ⟨hp0, rfl⟩
    · have hne := huk_uniq u hu' heq
      exact False.elim (renameRewPred_ne_of_ne hne p0 p hp)
  · exact False.elim (predPBot_ne_renameRewPred _ p hp)

/-- Each UCQ answer predicate holds in `derivedModel` iff `s ∪ T ⊨ q(θ)`. -/
theorem derivedModel_ucq_iff (task : EKABTask) (D : DomainRewriting task.domain)
    {s : State} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset)
    {q : UCQ} {fv : List ℕ} (hu : (q, fv) ∈ task.domain.allUCQs)
    {θ : ℕ → ℕ} (hθ : ∀ v ∈ fv, θ v ∈ task.objs.toFinset) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ⟨ansPredOf D q fv, fv.map θ⟩ ∈
        pddlTask.derivedModel (liftState task.objs.toFinset { a | a ∈ s } hasS) ↔
      EntailsUCQ s task.domain.tbox θ q := by
  intro pddlTask
  set O := task.objs.toFinset
  set O' := pddlTask.objs.toFinset
  have hOO' : O ⊆ O' := by
    simp only [O, O', pddlTask, List.toFinset_append]; exact Finset.subset_union_left
  have hRc : (D.rwUCQ (q, fv) hu).prog.consts ⊆ O' := by
    intro c hc
    simp only [O', pddlTask, List.toFinset_append, Finset.mem_union, DomainRewriting.allConsts_def,
      List.mem_toFinset, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact Or.inr (Or.inr ⟨(q, fv), hu, Finset.mem_toList.mpr hc⟩)
  have haug := augStateList_wf hs_wf
  have hdom_head : ∀ j cs r, r ∈ domRules j cs → r.head.pred = rwDomPred j := by
    intro j cs r hr
    simp only [domRules_def, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hdom_only := compileDomain_ucq_domOnly task.domain D hu hdom_head
  have hrules_only := compileDomain_ucq_rulesOnly task.domain D hu hdom_head
  have hans : ansPredOf D q fv = renameRewPred (ucqIndex task.domain q fv)
      (D.rwUCQ (q, fv) hu).ansPred := by
    dsimp only [ansPredOf_def]; simp only [hu, ↓reduceDIte]
  rw [hans]
  dsimp only [PDDLTask.derivedModel_def, pddlTask]
  have h1 : ∀ r ∈ (D.rwUCQ (q, fv) hu).prog,
      guardRule (ucqIndex task.domain q fv) r ∈ (compileDomain task.domain D).rules :=
    fun r hr => compileDomain_ucq_mem task.domain D hu
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  have h2 : ⟨⟨rwDomPred (ucqIndex task.domain q fv), [.var 0]⟩,
        [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩ ∈ (compileDomain task.domain D).rules :=
    compileDomain_ucq_mem task.domain D hu
      (List.mem_append_left _ (List.mem_append_right _ (by simp [domRules_def])))
  have h3 : ∀ c ∈ (D.rwUCQ (q, fv) hu).prog.consts,
      ⟨⟨rwDomPred (ucqIndex task.domain q fv), [.const c]⟩, []⟩ ∈
        (compileDomain task.domain D).rules :=
    fun c hc => compileDomain_ucq_mem task.domain D hu
      (List.mem_append_left _ (List.mem_append_right _ (by
        simp only [domRules_def, List.mem_cons, List.mem_map]
        exact Or.inr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)))
  have h4 : ∀ p ∈ task.domain.rewPreds,
      copyRule task.domain (ucqIndex task.domain q fv) p ∈ (compileDomain task.domain D).rules :=
    fun p hp => compileDomain_ucq_mem task.domain D hu
      (List.mem_append_right _ (by simp only [copyRules_def, List.mem_map]; exact ⟨p, hp, rfl⟩))
  have hstr_u : ∀ p, (p = (D.rwUCQ (q, fv) hu).ansPred ∨
      p ∈ (D.rwUCQ (q, fv) hu).prog.preds ∨ p ∈ task.domain.rewPreds) →
      (compileDomain task.domain D).stratum (renameRewPred (ucqIndex task.domain q fv) p) =
        clampedStratum (D.rwUCQ (q, fv) hu) p :=
    fun p hp => @compileDomain_stratum_ucq task.domain D (q, fv) hu p hp
  have hdom_str_u : (compileDomain task.domain D).stratum
      (rwDomPred (ucqIndex task.domain q fv)) = 0 :=
    @compileDomain_stratum_rwDomPred_ucq task.domain D (q, fv) hu
  have hmax_u : (D.rwUCQ (q, fv) hu).strat.numStrata + 1 ≤ maxRewStrata D :=
    @maxRewStrata_ge_ucq task.domain D (q, fv) hu
  have hsim := namespace_final_iff task.domain D (ucqIndex task.domain q fv) (D.rwUCQ (q, fv) hu)
    hstr_u h1 h2 h3 hdom_only hdom_str_u
    h4 hrules_only hmax_u hOO' hRc hasS hs_wf (fv.map θ)
  have hcorr := (D.rwUCQ (q, fv) hu).correct (augStateList task.domain task.objs s) θ haug.1
    (fun v hv => augStateList_mem_adom (hθ v hv))
  have hfresh : EntailsUCQ (augStateList task.domain task.objs s) task.domain.tbox θ q ↔
      EntailsUCQ s task.domain.tbox θ q := by
    apply entailsUCQ_append_fresh
    intro a ha
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨task.domain.domPred_not_mem_tbox, task.domain.domPred_not_mem_ucq hu⟩
  exact hsim.trans (hcorr.symm.trans hfresh)

theorem liftState_def (O : Finset ℕ) (s : Set GroundAtom) (hasS : Bool) :
    liftState O s hasS = (
  { a | (∃ a0 ∈ s, a = a0.mapPred shiftBase) ∨
        (∃ o ∈ O, a = ⟨predOrig, [o]⟩) ∨
        (hasS = true ∧ a = ⟨predS, []⟩) }
) := rfl

end Papers.arxiv_2203_09361
