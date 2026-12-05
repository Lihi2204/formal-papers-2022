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
    a.pred ≠ predPBot ∧ ∀ k p, a.pred ≠ renameRewPred k p := by
  rcases ha with ⟨a0, _, rfl⟩ | ⟨o, _, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨shiftBase_ne_predPBot a0.pred, fun k p => shiftBase_ne_renameRewPred k a0.pred p⟩
  · exact ⟨predOrig_ne_predPBot, fun k p => predOrig_ne_renameRewPred k p⟩
  · exact ⟨predS_ne_predPBot, fun k p => predS_ne_renameRewPred k p⟩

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
        · right
          simp only [compileDomain_def, List.mem_append, List.mem_singleton,
            DatalogProgram.mapPred_def,
            List.mem_map, copyRules_def, List.mem_flatMap, List.mem_attach, true_and,
            Subtype.exists] at hr
          rcases hr with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) |
              ⟨_, _, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | rfl)
          · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
              fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
          · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
              fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
          · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
              fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
          · exact ⟨(predS_ne_renameRewPred _ _).symm, (predOrig_ne_renameRewPred _ _).symm,
              fun q => (shiftBase_ne_renameRewPred _ q _).symm⟩
          · exact ⟨predS_ne_predPBot.symm, predOrig_ne_predPBot.symm,
              fun q => (shiftBase_ne_predPBot q).symm⟩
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

private theorem vars_mapPred_rule (f : PredSym → PredSym) (r : DatalogRule) :
    (r.mapPred f).vars = r.vars := by
  dsimp only [DatalogRule.vars_def, DatalogRule.mapPred_def, Atom.mapPred_def, Atom.vars_def]
  congr 1
  generalize r.body = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.foldr_cons, Literal.mapPred_def,
    Atom.mapPred_def, ih]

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
    (hrules_in : ∀ r ∈ rw.prog, r.mapPred (renameRewPred k) ∈ (compileDomain Δ D).rules)
    (hcopy_in : ∀ p ∈ Δ.rewPreds, copyRule Δ k p ∈ (compileDomain Δ D).rules)
    (hrules_only : ∀ r ∈ (compileDomain Δ D).rules, ∀ p, r.head.pred = renameRewPred k p →
      (∃ r0 ∈ rw.prog, r = r0.mapPred (renameRewPred k)) ∨ (p ∈ Δ.rewPreds ∧ r = copyRule Δ k p))
    {O O' : Finset ℕ} (hOO' : O ⊆ O') {s : Set GroundAtom} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ Δ.preds ∧ a.args.length = a.pred.arity ∧ ∀ c ∈ a.args, c ∈ O) :
    ∀ m ≤ rw.strat.numStrata + 1, ∀ a : GroundAtom, (clampedStratum rw a.pred < m →
        (a.mapPred (renameRewPred k) ∈
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) m ↔
         a ∈ rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) m)) ∧
      (m ≤ clampedStratum rw a.pred →
        a.mapPred (renameRewPred k) ∉
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) m) := by
  intro m hm
  induction m with
  | zero =>
    intro a
    refine ⟨fun hlt => by omega, fun _ hin => ?_⟩
    exact (liftState_no_derived O s hasS _ hin).2 k a.pred rfl
  | succ m ih =>
    have hm_le : m ≤ rw.strat.numStrata + 1 := Nat.le_of_succ_le hm
    set Pprev := (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
      (liftState O s hasS) m
    set Rprev := rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) m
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
              (∀ a : GroundAtom, x = a.mapPred (renameRewPred k) →
                clampedStratum rw a.pred < m + 1 →
                a ∈ rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) (m + 1)) } := by
      apply OrderHom.lfp_le
      intro x hx
      constructor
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
          have hpred : r.head.pred = Δ.srcPred a0.pred := (congrArg GroundAtom.pred hhead).symm
          simp only [compileDomain_def, List.mem_append, List.mem_singleton,
            DatalogProgram.mapPred_def,
            List.mem_map, copyRules_def, List.mem_flatMap, List.mem_attach, true_and,
            Subtype.exists] at hr
          have hnot : ∀ (p0 : PredSym), p0 = predPBot ∨ (∃ j q, p0 = renameRewPred j q) →
              p0 ≠ Δ.srcPred a0.pred := by
            intro p0 hp0 heq
            rcases hsrc_base with h | h | ⟨q0, h⟩ <;> rw [h] at heq
            · rcases hp0 with rfl | ⟨j, q, rfl⟩
              · exact predS_ne_predPBot heq.symm
              · exact predS_ne_renameRewPred j q heq.symm
            · rcases hp0 with rfl | ⟨j, q, rfl⟩
              · exact predOrig_ne_predPBot heq.symm
              · exact predOrig_ne_renameRewPred j q heq.symm
            · rcases hp0 with rfl | ⟨j, q, rfl⟩
              · exact shiftBase_ne_predPBot q0 heq.symm
              · exact shiftBase_ne_renameRewPred j q0 q heq.symm
          rcases hr with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) |
              ⟨_, _, (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | rfl)
          · exact hnot _ (Or.inr ⟨_, _, rfl⟩) hpred
          · exact hnot _ (Or.inr ⟨_, _, rfl⟩) hpred
          · exact hnot _ (Or.inr ⟨_, _, rfl⟩) hpred
          · exact hnot _ (Or.inr ⟨_, _, rfl⟩) hpred
          · exact hnot _ (Or.inl rfl) hpred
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
                simp only [GroundAtom.mapPred_def, DatalogRule.mapPred_def, Atom.mapPred_def,
                  Atom.ground_def, GroundAtom.mk.injEq] at hhead
                exact congrArg₂ GroundAtom.mk (renameRewPred_injective k hhead.1) hhead.2
            rw [haeq]
            change r0.head.ground θ ∈
              OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) m O' Rprev)
            rw [← OrderHom.map_lfp]
            refine Or.inr ⟨r0, hr0, ?_, θ, ?_, fun l0 hl0 => ?_, rfl⟩
            · rw [← hstr_match r0.head.pred (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
              exact hstr
            · intro v hv
              apply hθ v
              rw [vars_mapPred_rule]; exact hv
            · have hbl := hbody (l0.mapPred (renameRewPred k))
                (List.mem_map.mpr ⟨l0, hl0, rfl⟩)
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
                exact hbl.2 (l0.atom.ground θ) rfl hl_le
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
            exact base_subset_evalStrata rw.prog (clampedStratum rw) O' (augState Δ O s) (m + 1)
              ha_mem
    have hbwd : ∀ a : GroundAtom, clampedStratum rw a.pred < m + 1 →
        a ∈ rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) (m + 1) →
        a.mapPred (renameRewPred k) ∈
          (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
            (liftState O s hasS) (m + 1) := by
      have hle : OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) m O' Rprev) ≤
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
                  a ∈ rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) j →
                  j ≤ clampedStratum rw a.pred → a ∈ augState Δ O s := by
                intro j
                induction j with
                | zero => intro h _; exact h
                | succ j ihj =>
                  intro hj hle_j
                  have hsub : OrderHom.lfp (stratumStep rw.prog (clampedStratum rw) j O'
                        (rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) j)) ≤
                      { x | x ∈ rw.prog.evalStrata (clampedStratum rw) O' (augState Δ O s) j ∨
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
          refine Or.inr ⟨r0.mapPred (renameRewPred k), hrules_in r0 hr0, ?_, θ, ?_, ?_, rfl⟩
          · change (compileDomain Δ D).stratum (renameRewPred k r0.head.pred) = m
            rw [hstr_match r0.head.pred (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
            exact hstr
          · intro v hv
            rw [vars_mapPred_rule] at hv
            exact hθ v hv
          · intro l hl
            simp only [DatalogRule.mapPred_def, List.mem_map] at hl
            obtain ⟨l0, hl0, rfl⟩ := hl
            have hbl := hbody l0 hl0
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
      exact fun a hlt hin => hle hin hlt
    intro a
    exact ⟨fun hlt => ⟨fun h => (hfwd_all h).2 a rfl hlt, fun h => hbwd a hlt h⟩, hge_not a⟩

private theorem namespace_final_iff (Δ : EKABDomain) (D : DomainRewriting Δ)
    {T_q : UCQ} {fv : List ℕ} (k : ℕ) (rw : DatalogNegRewriting Δ.rewSig Δ.tbox T_q fv)
    (hstr_match : ∀ p, (p = rw.ansPred ∨ p ∈ rw.prog.preds ∨ p ∈ Δ.rewPreds) →
      (compileDomain Δ D).stratum (renameRewPred k p) = clampedStratum rw p)
    (hrules_in : ∀ r ∈ rw.prog, r.mapPred (renameRewPred k) ∈ (compileDomain Δ D).rules)
    (hcopy_in : ∀ p ∈ Δ.rewPreds, copyRule Δ k p ∈ (compileDomain Δ D).rules)
    (hrules_only : ∀ r ∈ (compileDomain Δ D).rules, ∀ p, r.head.pred = renameRewPred k p →
      (∃ r0 ∈ rw.prog, r = r0.mapPred (renameRewPred k)) ∨ (p ∈ Δ.rewPreds ∧ r = copyRule Δ k p))
    (hnum_le : rw.strat.numStrata + 1 ≤ maxRewStrata D)
    {objs : List ℕ} {O' : Finset ℕ} (hOO' : objs.toFinset ⊆ O') {s : State} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ Δ.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ objs.toFinset)
    (args : List ℕ) :
    ⟨renameRewPred k rw.ansPred, args⟩ ∈
        (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O'
          (liftState objs.toFinset { a | a ∈ s } hasS) (compileDomain Δ D).numStrata ↔
      ⟨rw.ansPred, args⟩ ∈ rw.prog.model rw.strat O' (augStateList Δ objs s) := by
  have hlt : (compileDomain Δ D).stratum (renameRewPred k rw.ansPred) <
      rw.strat.numStrata + 1 := by
    rw [hstr_match rw.ansPred (Or.inl rfl)]
    exact Nat.lt_succ_of_le (clampedStratum_le rw rw.ansPred)
  have hle_num : rw.strat.numStrata + 1 ≤ (compileDomain Δ D).numStrata := by
    change rw.strat.numStrata + 1 ≤ maxRewStrata D + 1; omega
  rw [evalStrata_iff_of_stratum_lt _ _ _ _ hle_num hlt]
  have hsim := (namespace_simulation Δ D k rw hstr_match hrules_in hcopy_in hrules_only
    (s := { a | a ∈ s }) hOO' hasS hs_wf (rw.strat.numStrata + 1) le_rfl ⟨rw.ansPred, args⟩).1
    (Nat.lt_succ_of_le (clampedStratum_le rw rw.ansPred))
  change (GroundAtom.mk rw.ansPred args).mapPred (renameRewPred k) ∈ _ ↔ _
  rw [hsim, evalStrata_step_idle, augState_eq_list]
  rfl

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
    (augStateList Δ objs s).adom ⊆ objs.toFinset := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with hs | hex
    · obtain ⟨hp, har, _⟩ := hs_wf a hs
      exact ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hp), har⟩
    · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hex
      exact ⟨List.mem_toFinset.mpr List.mem_cons_self, rfl⟩
  · apply state_adom_subset
    intro a ha c hc
    rcases List.mem_append.mp ha with hs | hex
    · exact (hs_wf a hs).2.2 c hc
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hex
      simp only [List.mem_singleton] at hc; subst hc
      exact List.mem_toFinset.mpr ho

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
  have hs_adom : (augStateList task.domain task.objs s).adom ⊆ O' := haug.2.trans hOO'
  have hbot_only : ∀ r ∈ (compileDomain task.domain D).rules, ∀ p, r.head.pred = renameRewPred 0 p →
      (∃ r0 ∈ D.rwBot.prog, r = r0.mapPred (renameRewPred 0)) ∨
        (p ∈ task.domain.rewPreds ∧ r = copyRule task.domain 0 p) := by
    intro r hr p hp
    simp only [compileDomain_def, List.mem_append, List.mem_singleton, DatalogProgram.mapPred_def,
      List.mem_map, copyRules_def, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at hr
    rcases hr with (((⟨r0, hr0, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨u, hu, hucq⟩) | rfl)
    · exact Or.inl ⟨r0, hr0, rfl⟩
    · have hqp := renameRewPred_injective 0 hp; subst hqp; exact Or.inr ⟨hq, rfl⟩
    · exfalso
      have hpos := (ucqIndex_pos hu).1
      rcases hucq with ⟨r0, _, rfl⟩ | ⟨q, _, rfl⟩
      · exact renameRewPred_ne_of_ne (by omega) r0.head.pred p hp
      · exact renameRewPred_ne_of_ne (by omega) q p hp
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
          (compileDomain task.domain D).rules.evalStrata (compileDomain task.domain D).stratum O'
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
        · simp only [compileDomain_def, List.mem_append, List.mem_singleton,
            DatalogProgram.mapPred_def,
            List.mem_map, copyRules_def, List.mem_flatMap, List.mem_attach, true_and,
            Subtype.exists] at hr
          rcases hr with (((⟨r0, hr0, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨u, hu, hucq⟩) | rfl)
          · exfalso
            change (compileDomain task.domain D).stratum (renameRewPred 0 r0.head.pred) =
              maxRewStrata D at hstr
            rw [compileDomain_stratum_bot task.domain D
              (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))] at hstr
            have h1 := clampedStratum_le D.rwBot r0.head.pred
            have h2 := maxRewStrata_ge_bot D; omega
          · exfalso
            change (compileDomain task.domain D).stratum (renameRewPred 0 p) =
              maxRewStrata D at hstr
            rw [compileDomain_stratum_bot task.domain D (Or.inr (Or.inr hp))] at hstr
            have h1 := clampedStratum_le D.rwBot p
            have h2 := maxRewStrata_ge_bot D; omega
          · exfalso
            have h2 := maxRewStrata_ge_ucq D hu
            rcases hucq with ⟨r0, hr0, rfl⟩ | ⟨p, hp, rfl⟩
            · change (compileDomain task.domain D).stratum
                (renameRewPred (ucqIndex task.domain u.1 u.2) r0.head.pred) = maxRewStrata D at hstr
              rw [compileDomain_stratum_ucq task.domain D hu
                (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))] at hstr
              have h1 := clampedStratum_le (D.rwUCQ u hu) r0.head.pred; omega
            · change (compileDomain task.domain D).stratum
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
        fun _ => 0, fun v hv => by simp [DatalogRule.vars_def,
          Atom.vars_def] at hv, fun l hl => ?_, rfl⟩
      simp only [List.mem_singleton] at hl
      subst hl
      dsimp only [Literal.holdsAt_def]
      simp only [↓reduceIte, Atom.ground_def, List.map_nil]
      exact evalStrata_mono_step _ _ _ _ (maxRewStrata D) h'
  rw [hpbot_iff_ans]
  dsimp only [PDDLTask.derivedModel_def]
  dsimp only [pddlTask]
  rw [namespace_final_iff task.domain D 0 D.rwBot
    (fun p hp => compileDomain_stratum_bot task.domain D hp)
    (fun r hr => by
      simp only [compileDomain_def, List.mem_append, DatalogProgram.mapPred_def, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩)))
    (fun p hp => by simp only [compileDomain_def, List.mem_append, copyRules_def, List.mem_map]
                    exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩)))
    hbot_only (maxRewStrata_ge_bot D) hOO' hasS hs_wf []]
  have hcorr := D.rwBot.correct (augStateList task.domain task.objs s) O' (fun _ => 0)
    haug.1 hs_adom hRc (fun _ h => by cases h)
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
  set k := ucqIndex task.domain q fv
  set rw := D.rwUCQ (q, fv) hu
  have hOO' : O ⊆ O' := by
    simp only [O, O', pddlTask, List.toFinset_append]; exact Finset.subset_union_left
  have hRc : rw.prog.consts ⊆ O' := by
    intro c hc
    simp only [O', pddlTask, List.toFinset_append, Finset.mem_union, DomainRewriting.allConsts_def,
      List.mem_toFinset, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact Or.inr (Or.inr ⟨(q, fv), hu, Finset.mem_toList.mpr hc⟩)
  have haug := augStateList_wf hs_wf
  have hs_adom : (augStateList task.domain task.objs s).adom ⊆ O' := haug.2.trans hOO'
  have huk_pos := (ucqIndex_pos hu).1
  have huk_uniq := (ucqIndex_pos hu).2
  have hrules_only : ∀ r ∈ (compileDomain task.domain D).rules, ∀ p,
      r.head.pred = renameRewPred k p →
      (∃ r0 ∈ rw.prog, r = r0.mapPred (renameRewPred k)) ∨
        (p ∈ task.domain.rewPreds ∧ r = copyRule task.domain k p) := by
    intro r hr p hp
    simp only [compileDomain_def, List.mem_append, List.mem_singleton, DatalogProgram.mapPred_def,
      List.mem_map, copyRules_def, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at hr
    rcases hr with (((⟨r0, _, rfl⟩ | ⟨p0, _, rfl⟩) | ⟨u, hu', hucq⟩) | rfl)
    · exact False.elim (renameRewPred_ne_of_ne (by omega) r0.head.pred p hp)
    · exact False.elim (renameRewPred_ne_of_ne (by omega) p0 p hp)
    · by_cases heq : u = (q, fv)
      · subst heq
        rcases hucq with ⟨r0, hr0, rfl⟩ | ⟨p0, hp0, rfl⟩
        · exact Or.inl ⟨r0, hr0, rfl⟩
        · have hp_eq := renameRewPred_injective k hp; subst hp_eq; exact Or.inr ⟨hp0, rfl⟩
      · have hne := huk_uniq u hu' heq
        rcases hucq with ⟨r0, _, rfl⟩ | ⟨p0, _, rfl⟩
        · exact False.elim (renameRewPred_ne_of_ne hne r0.head.pred p hp)
        · exact False.elim (renameRewPred_ne_of_ne hne p0 p hp)
    · exact False.elim (predPBot_ne_renameRewPred k p hp)
  have hans : ansPredOf D q fv = renameRewPred k rw.ansPred := by
    dsimp only [ansPredOf_def]; simp only [hu, ↓reduceDIte]; rfl
  rw [hans]
  dsimp only [PDDLTask.derivedModel_def]
  dsimp only [pddlTask]
  rw [namespace_final_iff task.domain D k rw
    (fun p hp => compileDomain_stratum_ucq task.domain D hu hp)
    (fun r hr => by
      simp only [compileDomain_def, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists, DatalogProgram.mapPred_def, List.mem_map]
      exact Or.inl (Or.inr ⟨(q, fv), hu, Or.inl ⟨r, hr, rfl⟩⟩))
    (fun p hp => by
      simp only [compileDomain_def, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists, copyRules_def, List.mem_map]
      exact Or.inl (Or.inr ⟨(q, fv), hu, Or.inr ⟨p, hp, rfl⟩⟩))
    hrules_only (maxRewStrata_ge_ucq D hu) hOO' hasS hs_wf (fv.map θ)]
  rw [← rw.correct (augStateList task.domain task.objs s) O' θ haug.1 hs_adom hRc
    (fun v hv => augStateList_mem_adom (hθ v hv))]
  apply entailsUCQ_append_fresh
  intro a ha
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨task.domain.domPred_not_mem_tbox, task.domain.domPred_not_mem_ucq hu⟩

theorem liftState_def (O : Finset ℕ) (s : Set GroundAtom) (hasS : Bool) :
    liftState O s hasS = (
  { a | (∃ a0 ∈ s, a = a0.mapPred shiftBase) ∨
        (∃ o ∈ O, a = ⟨predOrig, [o]⟩) ∨
        (hasS = true ∧ a = ⟨predS, []⟩) }
) := rfl

end Papers.arxiv_2203_09361
