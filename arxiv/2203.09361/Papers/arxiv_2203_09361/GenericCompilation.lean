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

public import Papers.arxiv_2203_09361.GenericCompilationSim
public import Papers.arxiv_2203_09361.PDDLFONorm

/-!
# Correctness of the Generic Compilation (Theorem 1)

This module proves **Theorem 1** (`thm:generic-compilation`) of Borgwardt et al.
(`arXiv:2203.09361`, Section 3):
- `genericCompilationScheme`: Definition 5 (`compileDomain`, `DomainRewriting.allConsts`,
  `compileInit`, `compileGoal`) defines a `CompilationScheme Class` for any class `Class` of
  Datalog¬-rewritable eKAB domains.
- `genericCompilation_preservesPlanSizeExact`: the generic compilation preserves plan size
  exactly (with additive overhead `+ 1` for the initializing action `initAction`).
- `genericCompilation_unguarded_counterexample`: a compiling counterexample showing that
  omitting the `Orig` (`¬ N`) guard on effect variables breaks plan equivalence whenever
  `f_o(Δ)` introduces a fresh constant outside `O`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### ECQ Evaluation Equivalence and Action Simulation -/

private theorem origGuard_evalCW_iff (task : EKABTask) (D : DomainRewriting task.domain)
    {s : Set GroundAtom} (hasS : Bool) (vs : List ℕ) (θ : ℕ → ℕ) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    (origGuard vs).evalCW pddlTask.objs.toFinset
      (pddlTask.derivedModel (liftState task.objs.toFinset s hasS)) θ ↔
    ∀ v ∈ vs, θ v ∈ task.objs.toFinset := by
  intro pddlTask
  dsimp only [origGuard_def]
  rw [FOFormula.evalCW_bigAnd]
  constructor
  · intro h v hv
    have hm := h (.atom ⟨predOrig, [.var v]⟩) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    simp only [FOFormula.evalCW_eq3, Atom.ground_def, List.map_cons, List.map_nil,
      Term.eval_eq1] at hm
    have hbase := (derivedModel_base_iff task.domain D pddlTask.objs.toFinset
      (liftState task.objs.toFinset s hasS) (Or.inr (Or.inl rfl))
      (compileDomain task.domain D).numStrata).mp hm
    rcases hbase with ⟨a0, _, heq⟩ | ⟨o, ho, heq⟩ | ⟨_, heq⟩
    · exact False.elim (shiftBase_ne_predOrig a0.pred (congrArg GroundAtom.pred heq).symm)
    · have : θ v = o := by
        simpa only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] using heq
      rw [this]; exact ho
    · exact False.elim (predS_ne_predOrig (congrArg GroundAtom.pred heq).symm)
  · intro h φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨v, hv, rfl⟩ := hφ
    simp only [FOFormula.evalCW_eq3, Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1]
    exact (derivedModel_base_iff task.domain D pddlTask.objs.toFinset
      (liftState task.objs.toFinset s hasS) (Or.inr (Or.inl rfl))
      (compileDomain task.domain D).numStrata).mpr (Or.inr (Or.inl ⟨θ v, h v hv, rfl⟩))

private theorem compileECQ_iff (task : EKABTask) (D : DomainRewriting task.domain)
    {s : State} (hasS : Bool)
    (hs_wf : ∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset)
    (φ : ECQ) (hucqs : ∀ u ∈ φ.ucqs, u ∈ task.domain.allUCQs)
    (θ : ℕ → ℕ) (hθ : ∀ v ∈ φ.freeVars, θ v ∈ task.objs.toFinset) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    (compileECQ (ansPredOf D) φ).evalCW pddlTask.objs.toFinset
      (pddlTask.derivedModel (liftState task.objs.toFinset { a | a ∈ s } hasS)) θ ↔
    φ.evalSet task.objs.toFinset { a | a ∈ s } task.domain.tbox θ := by
  intro pddlTask
  induction φ generalizing θ with
  | atom a =>
    simp only [compileECQ_eq1, FOFormula.evalCW_eq3, ECQ.evalSet_eq1]
    have hgr : (a.mapPred shiftBase).ground θ = (a.ground θ).mapPred shiftBase := rfl
    simp only [PDDLTask.derivedModel_def, pddlTask]
    rw [hgr, derivedModel_base_iff task.domain D (task.objs ++ D.allConsts).toFinset
      (liftState task.objs.toFinset { a | a ∈ s } hasS)
      (Or.inr (Or.inr ⟨a.pred, rfl⟩)) (compileDomain task.domain D).numStrata]
    constructor
    · intro h
      rcases h with ⟨a0, ha0, heq⟩ | ⟨o, _, heq⟩ | ⟨_, heq⟩
      · have hp := shiftBase_injective (congrArg GroundAtom.pred heq)
        have ha_eq : a.ground θ = a0 := by
          cases h1 : a.ground θ; cases a0
          simp only [h1, GroundAtom.mapPred_def, GroundAtom.mk.injEq] at heq
          exact congrArg₂ GroundAtom.mk (shiftBase_injective heq.1) heq.2
        rw [ha_eq]; exact ha0
      · exact False.elim (shiftBase_ne_predOrig a.pred (congrArg GroundAtom.pred heq))
      · exact False.elim (shiftBase_ne_predS a.pred (congrArg GroundAtom.pred heq))
    · intro h
      exact Or.inl ⟨a.ground θ, h, rfl⟩
  | ucq q fv =>
    simp only [compileECQ_eq2, FOFormula.evalCW_eq3, Atom.ground_def, ECQ.evalSet_eq2]
    have hmap : (fv.map Term.var).map (Term.eval θ) = fv.map θ := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hu : (q, fv) ∈ task.domain.allUCQs := hucqs (q, fv) List.mem_cons_self
    have hθ' : ∀ v ∈ fv, θ v ∈ task.objs.toFinset := fun v hv =>
      hθ v (List.mem_toFinset.mpr hv)
    exact (derivedModel_ucq_iff task D hasS hs_wf hu hθ').trans (entailsUCQSet_list s _ θ q).symm
  | not φ ih =>
    simp only [compileECQ_eq3, FOFormula.evalCW_eq5, ECQ.evalSet_eq3]
    exact not_congr (ih hucqs θ hθ)
  | and φ ψ ih1 ih2 =>
    simp only [compileECQ_eq4, FOFormula.evalCW_eq6, ECQ.evalSet_eq4]
    exact and_congr
      (ih1 (fun u hu => hucqs u (List.mem_append_left _ hu)) θ
        (fun v hv => hθ v (Finset.mem_union_left _ hv)))
      (ih2 (fun u hu => hucqs u (List.mem_append_right _ hu)) θ
        (fun v hv => hθ v (Finset.mem_union_right _ hv)))
  | ex v φ ih =>
    simp only [compileECQ_eq5, FOFormula.evalCW_eq3, FOFormula.evalCW_eq6, FOFormula.evalCW_eq8,
      ECQ.evalSet_eq5, Atom.ground_def, List.map_cons,
      List.map_nil, Term.eval_eq1, Function.update_self]
    have hOO' : task.objs.toFinset ⊆ pddlTask.objs.toFinset := by
      simp only [pddlTask, List.toFinset_append]; exact Finset.subset_union_left
    constructor
    · rintro ⟨o, _, horig, hφ⟩
      have ho : o ∈ task.objs.toFinset := by
        have hbase := (derivedModel_base_iff task.domain D pddlTask.objs.toFinset
          (liftState task.objs.toFinset { a | a ∈ s } hasS) (Or.inr (Or.inl rfl))
          (compileDomain task.domain D).numStrata).mp horig
        rcases hbase with ⟨a0, _, heq⟩ | ⟨o0, ho0, heq⟩ | ⟨_, heq⟩
        · exact False.elim (shiftBase_ne_predOrig a0.pred (congrArg GroundAtom.pred heq).symm)
        · have : o = o0 := by
            simpa only [GroundAtom.mk.injEq, List.cons.injEq, and_true, true_and] using heq
          rw [this]; exact ho0
        · exact False.elim (predS_ne_predOrig (congrArg GroundAtom.pred heq).symm)
      refine ⟨o, ho, (ih hucqs (Function.update θ v o) fun w hw => ?_).mp hφ⟩
      by_cases hwv : w = v
      · subst hwv; simpa only [Function.update_self] using ho
      · rw [Function.update_of_ne hwv]
        exact hθ w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · rintro ⟨o, ho, hφ⟩
      refine ⟨o, hOO' ho, ?_, (ih hucqs (Function.update θ v o) fun w hw => ?_).mpr hφ⟩
      · exact (derivedModel_base_iff task.domain D pddlTask.objs.toFinset
          (liftState task.objs.toFinset { a | a ∈ s } hasS) (Or.inr (Or.inl rfl))
          (compileDomain task.domain D).numStrata).mpr (Or.inr (Or.inl ⟨o, ho, rfl⟩))
      · by_cases hwv : w = v
        · subst hwv; simpa only [Function.update_self] using ho
        · rw [Function.update_of_ne hwv]
          exact hθ w (Finset.mem_erase.mpr ⟨hwv, hw⟩)

private theorem assignParams_mem_of_param {vs os : List ℕ} {θ : ℕ → ℕ} {O : Finset ℕ}
    (hlen : os.length = vs.length) (hos : ∀ o ∈ os, o ∈ O) {v : ℕ} (hv : v ∈ vs) :
    assignParams vs os θ v ∈ O := by
  induction vs generalizing os with
  | nil => cases hv
  | cons x xs ih =>
    cases os with
    | nil => simp at hlen
    | cons o os =>
      simp only [assignParams_eq3, Function.update_apply]
      split_ifs with h
      · exact hos o List.mem_cons_self
      · rcases List.mem_cons.mp hv with rfl | hxs
        · exact False.elim (h rfl)
        · exact ih (by simpa only [List.length_cons, Nat.succ.injEq] using hlen)
            (fun o' ho' => hos o' (List.mem_cons_of_mem _ ho')) hxs

private theorem assignParams_map_eq (vs os : List ℕ) (θ : ℕ → ℕ) :
    assignParams vs (vs.map (assignParams vs os θ)) θ = assignParams vs os θ := by
  have haux : ∀ (ws : List ℕ) (f : ℕ → ℕ) (x : ℕ),
      (x ∈ ws → assignParams ws (ws.map f) θ x = f x) ∧
      (x ∉ ws → assignParams ws (ws.map f) θ x = θ x) := by
    intro ws f x
    induction ws with
    | nil => exact ⟨(fun h => nomatch h), fun _ => rfl⟩
    | cons w ws ih =>
      simp only [List.map_cons, assignParams_eq3, Function.update_apply]
      constructor
      · intro hx
        by_cases hxw : x = w
        · subst hxw; simp
        · simp only [hxw, ↓reduceIte]
          exact ih.1 ((List.mem_cons.mp hx).resolve_left hxw)
      · intro hx
        have hxw : x ≠ w := fun h => hx (h ▸ List.mem_cons_self)
        simp only [hxw, ↓reduceIte]
        exact ih.2 (fun h => hx (List.mem_cons_of_mem _ h))
  have hnot : ∀ (ws ys : List ℕ) (x : ℕ), x ∉ ws → assignParams ws ys θ x = θ x := by
    intro ws ys x hx
    induction ws generalizing ys with
    | nil => rfl
    | cons w ws ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [assignParams_eq3, Function.update_apply]
        have hxw : x ≠ w := fun h => hx (h ▸ List.mem_cons_self)
        simp only [hxw, ↓reduceIte]
        exact ih ys (fun h => hx (List.mem_cons_of_mem _ h))
  funext x
  by_cases hx : x ∈ vs
  · exact (haux vs (assignParams vs os θ) x).1 hx
  · rw [(haux vs (assignParams vs os θ) x).2 hx, hnot vs os x hx]

/-- Finite enumeration of all length-`n` tuples over `O`. -/
private def allTuples (O : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => O.flatMap fun o => (allTuples O n).map (o :: ·)

private theorem mem_allTuples_iff (O : List ℕ) (n : ℕ) (l : List ℕ) :
    l ∈ allTuples O n ↔ l.length = n ∧ ∀ c ∈ l, c ∈ O := by
  induction n generalizing l with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => nomatch h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨o, ho, tl, htl, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih tl).mp htl
      exact ⟨by simp [hlen], fun c hc => by
        rcases List.mem_cons.mp hc with rfl | h
        · exact ho
        · exact hmem c h⟩
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons o tl =>
        refine ⟨o, hmem o List.mem_cons_self, tl, (ih tl).mpr ?_, rfl⟩
        exact ⟨by simpa using hlen, fun c hc => hmem c (List.mem_cons_of_mem _ hc)⟩

/-- Any semantic state of well-typed atoms over finite `(Δ.preds, O)` is representable as a finite
`State` list. -/
private theorem exists_state_of_wf_subset (preds : List PredSym) (O : List ℕ)
    (S : Set GroundAtom)
    (hwf : ∀ a ∈ S, a.pred ∈ preds ∧ a.args.length = a.pred.arity ∧ ∀ c ∈ a.args, c ∈ O.toFinset) :
    ∃ s : State, { a | a ∈ s } = S := by
  classical
  let univ : List GroundAtom :=
    preds.flatMap fun p => (allTuples O p.arity).map (GroundAtom.mk p)
  refine ⟨univ.filter (fun a => decide (a ∈ S)), ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro ha
  obtain ⟨hp, har, hargs⟩ := hwf a ha
  refine List.mem_flatMap.mpr ⟨a.pred, hp, List.mem_map.mpr ⟨a.args, ?_, by cases a; rfl⟩⟩
  exact (mem_allTuples_iff O a.pred.arity a.args).mpr
    ⟨har, fun c hc => List.mem_toFinset.mp (hargs c hc)⟩

private theorem ekab_apply_preserves_wf (task : EKABTask) (hwf : task.WellFormed)
    {s : Set GroundAtom}
    (hs_wf : ∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset)
    {g : EKABGroundStep} (hact : g.action ∈ task.domain.actions)
    (hlen : g.args.length = g.action.params.length)
    (hargs : ∀ o ∈ g.args, o ∈ task.objs.toFinset) :
    ∀ a ∈ task.apply s g, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset := by
  intro a ha
  rcases ha with ⟨e, σ, ⟨he, hσv, hσo, _⟩, at_, hat, rfl⟩ | ⟨hs, _⟩
  · have hwf_e := ((hwf.2.2.2.2.2.2 g.action hact).2 e he).2.1 at_ hat
    refine ⟨hwf_e.1, by simp [Atom.ground_def, hwf_e.2.1], fun c hc => ?_⟩
    simp only [Atom.ground_def, List.mem_map] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    cases t with
    | const d =>
      exact hwf_e.2.2.1 ((Atom.mem_consts_iff at_ d).mpr ht)
    | var v =>
      simp only [Term.eval_eq1]
      by_cases hv : v ∈ e.vars
      · exact hσv v hv
      · rw [hσo v hv]
        have hmem := hwf_e.2.2.2 ((Atom.mem_vars_iff at_ v).mpr ht)
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hmem
        rcases hmem with hparam | hev
        · exact assignParams_mem_of_param hlen hargs hparam
        · exact False.elim (hv hev)
  · exact hs_wf a hs

private theorem initAction_step_sim (task : EKABTask) (D : DomainRewriting task.domain)
    (s : Set GroundAtom) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    pddlTask.Applicable (liftState task.objs.toFinset s false) ⟨initAction, []⟩ ∧
    pddlTask.apply (liftState task.objs.toFinset s false) ⟨initAction, []⟩ =
      liftState task.objs.toFinset s true := by
  intro pddlTask
  constructor
  · refine ⟨by simp [pddlTask, compileDomain_def], rfl, (fun _ h => nomatch h), ?_⟩
    simp only [initAction_def, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
      Atom.ground_def, List.map_nil,
      PDDLTask.derivedModel_def, pddlTask]
    rw [derivedModel_base_iff task.domain D (task.objs ++ D.allConsts).toFinset
      (liftState task.objs.toFinset s false) (Or.inl rfl) (compileDomain task.domain D).numStrata]
    rintro (⟨a0, _, heq⟩ | ⟨o, _, heq⟩ | ⟨hfalse, _⟩)
    · exact shiftBase_ne_predS a0.pred (congrArg GroundAtom.pred heq).symm
    · exact predS_ne_predOrig (congrArg GroundAtom.pred heq)
    · simp at hfalse
  · ext α
    simp only [PDDLTask.apply_def, PDDLTask.EffectFires_def, initAction_def, List.mem_singleton,
      Set.mem_ofPred_eq, liftState_def]
    constructor
    · rintro (⟨e, σ, ⟨rfl, -, -, -⟩, at_, hat, rfl⟩ | ⟨hprev, _⟩)
      · simp only [List.mem_singleton] at hat; subst hat
        exact Or.inr (Or.inr ⟨trivial, rfl⟩)
      · rcases hprev with h1 | h2 | ⟨hfalse, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · simp at hfalse
    · rintro (h1 | h2 | ⟨_, rfl⟩)
      · exact Or.inr ⟨Or.inl h1, fun e σ ⟨he, _, _, _⟩ at_ hat => by subst he; cases hat⟩
      · exact Or.inr ⟨Or.inr (Or.inl h2), fun e σ ⟨he, _, _, _⟩ at_ hat => by subst he; cases hat⟩
      · refine Or.inl ⟨⟨[], .top, [⟨predS, []⟩], []⟩, fun _ => 0,
          ⟨rfl, (fun _ h => nomatch h), fun _ _ => rfl, trivial⟩, ⟨predS, []⟩, List.mem_cons_self,
          rfl⟩

private theorem compileAction_apply_sim (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) {s : State}
    (hs_wf : ∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset)
    {act : EKABAction} (hact : act ∈ task.domain.actions)
    {args gargs : List ℕ}
    (hlen_g : gargs.length = act.params.length)
    (hargs_g : ∀ o ∈ gargs, o ∈ task.objs.toFinset)
    (hassign_eq : assignParams act.params args (fun _ => 0) =
      assignParams act.params gargs (fun _ => 0)) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    pddlTask.apply (liftState task.objs.toFinset { a | a ∈ s } true)
      ⟨compileAction (ansPredOf D) act, args⟩ =
    liftState task.objs.toFinset (task.apply { a | a ∈ s } ⟨act, gargs⟩) true := by
  intro pddlTask
  have hOO' : task.objs.toFinset ⊆ pddlTask.objs.toFinset := by
    simp only [pddlTask, List.toFinset_append]; exact Finset.subset_union_left
  have heff_iff : ∀ (e : EKABEffect) (σ : ℕ → ℕ),
      e ∈ act.effs →
      (pddlTask.EffectFires (liftState task.objs.toFinset { a | a ∈ s } true)
          ⟨compileAction (ansPredOf D) act, args⟩ (compileEffect (ansPredOf D) e) σ ↔
       task.EffectFires { a | a ∈ s } ⟨act, gargs⟩ e σ) := by
    intro e σ he
    have hucqs_e : ∀ u ∈ e.cond.ucqs, u ∈ task.domain.allUCQs := fun u hu =>
      List.mem_flatMap.mpr ⟨act, hact, List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hu⟩)⟩
    have hfv_e := ((hwf.2.2.2.2.2.2 act hact).2 e he).1
    simp only [PDDLTask.EffectFires_def, EKABTask.EffectFires_def, compileAction_def,
      compileEffect_def,
        FOFormula.evalCW_eq6,
        List.mem_map]
    constructor
    · rintro ⟨_, _, hσo, horig, hcond⟩
      have hσO : ∀ v ∈ e.vars, σ v ∈ task.objs.toFinset :=
        (origGuard_evalCW_iff task D true e.vars σ).mp horig
      have hσo' : ∀ v, v ∉ e.vars → σ v = assignParams act.params gargs (fun _ => 0) v := by
        intro v hv; rw [hσo v hv, hassign_eq]
      have hθ_fv : ∀ v ∈ e.cond.freeVars, σ v ∈ task.objs.toFinset := by
        intro v hv
        have hm := hfv_e hv
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hm
        by_cases hve : v ∈ e.vars
        · exact hσO v hve
        · rw [hσo' v hve]
          rcases hm with hp | hev
          · exact assignParams_mem_of_param hlen_g hargs_g hp
          · exact False.elim (hve hev)
      exact ⟨he, hσO, hσo', (compileECQ_iff task D true hs_wf e.cond hucqs_e σ hθ_fv).mp hcond⟩
    · rintro ⟨_, hσO, hσo, hcond⟩
      have hθ_fv : ∀ v ∈ e.cond.freeVars, σ v ∈ task.objs.toFinset := by
        intro v hv
        have hm := hfv_e hv
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hm
        by_cases hve : v ∈ e.vars
        · exact hσO v hve
        · rw [hσo v hve]
          rcases hm with hp | hev
          · exact assignParams_mem_of_param hlen_g hargs_g hp
          · exact False.elim (hve hev)
      refine ⟨⟨e, he, rfl⟩, fun v hv => hOO' (hσO v hv),
        fun v hv => by rw [hassign_eq]; exact hσo v hv,
        (origGuard_evalCW_iff task D true e.vars σ).mpr hσO,
        (compileECQ_iff task D true hs_wf e.cond hucqs_e σ hθ_fv).mpr hcond⟩
  ext α
  rw [PDDLTask.apply_def]
  change ((∃ e σ, pddlTask.EffectFires (liftState task.objs.toFinset { a | a ∈ s } true)
      ⟨compileAction (ansPredOf D) act, args⟩ e σ ∧ ∃ at_ ∈ e.add, α = at_.ground σ) ∨
    (α ∈ liftState task.objs.toFinset { a | a ∈ s } true ∧
      ∀ e σ, pddlTask.EffectFires (liftState task.objs.toFinset { a | a ∈ s } true)
        ⟨compileAction (ansPredOf D) act, args⟩ e σ → ∀ at_ ∈ e.del, α ≠ at_.ground σ)) ↔
    α ∈ liftState task.objs.toFinset (task.apply { a | a ∈ s } ⟨act, gargs⟩) true
  constructor
  · rintro (⟨pe, σ, hfires, pat, hpat, rfl⟩ | ⟨hprev, hnodel⟩)
    · have hpe_mem : pe ∈ (compileAction (ansPredOf D) act).effs := hfires.1
      simp only [compileAction_def, List.mem_map] at hpe_mem
      obtain ⟨e, he, rfl⟩ := hpe_mem
      simp only [compileEffect_def, List.mem_map] at hpat
      obtain ⟨at_, hat, rfl⟩ := hpat
      have hf := (heff_iff e σ he).mp hfires
      exact Or.inl ⟨at_.ground σ, Or.inl ⟨e, σ, hf, at_, hat, rfl⟩, rfl⟩
    · rcases hprev with ⟨a0, ha0, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨_, rfl⟩
      · refine Or.inl ⟨a0, Or.inr ⟨ha0, fun e σ hfires at_ hat heq => ?_⟩, rfl⟩
        have hf := (heff_iff e σ hfires.1).mpr hfires
        exact hnodel (compileEffect (ansPredOf D) e) σ hf (at_.mapPred shiftBase)
          (List.mem_map.mpr ⟨at_, hat, rfl⟩) (congrArg (GroundAtom.mapPred shiftBase) heq)
      · exact Or.inr (Or.inl ⟨o, ho, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨a0, (⟨e, σ, hfires, at_, hat, rfl⟩ | ⟨ha0, hnodel⟩), rfl⟩ | ⟨o, ho, rfl⟩ | ⟨_, rfl⟩)
    · have hf := (heff_iff e σ hfires.1).mpr hfires
      exact Or.inl ⟨compileEffect (ansPredOf D) e, σ, hf, at_.mapPred shiftBase,
        List.mem_map.mpr ⟨at_, hat, rfl⟩, rfl⟩
    · refine Or.inr ⟨Or.inl ⟨a0, ha0, rfl⟩, fun pe σ hfires pat hpat heq => ?_⟩
      have hpe_mem : pe ∈ (compileAction (ansPredOf D) act).effs := hfires.1
      simp only [compileAction_def, List.mem_map] at hpe_mem
      obtain ⟨e, he, rfl⟩ := hpe_mem
      simp only [compileEffect_def, List.mem_map] at hpat
      obtain ⟨at_, hat, rfl⟩ := hpat
      have hf := (heff_iff e σ he).mp hfires
      have ha0_eq : a0 = at_.ground σ := by
        have hgr : (at_.mapPred shiftBase).ground σ = (at_.ground σ).mapPred shiftBase := rfl
        rw [hgr] at heq
        cases a0; cases h1 : at_.ground σ
        rw [h1] at heq
        simp only [GroundAtom.mapPred_def, GroundAtom.mk.injEq] at heq
        exact congrArg₂ GroundAtom.mk (shiftBase_injective heq.1) heq.2
      exact hnodel e σ hf at_ hat ha0_eq
    · refine Or.inr ⟨Or.inr (Or.inl ⟨o, ho, rfl⟩), fun pe σ hfires pat hpat heq => ?_⟩
      have hpe_mem : pe ∈ (compileAction (ansPredOf D) act).effs := hfires.1
      simp only [compileAction_def, List.mem_map] at hpe_mem
      obtain ⟨e, _, rfl⟩ := hpe_mem
      simp only [compileEffect_def, List.mem_map] at hpat
      obtain ⟨at_, _, rfl⟩ := hpat
      exact shiftBase_ne_predOrig at_.pred (congrArg GroundAtom.pred heq).symm
    · refine Or.inr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun pe σ hfires pat hpat heq => ?_⟩
      have hpe_mem : pe ∈ (compileAction (ansPredOf D) act).effs := hfires.1
      simp only [compileAction_def, List.mem_map] at hpe_mem
      obtain ⟨e, _, rfl⟩ := hpe_mem
      simp only [compileEffect_def, List.mem_map] at hpat
      obtain ⟨at_, _, rfl⟩ := hpat
      exact shiftBase_ne_predS at_.pred (congrArg GroundAtom.pred heq).symm

/-! ### Forward and Backward Plan Simulation -/

private theorem genericCompilation_executes_fwd (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ∀ (π : List EKABGroundStep) (s : State) (s_end : Set GroundAtom),
      (∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
        ∀ c ∈ a.args, c ∈ task.objs.toFinset) →
      Consistent s task.domain.tbox →
      task.Executes { a | a ∈ s } π s_end →
      ∃ (s_end_list : State),
        { a | a ∈ s_end_list } = s_end ∧
        Consistent s_end_list task.domain.tbox ∧
        (∀ a ∈ s_end_list, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
          ∀ c ∈ a.args, c ∈ task.objs.toFinset) ∧
        pddlTask.Executes (liftState task.objs.toFinset { a | a ∈ s } true)
          (π.map fun g => ⟨compileAction (ansPredOf D) g.action, g.args⟩)
          (liftState task.objs.toFinset s_end true) := by
  intro pddlTask π
  have hOO' : task.objs.toFinset ⊆ pddlTask.objs.toFinset := by
    simp only [pddlTask, List.toFinset_append]; exact Finset.subset_union_left
  induction π with
  | nil =>
    intro s s_end hs_wf hcons hexec
    simp only [EKABTask.Executes_eq1] at hexec
    subst hexec
    exact ⟨s, rfl, hcons, hs_wf, rfl⟩
  | cons g rest ih =>
    intro s s_end hs_wf hcons hexec
    obtain ⟨⟨hact, hlen, hargs, hpre, hnext_cons⟩, hrest⟩ := hexec
    have hnext_wf := ekab_apply_preserves_wf task hwf (s := { a | a ∈ s })
      (fun a ha => hs_wf a ha) hact hlen hargs
    obtain ⟨s1, hs1_eq⟩ := exists_state_of_wf_subset task.domain.preds task.objs _ hnext_wf
    have hs1_wf : ∀ a ∈ s1, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
        ∀ c ∈ a.args, c ∈ task.objs.toFinset := fun a ha => hnext_wf a (hs1_eq ▸ ha)
    have hs1_cons : Consistent s1 task.domain.tbox := by
      rw [← consistentSet_list, hs1_eq]; exact hnext_cons
    have happ_pddl : pddlTask.Applicable (liftState task.objs.toFinset { a | a ∈ s } true)
        ⟨compileAction (ansPredOf D) g.action, g.args⟩ := by
      refine ⟨?_, hlen, fun o ho => hOO' (hargs o ho), ?_⟩
      · simp only [pddlTask, compileDomain_def, List.mem_cons, List.mem_map]
        exact Or.inr ⟨g.action, hact, rfl⟩
      · simp only [compileAction_def,
          FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6,
          Atom.ground_def,
          List.map_nil]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (derivedModel_base_iff task.domain D pddlTask.objs.toFinset
            (liftState task.objs.toFinset { a | a ∈ s } true) (Or.inl rfl)
            (compileDomain task.domain D).numStrata).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact (origGuard_evalCW_iff task D true g.action.params _).mpr
            fun v hv => assignParams_mem_of_param hlen hargs hv
        · intro hpbot
          exact (derivedModel_pbot_iff task D true hs_wf).mp hpbot hcons
        · have hucqs_pre : ∀ u ∈ g.action.pre.ucqs, u ∈ task.domain.allUCQs := fun u hu =>
            List.mem_flatMap.mpr ⟨g.action, hact, List.mem_append_left _ hu⟩
          have hfv_pre := (hwf.2.2.2.2.2.2 g.action hact).1
          exact (compileECQ_iff task D true hs_wf g.action.pre hucqs_pre _ (fun v hv =>
            assignParams_mem_of_param hlen hargs (List.mem_toFinset.mp (hfv_pre hv)))).mpr hpre
    have happly_eq := compileAction_apply_sim task D hwf hs_wf hact hlen hargs rfl
    rw [← hs1_eq] at hrest happly_eq
    obtain ⟨s_end_list, h1, h2, h3, h4⟩ := ih s1 s_end hs1_wf hs1_cons hrest
    exact ⟨s_end_list, h1, h2, h3, ⟨happ_pddl, by rw [happly_eq]; exact h4⟩⟩

private theorem genericCompilation_plan_fwd (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) (π : List EKABGroundStep) (hπ : task.IsPlan π) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ∃ π', pddlTask.IsPlan π' ∧ π'.length = π.length + 1 := by
  intro pddlTask
  obtain ⟨s_end, hexec, hgoal⟩ := hπ
  have hinit_wf : ∀ a ∈ task.init, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset := fun a ha =>
    ⟨(hwf.2.2.2.2.2.1 a ha).1, (hwf.2.2.2.2.2.1 a ha).2, fun c hc => by
      apply hwf.2.1
      dsimp only [State.adom_def]
      generalize task.init = l at ha
      induction l with
      | nil => cases ha
      | cons hd tl ih =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset]
        rcases List.mem_cons.mp ha with rfl | htl
        · exact Or.inl hc
        · exact Or.inr (ih htl)⟩
  have hinit_set : { a | a ∈ pddlTask.init } =
      liftState task.objs.toFinset { a | a ∈ task.init } false := by
    ext a
    simp only [pddlTask, compileInit_def, liftState_def, Set.mem_ofPred_eq, List.mem_append,
      List.mem_map,
      List.mem_toFinset, Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro (⟨a0, ha0, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact Or.inl ⟨a0, ha0, rfl⟩
      · exact Or.inr ⟨o, ho, rfl⟩
    · rintro (⟨a0, ha0, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact Or.inl ⟨a0, ha0, rfl⟩
      · exact Or.inr ⟨o, ho, rfl⟩
  obtain ⟨hinit_app, hinit_apply⟩ := initAction_step_sim task D { a | a ∈ task.init }
  obtain ⟨s_end_list, hs_eq, hs_cons, hs_wf, hexec_pddl⟩ :=
    genericCompilation_executes_fwd task D hwf π task.init s_end hinit_wf hwf.1 hexec
  refine ⟨⟨initAction, []⟩ :: π.map (fun g => ⟨compileAction (ansPredOf D) g.action, g.args⟩),
    ⟨liftState task.objs.toFinset s_end true, ?_, ?_⟩, by simp⟩
  · rw [hinit_set]
    exact ⟨hinit_app, by rw [hinit_apply]; exact hexec_pddl⟩
  · simp only [pddlTask, compileGoal_def,
      FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6]
    refine ⟨?_, ?_, ?_⟩
    · exact (derivedModel_base_iff task.domain D (task.objs ++ D.allConsts).toFinset
        (liftState task.objs.toFinset s_end true) (Or.inl rfl)
        (compileDomain task.domain D).numStrata).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · intro hpbot
      rw [← hs_eq] at hpbot
      exact (derivedModel_pbot_iff task D true hs_wf).mp hpbot hs_cons
    · have hg : (task.goal.mapPred shiftBase).toAtom.ground (fun _ => 0) =
          task.goal.mapPred shiftBase := GroundAtom.ground_toAtom _ _
      rw [hg]
      exact (derivedModel_base_iff task.domain D (task.objs ++ D.allConsts).toFinset
        (liftState task.objs.toFinset s_end true)
        (Or.inr (Or.inr ⟨task.goal.pred, rfl⟩))
        (compileDomain task.domain D).numStrata).mpr (Or.inl ⟨task.goal, hgoal, rfl⟩)

private theorem not_initAction_applicable_when_true (task : EKABTask)
    (D : DomainRewriting task.domain) (s : Set GroundAtom) (args : List ℕ) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ¬ pddlTask.Applicable (liftState task.objs.toFinset s true) ⟨initAction, args⟩ := by
  intro pddlTask happ
  have hpre := happ.2.2.2
  simp only [initAction_def, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
    Atom.ground_def, List.map_nil] at hpre
  exact hpre ((derivedModel_base_iff task.domain D pddlTask.objs.toFinset
    (liftState task.objs.toFinset s true) (Or.inl rfl)
    (compileDomain task.domain D).numStrata).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private theorem genericCompilation_executes_bwd (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ∀ (π' : List PDDLGroundStep) (s : State) (s'_end : Set GroundAtom),
      (∀ a ∈ s, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
        ∀ c ∈ a.args, c ∈ task.objs.toFinset) →
      pddlTask.Executes (liftState task.objs.toFinset { a | a ∈ s } true) π' s'_end →
      ⟨predPBot, []⟩ ∉ pddlTask.derivedModel s'_end →
      ∃ (s_end : Set GroundAtom) (π : List EKABGroundStep),
        s'_end = liftState task.objs.toFinset s_end true ∧
        task.Executes { a | a ∈ s } π s_end := by
  intro pddlTask π'
  induction π' with
  | nil =>
    intro s s'_end _ hexec _
    simp only [PDDLTask.Executes_eq1] at hexec
    exact ⟨{ a | a ∈ s }, [], hexec, rfl⟩
  | cons g' rest ih =>
    intro s s'_end hs_wf hexec hnpbot_end
    obtain ⟨happ', hrest⟩ := hexec
    have hmem_act := happ'.1
    simp only [pddlTask, compileDomain_def, List.mem_cons, List.mem_map] at hmem_act
    rcases hmem_act with hinit | ⟨act, hact, hact_eq⟩
    · exfalso
      have h' : pddlTask.Applicable (liftState task.objs.toFinset { a | a ∈ s } true)
          ⟨initAction, g'.args⟩ := by
        cases g' with | mk a args => simp only at hinit; subst hinit; exact happ'
      exact not_initAction_applicable_when_true task D { a | a ∈ s } g'.args h'
    · have hlen' : g'.args.length = act.params.length := by
        have := happ'.2.1; rw [← hact_eq] at this; exact this
      have hpre' := happ'.2.2.2
      rw [← hact_eq] at hpre'
      simp only [compileAction_def,
        FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6,
        Atom.ground_def,
        List.map_nil] at hpre'
      obtain ⟨_, horig, _, hpre_ecq⟩ := hpre'
      have hparams_O : ∀ v ∈ act.params,
          assignParams act.params g'.args (fun _ => 0) v ∈ task.objs.toFinset :=
        (origGuard_evalCW_iff task D true act.params _).mp horig
      let gargs : List ℕ := act.params.map (assignParams act.params g'.args (fun _ => 0))
      have hlen_g : gargs.length = act.params.length := List.length_map _
      have hargs_g : ∀ o ∈ gargs, o ∈ task.objs.toFinset := by
        intro o ho
        simp only [gargs, List.mem_map] at ho
        obtain ⟨v, hv, rfl⟩ := ho
        exact hparams_O v hv
      have hassign_eq : assignParams act.params g'.args (fun _ => 0) =
          assignParams act.params gargs (fun _ => 0) :=
        (assignParams_map_eq act.params g'.args (fun _ => 0)).symm
      have hpre_ekab : act.pre.evalSet task.objs.toFinset { a | a ∈ s } task.domain.tbox
          (assignParams act.params gargs (fun _ => 0)) := by
        have hucqs_pre : ∀ u ∈ act.pre.ucqs, u ∈ task.domain.allUCQs := fun u hu =>
          List.mem_flatMap.mpr ⟨act, hact, List.mem_append_left _ hu⟩
        have hfv_pre := (hwf.2.2.2.2.2.2 act hact).1
        rw [← hassign_eq]
        exact (compileECQ_iff task D true hs_wf act.pre hucqs_pre _ (fun v hv =>
          hparams_O v (List.mem_toFinset.mp (hfv_pre hv)))).mp hpre_ecq
      have happly_eq : pddlTask.apply (liftState task.objs.toFinset { a | a ∈ s } true) g' =
          liftState task.objs.toFinset (task.apply { a | a ∈ s } ⟨act, gargs⟩) true := by
        cases g' with
        | mk a args =>
          simp only at hact_eq; subst hact_eq
          exact compileAction_apply_sim task D hwf hs_wf hact hlen_g hargs_g hassign_eq
      have hnext_wf := ekab_apply_preserves_wf task hwf (s := { a | a ∈ s })
        (fun a ha => hs_wf a ha) (g := ⟨act, gargs⟩) hact hlen_g hargs_g
      obtain ⟨s1, hs1_eq⟩ := exists_state_of_wf_subset task.domain.preds task.objs _ hnext_wf
      have hs1_wf : ∀ a ∈ s1, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
          ∀ c ∈ a.args, c ∈ task.objs.toFinset := fun a ha => hnext_wf a (hs1_eq ▸ ha)
      rw [happly_eq, ← hs1_eq] at hrest
      have hs1_cons : Consistent s1 task.domain.tbox := by
        by_contra hnot_cons
        have hpbot : ⟨predPBot, []⟩ ∈
            pddlTask.derivedModel (liftState task.objs.toFinset { a | a ∈ s1 } true) :=
          (derivedModel_pbot_iff task D true hs1_wf).mpr hnot_cons
        cases rest with
        | nil =>
          simp only [PDDLTask.Executes_eq1] at hrest
          rw [← hrest] at hpbot
          exact hnpbot_end hpbot
        | cons g2 rest2 =>
          have happ2 := hrest.1
          have hmem2 := happ2.1
          simp only [pddlTask, compileDomain_def, List.mem_cons, List.mem_map] at hmem2
          rcases hmem2 with hinit2 | ⟨act2, _, hact2_eq⟩
          · have h' : pddlTask.Applicable (liftState task.objs.toFinset { a | a ∈ s1 } true)
                ⟨initAction, g2.args⟩ := by
              cases g2 with | mk a args => simp only at hinit2; subst hinit2; exact happ2
            exact not_initAction_applicable_when_true task D { a | a ∈ s1 } g2.args h'
          · have hpre2 := happ2.2.2.2
            rw [← hact2_eq] at hpre2
            simp only [compileAction_def, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
              FOFormula.evalCW_eq6,
              Atom.ground_def, List.map_nil] at hpre2
            exact hpre2.2.2.1 hpbot
      have happ_ekab : task.Applicable { a | a ∈ s } ⟨act, gargs⟩ :=
        ⟨hact, hlen_g, hargs_g, hpre_ekab, by rw [← hs1_eq, consistentSet_list]; exact hs1_cons⟩
      obtain ⟨s_end, π_rest, hs'_eq, hexec_rest⟩ := ih s1 s'_end hs1_wf hrest hnpbot_end
      exact ⟨s_end, ⟨act, gargs⟩ :: π_rest, hs'_eq, ⟨happ_ekab, by rw [← hs1_eq]; exact hexec_rest⟩⟩

private theorem genericCompilation_plan_bwd (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    let pddlTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    pddlTask.HasPlan → task.HasPlan := by
  intro pddlTask ⟨π', s'_end, hexec, hgoal⟩
  have hinit_wf : ∀ a ∈ task.init, a.pred ∈ task.domain.preds ∧ a.args.length = a.pred.arity ∧
      ∀ c ∈ a.args, c ∈ task.objs.toFinset := fun a ha =>
    ⟨(hwf.2.2.2.2.2.1 a ha).1, (hwf.2.2.2.2.2.1 a ha).2, fun c hc => by
      apply hwf.2.1
      dsimp only [State.adom_def]
      generalize task.init = l at ha
      induction l with
      | nil => cases ha
      | cons hd tl ih =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset]
        rcases List.mem_cons.mp ha with rfl | htl
        · exact Or.inl hc
        · exact Or.inr (ih htl)⟩
  have hinit_set : { a | a ∈ pddlTask.init } =
      liftState task.objs.toFinset { a | a ∈ task.init } false := by
    ext a
    simp only [pddlTask, compileInit_def, liftState_def, Set.mem_ofPred_eq, List.mem_append,
      List.mem_map,
      List.mem_toFinset, Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro (⟨a0, ha0, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact Or.inl ⟨a0, ha0, rfl⟩
      · exact Or.inr ⟨o, ho, rfl⟩
    · rintro (⟨a0, ha0, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact Or.inl ⟨a0, ha0, rfl⟩
      · exact Or.inr ⟨o, ho, rfl⟩
  have hS_false : ⟨predS, []⟩ ∉
      pddlTask.derivedModel (liftState task.objs.toFinset { a | a ∈ task.init } false) := by
    simp only [PDDLTask.derivedModel_def, pddlTask]
    rw [derivedModel_base_iff task.domain D (task.objs ++ D.allConsts).toFinset
      (liftState task.objs.toFinset { a | a ∈ task.init } false) (Or.inl rfl)
      (compileDomain task.domain D).numStrata]
    rintro (⟨a0, _, heq⟩ | ⟨o, _, heq⟩ | ⟨hf, _⟩)
    · exact shiftBase_ne_predS a0.pred (congrArg GroundAtom.pred heq).symm
    · exact predS_ne_predOrig (congrArg GroundAtom.pred heq)
    · simp at hf
  rw [hinit_set] at hexec
  simp only [pddlTask, compileGoal_def,
    FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6] at hgoal
  obtain ⟨hS_end, hnpbot_end, hg_end⟩ := hgoal
  cases π' with
  | nil =>
    simp only [PDDLTask.Executes_eq1] at hexec
    subst hexec
    exact False.elim (hS_false hS_end)
  | cons g0 rest =>
    obtain ⟨happ0, hrest⟩ := hexec
    have hmem0 := happ0.1
    simp only [pddlTask, compileDomain_def, List.mem_cons, List.mem_map] at hmem0
    rcases hmem0 with hinit0 | ⟨act0, _, hact0_eq⟩
    · have hargs0 : g0.args = [] := by
        have := happ0.2.1; rw [hinit0] at this; exact List.eq_nil_of_length_eq_zero this
      have hg0_eq : g0 = ⟨initAction, []⟩ := by
        cases g0; simp only at hinit0 hargs0; rw [hinit0, hargs0]
      rw [hg0_eq, (initAction_step_sim task D { a | a ∈ task.init }).2] at hrest
      obtain ⟨s_end, π, hs'_eq, hexec_ekab⟩ :=
        genericCompilation_executes_bwd task D hwf rest task.init s'_end hinit_wf hrest hnpbot_end
      refine ⟨π, s_end, hexec_ekab, ?_⟩
      rw [hs'_eq] at hg_end
      have hgr : (task.goal.mapPred shiftBase).toAtom.ground (fun _ => 0) =
          task.goal.mapPred shiftBase := GroundAtom.ground_toAtom _ _
      simp only [PDDLTask.derivedModel_def] at hg_end
      rw [hgr, derivedModel_base_iff task.domain D (task.objs ++ D.allConsts).toFinset
        (liftState task.objs.toFinset s_end true)
        (Or.inr (Or.inr ⟨task.goal.pred, rfl⟩))
        (compileDomain task.domain D).numStrata] at hg_end
      rcases hg_end with ⟨a0, ha0, heq⟩ | ⟨o, _, heq⟩ | ⟨_, heq⟩
      · have hge : task.goal = a0 := by
          cases h1 : task.goal; cases a0
          simp only [h1, GroundAtom.mapPred_def, GroundAtom.mk.injEq] at heq
          exact congrArg₂ GroundAtom.mk (shiftBase_injective heq.1) heq.2
        rw [hge]; exact ha0
      · exact False.elim (shiftBase_ne_predOrig task.goal.pred (congrArg GroundAtom.pred heq))
      · exact False.elim (shiftBase_ne_predS task.goal.pred (congrArg GroundAtom.pred heq))
    · exfalso
      have hpre0 := happ0.2.2.2
      rw [← hact0_eq] at hpre0
      simp only [compileAction_def,
        FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6,
        Atom.ground_def,
        List.map_nil] at hpre0
      exact hS_false hpre0.1

/-! ### Theorem 1: Generic Compilation Scheme and Exact Plan-Size Preservation -/

/-- **Theorem 1 (Part 1)** (`generic-compilation.tex:63`, `thm:generic-compilation`):
Given a rewriting family on a class `Class` of Datalog¬-rewritable eKAB domains, Definition 5
yields a valid `CompilationScheme Class`. -/
@[expose]
noncomputable def genericCompilationScheme {Class : Set EKABDomain}
    (F : RewritingFamily Class) : CompilationScheme Class where
  fδ Δ := @dite _ (Δ ∈ Class) (Classical.propDecidable _)
    (fun h => compileDomain Δ (F Δ h)) (fun _ => ⟨[], [], [], [], 0, []⟩)
  fo Δ := @dite _ (Δ ∈ Class) (Classical.propDecidable _)
    (fun h => (F Δ h).allConsts) (fun _ => [])
  fi := compileInit
  fg := compileGoal
  wf_preserved task hwf hC := by
    simp only [hC, ↓reduceDIte]
    exact compileTask_wellFormed task (F task.domain hC) hwf
  plan_iff task hwf hC := by
    simp only [hC, ↓reduceDIte]
    constructor
    · rintro ⟨π, hπ⟩
      obtain ⟨π', hπ', _⟩ := genericCompilation_plan_fwd task (F task.domain hC) hwf π hπ
      exact ⟨π', hπ'⟩
    · exact genericCompilation_plan_bwd task (F task.domain hC) hwf
  fi_poly := computableInPolyTime_compileInit
  fg_poly := computableInPolyTime_compileGoal

/-- **Theorem 1 (Part 2)** (`generic-compilation.tex:63`, `thm:generic-compilation`):
The generic compilation scheme of Definition 5 preserves plan size **exactly** (every eKAB plan
`π` translates to a compiled PDDL plan `π'` of length `π.length + 1`). -/
theorem genericCompilation_preservesPlanSizeExact {Class : Set EKABDomain}
    (F : RewritingFamily Class) :
    (genericCompilationScheme F).PreservesPlanSizeExact := by
  refine ⟨1, fun task hwf hC π hπ => ?_⟩
  simp only [CompilationScheme.compile_def, genericCompilationScheme, hC, ↓reduceDIte]
  obtain ⟨π', hπ', hlen⟩ := genericCompilation_plan_fwd task (F task.domain hC) hwf π hπ
  exact ⟨π', hπ', hlen.le⟩

private theorem compileTask_norm_arities (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    let t : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    (∀ a ∈ t.init, a.args.length = a.pred.arity) ∧
    (∀ act ∈ t.domain.actions, ∀ e ∈ act.effs,
      ∀ at_ ∈ e.add, at_.args.length = at_.pred.arity) ∧
    (∀ a ∈ t.goal.atoms,
      a.pred ∈ t.domain.basePreds ++ t.domain.derPreds ∧ a.args.length = a.pred.arity) := by
  intro t
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [t, compileInit_def, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨a0, ha0, rfl⟩ | ⟨o, _, rfl⟩
    · exact (hwf.2.2.2.2.2.1 a0 ha0).2
    · rfl
  · intro act hact e he at_ hat
    simp only [t, compileDomain_def, List.mem_cons, List.mem_map] at hact
    rcases hact with rfl | ⟨act0, hact0, rfl⟩
    · simp only [initAction_def, List.mem_singleton] at he; subst he
      simp only [List.mem_singleton] at hat; subst hat; rfl
    · simp only [compileAction_def, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      simp only [compileEffect_def, List.mem_map] at hat
      obtain ⟨at0, hat0, rfl⟩ := hat
      exact ((hwf.2.2.2.2.2.2 act0 hact0).2 e0 he0).2.1 at0 hat0 |>.2.1
  · intro a ha
    simp only [t, compileGoal_def, FOFormula.atoms_eq6, FOFormula.atoms_eq3, FOFormula.atoms_eq5,
      List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨List.mem_append_left _ (by dsimp [t]; simp [compileDomain_def]), rfl⟩
    · exact ⟨List.mem_append_right _ (by dsimp [t]; simp [compileDomain_def]), rfl⟩
    · refine ⟨List.mem_append_left _ ?_, ?_⟩
      · dsimp [t]
        simp only [compileDomain_def, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨task.goal.pred, hwf.2.2.2.1, rfl⟩)
      · simp [GroundAtom.toAtom_def, GroundAtom.mapPred_def, shiftBase_def, hwf.2.2.2.2.1]

/-- **Theorem 1 (Full FO-Rule PDDL, Part 1)** (`generic-compilation.tex:63`,
`preliminaries.tex:190`): Normalizing the compiled Datalog¬ rules of Definition 5 produces a valid
`CompilationSchemeFO`. -/
@[expose]
noncomputable def genericCompilationSchemeFO {Class : Set EKABDomain}
    (F : RewritingFamily Class) : CompilationSchemeFO Class where
  fδ Δ := @dite _ (Δ ∈ Class) (Classical.propDecidable _)
    (fun h => normDatalogToFODomain (compileDomain Δ (F Δ h))) (fun _ => ⟨[], [], [], [], 0, []⟩)
  fo Δ := @dite _ (Δ ∈ Class) (Classical.propDecidable _)
    (fun h => (F Δ h).allConsts) (fun _ => [])
  fi := compileInit
  fg := compileGoal
  wf_preserved task hwf hC := by
    simp only [hC, ↓reduceDIte]
    have hwf_pddl := (genericCompilationScheme F).wf_preserved task hwf hC
    simp only [genericCompilationScheme, hC, ↓reduceDIte] at hwf_pddl
    exact ⟨normDatalogToFODomain_wellFormed _ hwf_pddl.1,
      normDatalogTaskToFOTask_consts_ok _ hwf_pddl,
      hwf_pddl.2.2.1, hwf_pddl.2.2.2.1, hwf_pddl.2.2.2.2⟩
  plan_iff task hwf hC := by
    simp only [hC, ↓reduceDIte]
    let pddlTask : PDDLTask :=
      ⟨compileDomain task.domain (F task.domain hC), task.objs ++ (F task.domain hC).allConsts,
        compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    have hwf_pddl : pddlTask.WellFormed := by
      have h := (genericCompilationScheme F).wf_preserved task hwf hC
      simpa only [genericCompilationScheme, hC, ↓reduceDIte] using h
    have har := compileTask_norm_arities task (F task.domain hC) hwf
    have hnorm := normDatalogToFODomain_isPlan_iff pddlTask hwf_pddl har.1 har.2.1 har.2.2
    refine ((genericCompilationScheme F).plan_iff task hwf hC).trans ?_
    simpa only [genericCompilationScheme, hC, ↓reduceDIte] using hnorm.2.symm
  fi_poly := computableInPolyTime_compileInit
  fg_poly := computableInPolyTime_compileGoal

/-- **Theorem 1 (Full FO-Rule PDDL, Part 2)** (`generic-compilation.tex:63`,
`preliminaries.tex:190`): The normalized generic compilation scheme preserves plan size **exactly**
(`|π'| = |π| + 1`). -/
theorem genericCompilation_preservesPlanSizeExactFO {Class : Set EKABDomain}
    (F : RewritingFamily Class) :
    (genericCompilationSchemeFO F).PreservesPlanSizeExact := by
  refine ⟨1, fun task hwf hC π hπ => ?_⟩
  simp only [CompilationSchemeFO.compile_def, genericCompilationSchemeFO, hC, ↓reduceDIte]
  let pddlTask : PDDLTask :=
    ⟨compileDomain task.domain (F task.domain hC), task.objs ++ (F task.domain hC).allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
  have hwf_pddl : pddlTask.WellFormed := by
    have h := (genericCompilationScheme F).wf_preserved task hwf hC
    simpa only [genericCompilationScheme, hC, ↓reduceDIte] using h
  have har := compileTask_norm_arities task (F task.domain hC) hwf
  have hnorm := (normDatalogToFODomain_isPlan_iff pddlTask hwf_pddl har.1 har.2.1 har.2.2).1
  obtain ⟨π1, hπ1, hlen1⟩ := genericCompilation_plan_fwd task (F task.domain hC) hwf π hπ
  obtain ⟨π2, hπ2, hlen2⟩ := hnorm π1 hπ1
  exact ⟨π2, hπ2, by omega⟩

/-! ### Counterexample Showing Necessity of Guarding Effect Variables with `Orig` -/

/-- Compiling witness demonstrating why Definition 5 must guard effect variables (and symmetrically
ECQ existential quantifiers) against auxiliary constants `f_o(Δ) \ O`:
on the eKAB task with `O = [0]`, `I = [B(0)]`, `G = g()`, and a single action whose effect is
`⟨[0], ¬ B(y), [g()], []⟩`, no eKAB plan exists (since `B(0)` holds on the only original object),
whereas omitting `Orig(y)` in the compiled effect allows `y = 1 ∈ f_o(Δ)` to fire the effect and
create a spurious PDDL plan. -/
theorem genericCompilation_unguarded_counterexample :
    let predB : PredSym := ⟨0, 1⟩
    let predG : PredSym := ⟨1, 0⟩
    let act : EKABAction := ⟨[], .not (.atom ⟨predG, []⟩),
      [⟨[0], .not (.atom ⟨predB, [.var 0]⟩), [⟨predG, []⟩], []⟩]⟩
    let Δ : EKABDomain := ⟨[predB, predG], [act], []⟩
    let task : EKABTask := ⟨Δ, [0], [⟨predB, [0]⟩], ⟨predG, []⟩⟩
    let unguardedEff : PDDLEffect :=
      ⟨[0], .not (.atom ⟨shiftBase predB, [.var 0]⟩), [⟨shiftBase predG, []⟩], []⟩
    let unguardedAct : PDDLAction :=
      ⟨[], .and (.atom ⟨predS, []⟩) (.not (.atom ⟨shiftBase predG, []⟩)), [unguardedEff]⟩
    let unguardedDom : PDDLDomain :=
      ⟨[predS, predOrig, shiftBase predB, shiftBase predG], [],
       [initAction, unguardedAct], [], 0, []⟩
    let unguardedTask : PDDLTask :=
      ⟨unguardedDom, [0, 1], compileInit ([0], [⟨predB, [0]⟩]),
       compileGoal ([0], ⟨predG, []⟩)⟩
    task.WellFormed ∧ ¬ task.HasPlan ∧ unguardedTask.HasPlan := by
  intro predB predG act Δ task unguardedEff unguardedAct unguardedDom unguardedTask
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨Unit, ⟨()⟩, ⟨fun _ => (), fun _ _ => True⟩, fun _ _ => trivial,
      (fun _ h => nomatch h)⟩, ?_, ?_, by simp [task, Δ], rfl, ?_, ?_⟩
    · intro c hc
      simp only [task, State.adom_def, List.foldr_cons, List.foldr_nil, Finset.union_empty,
        List.mem_toFinset, List.mem_singleton] at hc
      subst hc; simp [task]
    · intro c hc; simp [task] at hc
    · intro a ha; simp only [task, List.mem_singleton] at ha; subst ha
      exact ⟨by simp [task, Δ], rfl⟩
    · intro a ha
      simp only [task, Δ, List.mem_singleton] at ha; subst ha
      refine ⟨by simp [act, ECQ.freeVars_eq1, ECQ.freeVars_eq3, Atom.vars_def], fun e he => ?_⟩
      simp only [act, List.mem_singleton] at he; subst he
      refine ⟨by simp [ECQ.freeVars_eq1, ECQ.freeVars_eq3,
        Atom.vars_def, Term.vars_eq1], fun at_ hat => ?_,
        (fun _ h => nomatch h)⟩
      simp only [List.mem_singleton] at hat; subst hat
      exact ⟨by simp [task, Δ], rfl, by simp [Atom.consts_def], by simp [Atom.vars_def]⟩
  · rintro ⟨π, s_end, hexec, hgoal⟩
    have hinv : ∀ (steps : List EKABGroundStep) (s s' : Set GroundAtom),
        (⟨predB, [0]⟩ ∈ s ∧ ⟨predG, []⟩ ∉ s) →
        task.Executes s steps s' →
        ⟨predB, [0]⟩ ∈ s' ∧ ⟨predG, []⟩ ∉ s' := by
      intro steps
      induction steps with
      | nil =>
        intro s s' hs hex; simp only [EKABTask.Executes_eq1] at hex; subst hex; exact hs
      | cons g rest ih =>
        intro s s' ⟨hB, hG⟩ ⟨happ, hrest⟩
        apply ih (task.apply s g) s' _ hrest
        have hg_act : g.action = act := by
          have := happ.1; simp only [task, Δ, List.mem_singleton] at this; exact this
        have hnofire : ∀ e σ, ¬ task.EffectFires s g e σ := by
          intro e σ ⟨he, hσv, _, hcond⟩
          rw [hg_act] at he
          simp only [act, List.mem_singleton] at he; subst he
          have hσ0 : σ 0 = 0 := by
            have hm := hσv 0 List.mem_cons_self
            simp only [task, List.mem_toFinset, List.mem_singleton] at hm
            exact hm
          simp only [ECQ.evalSet_eq1, ECQ.evalSet_eq3,
            Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1,
            hσ0] at hcond
          exact hcond hB
        constructor
        · exact Or.inr ⟨hB, fun e σ hf => False.elim (hnofire e σ hf)⟩
        · rintro (⟨e, σ, hf, _⟩ | ⟨hGin, _⟩)
          · exact hnofire e σ hf
          · exact hG hGin
    exact (hinv π { a | a ∈ task.init } s_end
      ⟨by simp [task], by simp [task, predG, predB]⟩ hexec).2 hgoal
  · let s0 : Set GroundAtom := { a | a ∈ unguardedTask.init }
    let s1 : Set GroundAtom := unguardedTask.apply s0 ⟨initAction, []⟩
    let s2 : Set GroundAtom := unguardedTask.apply s1 ⟨unguardedAct, []⟩
    have hder : ∀ s, unguardedTask.derivedModel s = s := fun _ => rfl
    have hS0 : ⟨predS, []⟩ ∉ s0 := by
      simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
        List.mem_map,
        List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, rfl, heq⟩
        exact shiftBase_ne_predS predB (congrArg GroundAtom.pred heq)
      · rintro ⟨_, rfl, heq⟩
        exact predS_ne_predOrig (congrArg GroundAtom.pred heq).symm
    have hG0 : ⟨shiftBase predG, []⟩ ∉ s0 := by
      simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
        List.mem_map,
        List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, rfl, heq⟩
        have := shiftBase_injective (congrArg GroundAtom.pred heq)
        simp [predB, predG] at this
      · rintro ⟨_, rfl, heq⟩
        exact shiftBase_ne_predOrig predG (congrArg GroundAtom.pred heq).symm
    have hB1_0 : ⟨shiftBase predB, [1]⟩ ∉ s0 := by
      simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
        List.mem_map,
        List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, rfl, heq⟩
        simp [GroundAtom.mapPred_def] at heq
      · rintro ⟨_, rfl, heq⟩
        exact shiftBase_ne_predOrig predB (congrArg GroundAtom.pred heq).symm
    have hS1 : ⟨predS, []⟩ ∈ s1 := Or.inl ⟨⟨[], .top, [⟨predS, []⟩], []⟩, fun _ => 0,
      ⟨List.mem_cons_self, (fun _ h => nomatch h), fun _ _ => rfl, trivial⟩,
      ⟨predS, []⟩, List.mem_cons_self, rfl⟩
    have hG1 : ⟨shiftBase predG, []⟩ ∉ s1 := by
      rintro (⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h0, _⟩)
      · simp only [initAction_def, List.mem_singleton] at he; subst he
        simp only [List.mem_singleton] at hat; subst hat
        exact shiftBase_ne_predS predG (congrArg GroundAtom.pred heq)
      · exact hG0 h0
    have hB1_1 : ⟨shiftBase predB, [1]⟩ ∉ s1 := by
      rintro (⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h0, _⟩)
      · simp only [initAction_def, List.mem_singleton] at he; subst he
        simp only [List.mem_singleton] at hat; subst hat
        exact shiftBase_ne_predS predB (congrArg GroundAtom.pred heq)
      · exact hB1_0 h0
    let σ2 : ℕ → ℕ := Function.update (fun _ => 0) 0 1
    have hfires2 : unguardedTask.EffectFires s1 ⟨unguardedAct, []⟩ unguardedEff σ2 := by
      refine ⟨List.mem_cons_self, fun v hv => ?_, fun v hv => ?_, ?_⟩
      · simp only [unguardedEff, List.mem_singleton] at hv; subst hv
        simp only [σ2, Function.update_self, unguardedTask, List.mem_toFinset, List.mem_cons]
        exact Or.inr (Or.inl trivial)
      · simp only [unguardedEff, List.mem_singleton] at hv
        simp only [σ2, Function.update_of_ne hv, unguardedAct, assignParams_eq1]
      · simp only [unguardedEff, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
          Atom.ground_def, List.map_cons, List.map_nil,
          Term.eval_eq1, σ2, Function.update_self, hder]
        exact hB1_1
    refine ⟨[⟨initAction, []⟩, ⟨unguardedAct, []⟩], s2, ?_, ?_⟩
    · refine ⟨⟨?_, rfl, (fun _ h => nomatch h), ?_⟩, ⟨?_, rfl, (fun _ h => nomatch h), ?_⟩, rfl⟩
      · simp [unguardedTask, unguardedDom]
      · simp only [initAction_def, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
          Atom.ground_def, List.map_nil, hder]
        exact hS0
      · simp [unguardedTask, unguardedDom]
      · simp only [unguardedAct, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6,
          Atom.ground_def, List.map_nil, hder]
        exact ⟨hS1, hG1⟩
    · simp only [unguardedTask, compileGoal_def,
        FOFormula.evalCW_eq3, FOFormula.evalCW_eq5, FOFormula.evalCW_eq6,
        Atom.ground_def,
        List.map_nil]
      refine ⟨Or.inr ⟨hS1, fun e _ ⟨he, _, _, _⟩ _ hat => by
        simp only [unguardedAct, List.mem_singleton] at he; subst he; cases hat⟩, ?_, ?_⟩
      · rintro (⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h1, _⟩)
        · simp only [unguardedAct, List.mem_singleton] at he; subst he
          simp only [unguardedEff, List.mem_singleton] at hat; subst hat
          exact shiftBase_ne_predPBot predG (congrArg GroundAtom.pred heq).symm
        · rcases h1 with ⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h0, _⟩
          · simp only [initAction_def, List.mem_singleton] at he; subst he
            simp only [List.mem_singleton] at hat; subst hat
            exact predS_ne_predPBot (congrArg GroundAtom.pred heq).symm
          · simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
              List.mem_map, List.mem_singleton] at h0
            rcases h0 with ⟨_, rfl, heq⟩ | ⟨_, rfl, heq⟩
            · exact shiftBase_ne_predPBot predB (congrArg GroundAtom.pred heq)
            · exact predOrig_ne_predPBot (congrArg GroundAtom.pred heq)
      · exact Or.inl ⟨unguardedEff, σ2, hfires2, ⟨shiftBase predG, []⟩,
          List.mem_cons_self, rfl⟩

/-- Compiling witness demonstrating why Definition 5 must guard existential quantifiers inside
ECQs (`compileECQ`) against auxiliary constants `f_o(Δ) \ O`:
on the eKAB task with `O = [0]`, `I = [B(0)]`, `G = g()`, and a single action whose precondition
is `∃ y. ¬ B(y)` and unconditional effect adds `g()`, no eKAB plan exists (since `B(0)` holds on the
only original object), whereas omitting `Orig(y)` under `∃ y` allows `y = 1 ∈ f_o(Δ)` to satisfy
the precondition and create a spurious PDDL plan. -/
theorem genericCompilation_unguarded_ex_counterexample :
    let predB : PredSym := ⟨0, 1⟩
    let predG : PredSym := ⟨1, 0⟩
    let act : EKABAction := ⟨[], .ex 0 (.not (.atom ⟨predB, [.var 0]⟩)),
      [⟨[], .atom ⟨predB, [.const 0]⟩, [⟨predG, []⟩], []⟩]⟩
    let Δ : EKABDomain := ⟨[predB, predG], [act], []⟩
    let task : EKABTask := ⟨Δ, [0], [⟨predB, [0]⟩], ⟨predG, []⟩⟩
    let unguardedPre : FOFormula :=
      .and (.atom ⟨predS, []⟩) (.ex 0 (.not (.atom ⟨shiftBase predB, [.var 0]⟩)))
    let unguardedAct : PDDLAction :=
      ⟨[], unguardedPre, [⟨[], .atom ⟨shiftBase predB, [.const 0]⟩, [⟨shiftBase predG, []⟩], []⟩]⟩
    let unguardedDom : PDDLDomain :=
      ⟨[predS, predOrig, shiftBase predB, shiftBase predG], [],
       [initAction, unguardedAct], [], 0, []⟩
    let unguardedTask : PDDLTask :=
      ⟨unguardedDom, [0, 1], compileInit ([0], [⟨predB, [0]⟩]),
       compileGoal ([0], ⟨predG, []⟩)⟩
    task.WellFormed ∧ ¬ task.HasPlan ∧ unguardedTask.HasPlan := by
  intro predB predG act Δ task unguardedPre unguardedAct unguardedDom unguardedTask
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨Unit, ⟨()⟩, ⟨fun _ => (), fun _ _ => True⟩, fun _ _ => trivial,
      (fun _ h => nomatch h)⟩, ?_, ?_, by simp [task, Δ], rfl, ?_, ?_⟩
    · intro c hc
      simp only [task, State.adom_def, List.foldr_cons, List.foldr_nil, Finset.union_empty,
        List.mem_toFinset, List.mem_singleton] at hc
      subst hc; simp [task]
    · intro c hc; simp [task] at hc
    · intro a ha; simp only [task, List.mem_singleton] at ha; subst ha
      exact ⟨by simp [task, Δ], rfl⟩
    · intro a ha
      simp only [task, Δ, List.mem_singleton] at ha; subst ha
      refine ⟨by simp [act, ECQ.freeVars_eq1, ECQ.freeVars_eq3, ECQ.freeVars_eq5,
        Atom.vars_def, Term.vars_eq1], fun e he => ?_⟩
      simp only [act, List.mem_singleton] at he; subst he
      refine ⟨by simp [ECQ.freeVars_eq1, Atom.vars_def, Term.vars_eq2], fun at_ hat => ?_,
        (fun _ h => nomatch h)⟩
      simp only [List.mem_singleton] at hat; subst hat
      exact ⟨by simp [task, Δ], rfl, by simp [Atom.consts_def], by simp [Atom.vars_def]⟩
  · rintro ⟨π, s_end, hexec, hgoal⟩
    cases π with
    | nil =>
      simp only [EKABTask.Executes_eq1] at hexec; subst hexec
      simp [task, predG, predB] at hgoal
    | cons g rest =>
      have happ := hexec.1
      have hact : g.action = act := by
        have := happ.1; simp only [task, Δ, List.mem_singleton] at this; exact this
      have hpre := happ.2.2.2.1
      rw [hact] at hpre
      simp only [act, ECQ.evalSet_eq5, ECQ.evalSet_eq3, ECQ.evalSet_eq1,
        Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1,
        Function.update_self, task, List.mem_toFinset, List.mem_singleton] at hpre
      obtain ⟨o, rfl, hnot⟩ := hpre
      exact hnot rfl
  · let s0 : Set GroundAtom := { a | a ∈ unguardedTask.init }
    let s1 : Set GroundAtom := unguardedTask.apply s0 ⟨initAction, []⟩
    let s2 : Set GroundAtom := unguardedTask.apply s1 ⟨unguardedAct, []⟩
    have hder : ∀ s, unguardedTask.derivedModel s = s := fun _ => rfl
    have hS0 : ⟨predS, []⟩ ∉ s0 := by
      simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
        List.mem_map, List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, rfl, heq⟩; exact shiftBase_ne_predS predB (congrArg GroundAtom.pred heq)
      · rintro ⟨_, rfl, heq⟩; exact predS_ne_predOrig (congrArg GroundAtom.pred heq).symm
    have hB1_0 : ⟨shiftBase predB, [1]⟩ ∉ s0 := by
      simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
        List.mem_map, List.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, rfl, heq⟩; simp [GroundAtom.mapPred_def] at heq
      · rintro ⟨_, rfl, heq⟩; exact shiftBase_ne_predOrig predB (congrArg GroundAtom.pred heq).symm
    have hS1 : ⟨predS, []⟩ ∈ s1 := Or.inl ⟨⟨[], .top, [⟨predS, []⟩], []⟩, fun _ => 0,
      ⟨List.mem_cons_self, (fun _ h => nomatch h), fun _ _ => rfl, trivial⟩,
      ⟨predS, []⟩, List.mem_cons_self, rfl⟩
    have hB1_1 : ⟨shiftBase predB, [1]⟩ ∉ s1 := by
      rintro (⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h0, _⟩)
      · simp only [initAction_def, List.mem_singleton] at he; subst he
        simp only [List.mem_singleton] at hat; subst hat
        exact shiftBase_ne_predS predB (congrArg GroundAtom.pred heq)
      · exact hB1_0 h0
    let eff2 : PDDLEffect := ⟨[], .atom ⟨shiftBase predB, [.const 0]⟩, [⟨shiftBase predG, []⟩], []⟩
    have hB0_1 : ⟨shiftBase predB, [0]⟩ ∈ s1 := Or.inr ⟨List.mem_cons_self,
      fun e _ ⟨he, _, _, _⟩ _ hat => by
        simp only [initAction_def, List.mem_singleton] at he; subst he; cases hat⟩
    have hfires2 : unguardedTask.EffectFires s1 ⟨unguardedAct, []⟩ eff2 (fun _ => 0) :=
      ⟨List.mem_cons_self, (fun _ h => nomatch h), (fun _ _ => rfl), hB0_1⟩
    refine ⟨[⟨initAction, []⟩, ⟨unguardedAct, []⟩], s2, ?_, ?_⟩
    · refine ⟨⟨?_, rfl, (fun _ h => nomatch h), ?_⟩, ⟨?_, rfl, (fun _ h => nomatch h), ?_⟩, rfl⟩
      · simp [unguardedTask, unguardedDom]
      · simp only [initAction_def, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
          Atom.ground_def, List.map_nil, hder]
        exact hS0
      · simp [unguardedTask, unguardedDom]
      · simp only [unguardedAct, unguardedPre, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
          FOFormula.evalCW_eq6, FOFormula.evalCW_eq8, Atom.ground_def, List.map_cons,
          List.map_nil, Term.eval_eq1, Function.update_self, hder]
        refine ⟨hS1, 1, ?_, hB1_1⟩
        simp [unguardedTask]
    · simp only [unguardedTask, compileGoal_def, FOFormula.evalCW_eq3, FOFormula.evalCW_eq5,
        FOFormula.evalCW_eq6, Atom.ground_def, List.map_nil]
      refine ⟨Or.inr ⟨hS1, fun e _ ⟨he, _, _, _⟩ _ hat => by
        simp only [unguardedAct, List.mem_singleton] at he; subst he; cases hat⟩, ?_, ?_⟩
      · rintro (⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h1, _⟩)
        · simp only [unguardedAct, List.mem_singleton] at he; subst he
          simp only [List.mem_singleton] at hat; subst hat
          exact shiftBase_ne_predPBot predG (congrArg GroundAtom.pred heq).symm
        · rcases h1 with ⟨e, _, ⟨he, _, _, _⟩, at_, hat, heq⟩ | ⟨h0, _⟩
          · simp only [initAction_def, List.mem_singleton] at he; subst he
            simp only [List.mem_singleton] at hat; subst hat
            exact predS_ne_predPBot (congrArg GroundAtom.pred heq).symm
          · simp only [s0, unguardedTask, compileInit_def, Set.mem_ofPred_eq, List.mem_append,
              List.mem_map, List.mem_singleton] at h0
            rcases h0 with ⟨_, rfl, heq⟩ | ⟨_, rfl, heq⟩
            · exact shiftBase_ne_predPBot predB (congrArg GroundAtom.pred heq)
            · exact predOrig_ne_predPBot (congrArg GroundAtom.pred heq)
      · exact Or.inl ⟨eff2, fun _ => 0, hfires2, ⟨shiftBase predG, []⟩, List.mem_cons_self, rfl⟩

theorem genericCompilationScheme_fδ {Class : Set EKABDomain} (F : RewritingFamily Class)
    {Δ : EKABDomain} (hC : Δ ∈ Class) :
    (genericCompilationScheme F).fδ Δ = compileDomain Δ (F Δ hC) := by
  simp only [genericCompilationScheme, hC, ↓reduceDIte]

theorem genericCompilationScheme_fo {Class : Set EKABDomain} (F : RewritingFamily Class)
    {Δ : EKABDomain} (hC : Δ ∈ Class) :
    (genericCompilationScheme F).fo Δ = (F Δ hC).allConsts := by
  simp only [genericCompilationScheme, hC, ↓reduceDIte]

theorem genericCompilationScheme_fi {Class : Set EKABDomain} (F : RewritingFamily Class) :
    (genericCompilationScheme F).fi = compileInit := rfl

theorem genericCompilationScheme_fg {Class : Set EKABDomain} (F : RewritingFamily Class) :
    (genericCompilationScheme F).fg = compileGoal := rfl

end Papers.arxiv_2203_09361
