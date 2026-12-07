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

public import Papers.arxiv_2203_09361.HornALCHOIQRewriting

/-!
# Trimmed Generic Compilation for Horn-ALCHOIQ eKABs

Defines `HornALCHOIQDomains`, `copyRulesTrim`, and `compileDomainTrim`, and proves that trimming
copy rules to arity `≤ 2` preserves well-formedness (`compileDomainTrim_wellFormed`,
`compileTaskTrim_wellFormed`) and exact plans (`compileDomainTrim_isPlan_iff`).
-/

public section

namespace Papers.arxiv_2203_09361

/-- Class of Horn-$\mathcal{ALCHOIQ}$ eKAB domains (`polynomial-compilation.tex`): domains whose
TBox equals `T.toTBox` for some well-formed `HornALCHOIQTBox`, and whose ECQ-embedded UCQs are
over `T`'s signature with all unquantified variables listed in `fv`. -/
@[expose]
def HornALCHOIQDomains : Set EKABDomain :=
  { Δ | ∃ T : HornALCHOIQTBox, T.WellFormed ∧ Δ.tbox = T.toTBox ∧
      ∀ p ∈ Δ.allUCQs, p.1.OverTBox T ∧
        ∀ cq ∈ p.1, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2 }

/-- Copy rules restricted to predicates of arity `≤ 2` (`Δ.domPred` and Horn-$\mathcal{ALCHOIQ}$
concept/role predicates), avoiding exponential arity blowup from unused high-arity symbols. -/
@[expose]
def copyRulesTrim (Δ : EKABDomain) (k : ℕ) : DatalogProgram :=
  (Δ.rewPreds.filter fun p => p.arity ≤ 2).map (copyRule Δ k)

theorem copyRulesTrim_def (Δ : EKABDomain) (k : ℕ) :
    copyRulesTrim Δ k = (Δ.rewPreds.filter fun p => p.arity ≤ 2).map (copyRule Δ k) := rfl

/-- Bit-length-polynomial compiled PDDL domain matching `compileDomain Δ D` on all reachable
predicates while filtering copy rules to arity `≤ 2`. -/
@[expose]
noncomputable def compileDomainTrim (Δ : EKABDomain) (D : DomainRewriting Δ) : PDDLDomain :=
  let rwBotProg := D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts
  let copyBot := copyRulesTrim Δ 0
  let rwUCQProgs : DatalogProgram :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
        copyRulesTrim Δ k
  let pbotRule : DatalogRule :=
    ⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩
  let allRules := rwBotProg ++ copyBot ++ rwUCQProgs ++ [pbotRule]
  let d := compileDomain Δ D
  ⟨d.basePreds, d.derPreds, d.actions, allRules, d.numStrata, d.strataTable⟩

private def trimPred (Δ : EKABDomain) (q : PredSym) : Prop :=
  ∃ k p, q = renameRewPred k p ∧ p ∈ Δ.rewPreds ∧ 2 < p.arity

theorem mem_copyRulesTrim_iff {Δ : EKABDomain} {k : ℕ} {r : DatalogRule} :
    r ∈ copyRulesTrim Δ k ↔ ∃ p ∈ Δ.rewPreds, p.arity ≤ 2 ∧ r = copyRule Δ k p := by
  simp only [copyRulesTrim, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨hp, har⟩, rfl⟩; exact ⟨p, hp, har, rfl⟩
  · rintro ⟨p, hp, har, rfl⟩; exact ⟨p, ⟨hp, har⟩, rfl⟩

private theorem compileDomainTrim_rules_subset (Δ : EKABDomain) (D : DomainRewriting Δ) :
    ∀ r ∈ (compileDomainTrim Δ D).rules, r ∈ (compileDomain Δ D).rules := by
  intro r hr
  simp only [compileDomainTrim, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists, List.mem_singleton] at hr
  simp only [compileDomain_def, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists, List.mem_singleton]
  rcases hr with ((hr1 | hr2) | ⟨p, hp, hr3 | hr4⟩) | rfl
  · exact Or.inl (Or.inl (Or.inl hr1))
  · rcases mem_copyRulesTrim_iff.mp hr2 with ⟨q, hq, _, rfl⟩
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  · exact Or.inl (Or.inr ⟨p, hp, Or.inl hr3⟩)
  · rcases mem_copyRulesTrim_iff.mp hr4 with ⟨q, hq, _, rfl⟩
    exact Or.inl (Or.inr ⟨p, hp, Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩)
  · exact Or.inr rfl

private theorem compileDomain_rule_diff_trimPred (Δ : EKABDomain) (D : DomainRewriting Δ)
    {r : DatalogRule} (hfull : r ∈ (compileDomain Δ D).rules)
    (hntrim : r ∉ (compileDomainTrim Δ D).rules) :
    trimPred Δ r.head.pred := by
  simp only [compileDomain_def, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists, List.mem_singleton] at hfull
  simp only [compileDomainTrim, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists, List.mem_singleton] at hntrim
  rcases hfull with ((h1 | h2) | ⟨p, hp, h3 | h4⟩) | rfl
  · exact False.elim (hntrim (Or.inl (Or.inl (Or.inl h1))))
  · simp only [copyRules_def, List.mem_map] at h2
    obtain ⟨q, hq, rfl⟩ := h2
    by_cases har : q.arity ≤ 2
    · exact False.elim (hntrim (Or.inl (Or.inl (Or.inr (mem_copyRulesTrim_iff.mpr
        ⟨q, hq, har, rfl⟩)))))
    · exact ⟨0, q, rfl, hq, Nat.lt_of_not_le har⟩
  · exact False.elim (hntrim (Or.inl (Or.inr ⟨p, hp, Or.inl h3⟩)))
  · simp only [copyRules_def, List.mem_map] at h4
    obtain ⟨q, hq, rfl⟩ := h4
    by_cases har : q.arity ≤ 2
    · exact False.elim (hntrim (Or.inl (Or.inr ⟨p, hp, Or.inr (mem_copyRulesTrim_iff.mpr
        ⟨q, hq, har, rfl⟩)⟩)))
    · exact ⟨ucqIndex Δ p.1 p.2, q, rfl, hq, Nat.lt_of_not_le har⟩
  · exact False.elim (hntrim (Or.inr rfl))

private theorem rewPred_id_lt_rewFreshId (T : HornALCHOIQTBox) {sigList : List PredSym}
    {p : PredSym} (hp : p ∈ sigList) : p.id < rewFreshId T sigList := by
  have hle : ∀ ps : List PredSym, p ∈ ps → p.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
    intro ps hmem
    induction ps with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  have := hle sigList hp
  dsimp only [rewFreshId_def]; omega

private theorem hornALCHOIQ_rule_body_no_trimPred (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    let D := hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free
    ∀ r ∈ (compileDomain Δ D).rules, ∀ l ∈ r.body, ¬ trimPred Δ l.atom.pred := by
  intro D r hr l hl ⟨k, p, hpred, hp_mem, hp_ar⟩
  have hlt_rew : ∀ T', p.id < rewFreshId T' Δ.rewPreds :=
    fun T' => rewPred_id_lt_rewFreshId T' hp_mem
  have hp_not_prog : ∀ (T' : HornALCHOIQTBox) (uq : UCQ) (fv : List ℕ),
      p ∉ (hornALCHOIQProgFast T' uq fv Δ.rewPreds).preds := by
    intro T' uq fv hmem
    rcases hornALCHOIQProgFast_preds_sig_arity T' uq fv Δ.rewPreds hmem with h1 | h2
    · exact absurd (hlt_rew T') (by omega)
    · exact absurd h2 (by omega)
  simp only [compileDomain_def, List.mem_append, List.mem_map, domRules_def,
    List.mem_cons, copyRules_def, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((((⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨q, _, rfl⟩) |
      ⟨u, hu, (⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨q, _, rfl⟩⟩) | rfl))
  · simp only [guardRule_def, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, _, rfl⟩
    · have heq := hpred.symm
      rw [Literal.mapPred_def, Atom.mapPred_def] at heq
      by_cases hk : 0 = k
      · subst hk
        have hp_eq := renameRewPred_injective 0 heq.symm
        rw [← hp_eq] at hp_not_prog
        exact hp_not_prog _ _ _ (pred_mem_prog_preds_of_body hr0 hl0)
      · exact renameRewPred_ne_of_ne hk _ _ heq.symm
    · exact rwDomPred_ne_renameRewPred 0 k p hpred
  · simp only [List.mem_singleton] at hl; subst hl
    exact predOrig_ne_renameRewPred k p hpred
  · cases hl
  · simp only [copyRule_def, List.mem_singleton] at hl; subst hl
    dsimp only [EKABDomain.srcPred_def] at hpred
    split_ifs at hpred
    · exact predOrig_ne_renameRewPred k p hpred
    · exact shiftBase_ne_renameRewPred k q p hpred
  · simp only [guardRule_def, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, _, rfl⟩
    · have heq := hpred.symm
      rw [Literal.mapPred_def, Atom.mapPred_def] at heq
      by_cases hk : ucqIndex Δ u.1 u.2 = k
      · subst hk
        have hp_eq := renameRewPred_injective _ heq.symm
        rw [← hp_eq] at hp_not_prog
        exact hp_not_prog _ _ _ (pred_mem_prog_preds_of_body hr0 hl0)
      · exact renameRewPred_ne_of_ne hk _ _ heq.symm
    · exact rwDomPred_ne_renameRewPred _ k p hpred
  · simp only [List.mem_singleton] at hl; subst hl
    exact predOrig_ne_renameRewPred k p hpred
  · cases hl
  · simp only [copyRule_def, List.mem_singleton] at hl; subst hl
    dsimp only [EKABDomain.srcPred_def] at hpred
    split_ifs at hpred
    · exact predOrig_ne_renameRewPred k p hpred
    · exact shiftBase_ne_renameRewPred k q p hpred
  · simp only [List.mem_singleton] at hl; subst hl
    have heq := hpred.symm
    by_cases hk : 0 = k
    · subst hk
      have hinj := renameRewPred_injective 0 heq.symm
      have hbot_sig : botUCQ.OverTBox T := fun cq hcq a ha => by
        simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
        simp only [List.mem_singleton] at ha; subst ha; trivial
      have hbot_free : ∀ cq ∈ botUCQ, ∀ v, Term.var v ∈ cq.terms →
          v ∉ cq.exVars → v ∈ ([] : List ℕ) :=
        fun cq hcq v hv hnex => by
          simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
          simp only [CQ.terms_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_dedup, List.mem_singleton, Term.var.injEq] at hv
          exact absurd (by simp [hv]) hnex
      have hge :=
        hornALCHOIQRewritingFast_ansPred_id T hwf botUCQ [] Δ.rewPreds hbot_sig hbot_free
      have hp_eq : D.rwBot.ansPred = p := hinj
      rw [hornALCHOIQRewritingFast_ansPred T hwf botUCQ [] Δ.rewPreds hbot_sig hbot_free] at hge
      rw [hornALCHOIQ_ekab_domainRewriting_rwBot_ansPred] at hp_eq
      rw [← hp_eq] at hlt_rew
      have hlt' := hlt_rew (T.pruneForUCQs [botUCQ])
      simp only [List.length_nil] at hge
      omega
    · exact renameRewPred_ne_of_ne hk _ _ heq.symm

theorem compileDomainTrim_wellFormed (Δ : EKABDomain) (D : DomainRewriting Δ)
    (hwf_effs : ∀ a ∈ Δ.actions, ∀ e ∈ a.effs,
      (∀ at_ ∈ e.add, at_.pred ∈ Δ.preds) ∧ (∀ at_ ∈ e.del, at_.pred ∈ Δ.preds)) :
    (compileDomainTrim Δ D).WellFormed := by
  have hwf := compileDomain_wellFormed Δ D hwf_effs
  have hsub := compileDomainTrim_rules_subset Δ D
  refine ⟨hwf.1, hwf.2.1, fun r hr => hwf.2.2.1 r (hsub r hr),
    fun r hr => hwf.2.2.2.1 r (hsub r hr),
    fun r hr l hl hpos => hwf.2.2.2.2.1 r (hsub r hr) l hl hpos,
    fun r hr l hl hneg => hwf.2.2.2.2.2 r (hsub r hr) l hl hneg⟩

private theorem consts_subset_of_rules_subset {R₁ R₂ : DatalogProgram}
    (hsub : ∀ r ∈ R₁, r ∈ R₂) : R₁.consts ⊆ R₂.consts := by
  intro c hc
  rw [DatalogProgram.consts_def] at hc ⊢
  induction R₁ with
  | nil => simp at hc
  | cons r tl ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hc
    rcases hc with hr | htl
    · have hr2 : r ∈ R₂ := hsub r List.mem_cons_self
      clear ih hsub tl
      induction R₂ with
      | nil => cases hr2
      | cons r2 tl2 ih2 =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hr2 with rfl | htl2
        · exact Or.inl hr
        · exact Or.inr (ih2 htl2)
    · exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) htl

theorem compileTaskTrim_wellFormed (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    (PDDLTask.mk (compileDomainTrim task.domain D) (task.objs ++ D.allConsts)
      (compileInit (task.objs, task.init)) (compileGoal (task.objs, task.goal))).WellFormed := by
  have hwf_full := compileTask_wellFormed task D hwf
  exact ⟨compileDomainTrim_wellFormed task.domain D (fun a ha e he =>
      ⟨fun at_ hat => ((hwf.2.2.2.2.2.2 a ha).2 e he).2.1 at_ hat |>.1,
       fun at_ hat => ((hwf.2.2.2.2.2.2 a ha).2 e he).2.2 at_ hat |>.1⟩),
    (consts_subset_of_rules_subset (compileDomainTrim_rules_subset task.domain D)).trans
      hwf_full.2.1,
    hwf_full.2.2.1, hwf_full.2.2.2.1, hwf_full.2.2.2.2⟩

private theorem evalStrata_trim_iff_aux (Δ : EKABDomain) (D : DomainRewriting Δ)
    (hbody_ok : ∀ r ∈ (compileDomain Δ D).rules, ∀ l ∈ r.body, ¬ trimPred Δ l.atom.pred)
    (O' : Finset ℕ) (base : Set GroundAtom) (m : ℕ) :
    ∀ a : GroundAtom, ¬ trimPred Δ a.pred →
      (a ∈ (compileDomainTrim Δ D).rules.evalStrata (compileDomainTrim Δ D).stratum O' base m ↔
       a ∈ (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base m) := by
  have hsub := compileDomainTrim_rules_subset Δ D
  have hdiff : ∀ {r}, r ∈ (compileDomain Δ D).rules → r ∉ (compileDomainTrim Δ D).rules →
      trimPred Δ r.head.pred := fun hr hnot => compileDomain_rule_diff_trimPred Δ D hr hnot
  have hstr_eq : (compileDomainTrim Δ D).stratum = (compileDomain Δ D).stratum := rfl
  rw [hstr_eq]
  induction m with
  | zero => intro _ _; exact Iff.rfl
  | succ m ih =>
    set trimM := (compileDomainTrim Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base m
    set fullM := (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base m
    set trimSucc :=
      (compileDomainTrim Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base (m + 1)
    set fullSucc :=
      (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base (m + 1)
    have h1 : trimSucc ⊆ { a | ¬ trimPred Δ a.pred → a ∈ fullSucc } := by
      apply OrderHom.lfp_le
      intro a ha hnt
      rcases ha with hp | ⟨r, hr, hstr, θ, hθO, hbody, rfl⟩
      · exact evalStrata_mono_step _ _ _ _ m ((ih a hnt).mp hp)
      · change _ ∈ OrderHom.lfp (stratumStep (compileDomain Δ D).rules
          (compileDomain Δ D).stratum m O' fullM)
        rw [← OrderHom.map_lfp]
        refine Or.inr ⟨r, hsub r hr, hstr, θ, hθO, fun l hl => ?_, rfl⟩
        have hb := hbody l hl
        have hlnt := hbody_ok r (hsub r hr) l hl
        dsimp only [Literal.holdsAt_def] at hb ⊢
        split_ifs at hb ⊢
        · exact hb hlnt
        · exact fun hm => hb ((ih _ hlnt).mpr hm)
    have h2 : fullSucc ⊆ { a | ¬ trimPred Δ a.pred → a ∈ trimSucc } := by
      apply OrderHom.lfp_le
      intro a ha hnt
      rcases ha with hp | ⟨r, hr, hstr, θ, hθO, hbody, rfl⟩
      · exact evalStrata_mono_step _ _ _ _ m ((ih a hnt).mpr hp)
      · have hr_trim : r ∈ (compileDomainTrim Δ D).rules := by
          by_contra hnot
          exact hnt (hdiff hr hnot)
        change _ ∈ OrderHom.lfp (stratumStep (compileDomainTrim Δ D).rules
          (compileDomain Δ D).stratum m O' trimM)
        rw [← OrderHom.map_lfp]
        refine Or.inr ⟨r, hr_trim, hstr, θ, hθO, fun l hl => ?_, rfl⟩
        have hb := hbody l hl
        have hlnt := hbody_ok r hr l hl
        dsimp only [Literal.holdsAt_def] at hb ⊢
        split_ifs at hb ⊢
        · exact hb hlnt
        · exact fun hm => hb ((ih _ hlnt).mp hm)
    intro a ha
    exact ⟨fun h => h1 h ha, fun h => h2 h ha⟩

private theorem evalStrata_trim_iff (Δ : EKABDomain) (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (hT : Δ.tbox = T.toTBox) (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2)
    (O' : Finset ℕ) (base : Set GroundAtom) (m : ℕ) :
    let D := hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free
    ∀ a : GroundAtom, ¬ trimPred Δ a.pred →
      (a ∈ (compileDomainTrim Δ D).rules.evalStrata (compileDomainTrim Δ D).stratum O' base m ↔
       a ∈ (compileDomain Δ D).rules.evalStrata (compileDomain Δ D).stratum O' base m) :=
  evalStrata_trim_iff_aux Δ (hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free)
    (hornALCHOIQ_rule_body_no_trimPred Δ T hwf hT hucq_sig hucq_free) O' base m

private theorem ansPredOf_no_trimPred (Δ : EKABDomain) (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (hT : Δ.tbox = T.toTBox) (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) (q : UCQ) (fv : List ℕ) :
    let D := hornALCHOIQEKABDomainRewriting Δ T hwf hT hucq_sig hucq_free
    ¬ trimPred Δ (ansPredOf D q fv) := by
  intro D ⟨k, p, hpred, hp_mem, _⟩
  dsimp only [ansPredOf_def] at hpred
  split_ifs at hpred with h
  · have heq := hpred.symm
    by_cases hk : ucqIndex Δ q fv = k
    · subst hk
      have hinj := renameRewPred_injective _ heq
      have hge := hornALCHOIQRewritingFast_ansPred_id T hwf q fv Δ.rewPreds
        (hucq_sig (q, fv) h) (hucq_free (q, fv) h)
      have hp_eq : (D.rwUCQ (q, fv) h).ansPred = p := hinj.symm
      rw [hornALCHOIQRewritingFast_ansPred] at hge
      rw [hornALCHOIQ_ekab_domainRewriting_rwUCQ_ansPred] at hp_eq
      have hlt := rewPred_id_lt_rewFreshId (T.pruneForUCQs [q]) hp_mem
      rw [← hp_eq] at hlt
      dsimp only at hlt
      omega
    · exact renameRewPred_ne_of_ne hk _ _ heq.symm
  · exact predPBot_ne_renameRewPred k p hpred

private theorem evalCW_congr_no_trimPred (Δ : EKABDomain) (O' : Finset ℕ)
    (M₁ M₂ : Set GroundAtom)
    (hagree : ∀ a : GroundAtom, ¬ trimPred Δ a.pred → (a ∈ M₁ ↔ a ∈ M₂))
    (φ : FOFormula) (hφ : ∀ a ∈ φ.atoms, ¬ trimPred Δ a.pred) :
    ∀ θ, φ.evalCW O' M₁ θ ↔ φ.evalCW O' M₂ θ := by
  induction φ with
  | top => intro _; exact Iff.rfl
  | bot => intro _; exact Iff.rfl
  | atom a =>
    intro θ
    simp only [FOFormula.evalCW_eq3]
    exact hagree (a.ground θ) (hφ a (by simp [FOFormula.atoms_eq3]))
  | eq t₁ t₂ => intro _; exact Iff.rfl
  | not ψ ih =>
    intro θ
    simp only [FOFormula.evalCW_eq5]
    exact not_congr (ih hφ θ)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro θ
    simp only [FOFormula.evalCW_eq6]
    exact and_congr (ih₁ (fun a ha => hφ a (List.mem_append_left _ ha)) θ)
      (ih₂ (fun a ha => hφ a (List.mem_append_right _ ha)) θ)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro θ
    simp only [FOFormula.evalCW_eq7]
    exact or_congr (ih₁ (fun a ha => hφ a (List.mem_append_left _ ha)) θ)
      (ih₂ (fun a ha => hφ a (List.mem_append_right _ ha)) θ)
  | ex v ψ ih =>
    intro θ
    simp only [FOFormula.evalCW_eq8]
    exact exists_congr fun o => and_congr Iff.rfl (ih hφ _)
  | all v ψ ih =>
    intro θ
    simp only [FOFormula.evalCW_eq9]
    exact forall₂_congr fun o _ => ih hφ _

private theorem compileECQ_atoms_no_trimPred (Δ : EKABDomain) (ansOf : UCQ → List ℕ → PredSym)
    (hans : ∀ q fv, ¬ trimPred Δ (ansOf q fv)) (φ : ECQ) :
    ∀ a ∈ (compileECQ ansOf φ).atoms, ¬ trimPred Δ a.pred := by
  induction φ with
  | atom a =>
    intro x hx
    simp only [compileECQ_eq1, FOFormula.atoms_eq3, List.mem_singleton] at hx
    subst hx
    rintro ⟨k, p, hpred, -⟩
    exact shiftBase_ne_renameRewPred k a.pred p hpred
  | ucq q fv =>
    intro x hx
    simp only [compileECQ_eq2, FOFormula.atoms_eq3, List.mem_singleton] at hx
    subst hx; exact hans q fv
  | not ψ ih => exact ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro x hx
    simp only [compileECQ_eq4, FOFormula.atoms_eq6, List.mem_append] at hx
    rcases hx with h | h
    · exact ih₁ x h
    · exact ih₂ x h
  | ex v ψ ih =>
    intro x hx
    simp only [compileECQ_eq5, FOFormula.atoms_eq8, FOFormula.atoms_eq6, FOFormula.atoms_eq3,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | h
    · rintro ⟨k, p, hpred, -⟩; exact predOrig_ne_renameRewPred k p hpred
    · exact ih x h

private theorem origGuard_atoms_no_trimPred (Δ : EKABDomain) (vs : List ℕ) :
    ∀ a ∈ (origGuard vs).atoms, ¬ trimPred Δ a.pred := by
  induction vs with
  | nil => intro a ha; simp [origGuard_def, FOFormula.bigAnd_def, FOFormula.atoms_eq1] at ha
  | cons v vs ih =>
    intro a ha
    simp only [origGuard_def, List.map_cons, FOFormula.bigAnd_def, List.foldr_cons,
      FOFormula.atoms_eq6, FOFormula.atoms_eq3, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha
    · rintro ⟨k, p, hpred, -⟩; exact predOrig_ne_renameRewPred k p hpred
    · exact ih a ha

private theorem compileDomainTrim_derivedModel_agree (task : EKABTask) (T : HornALCHOIQTBox)
    (hwfT : T.WellFormed) (hT : task.domain.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ task.domain.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ task.domain.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    let D := hornALCHOIQEKABDomainRewriting task.domain T hwfT hT hucq_sig hucq_free
    let trimTask : PDDLTask := ⟨compileDomainTrim task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    let fullTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    ∀ s a, ¬ trimPred task.domain a.pred →
      (a ∈ trimTask.derivedModel s ↔ a ∈ fullTask.derivedModel s) := by
  intro D trimTask fullTask s a ha
  exact evalStrata_trim_iff task.domain T hwfT hT hucq_sig hucq_free
    (task.objs ++ D.allConsts).toFinset s (compileDomain task.domain D).numStrata a ha

theorem compileDomainTrim_isPlan_iff (task : EKABTask) (T : HornALCHOIQTBox)
    (hwfT : T.WellFormed) (hT : task.domain.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ task.domain.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ task.domain.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) (π : List PDDLGroundStep) :
    let D := hornALCHOIQEKABDomainRewriting task.domain T hwfT hT hucq_sig hucq_free
    let trimTask : PDDLTask := ⟨compileDomainTrim task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    let fullTask : PDDLTask := ⟨compileDomain task.domain D, task.objs ++ D.allConsts,
      compileInit (task.objs, task.init), compileGoal (task.objs, task.goal)⟩
    trimTask.IsPlan π ↔ fullTask.IsPlan π := by
  intro D trimTask fullTask
  have hagree := compileDomainTrim_derivedModel_agree task T hwfT hT hucq_sig hucq_free
  have hans := ansPredOf_no_trimPred task.domain T hwfT hT hucq_sig hucq_free
  have hpre_congr : ∀ act ∈ fullTask.domain.actions, ∀ s θ,
      act.pre.evalCW trimTask.objs.toFinset (trimTask.derivedModel s) θ ↔
      act.pre.evalCW fullTask.objs.toFinset (fullTask.derivedModel s) θ := by
    intro act hact s θ
    apply evalCW_congr_no_trimPred task.domain _ _ _ (hagree s)
    simp only [fullTask, compileDomain_def, List.mem_cons, List.mem_map] at hact
    rcases hact with rfl | ⟨a0, _, rfl⟩
    · intro x hx
      simp only [initAction_def, FOFormula.atoms_eq5, FOFormula.atoms_eq3,
        List.mem_singleton] at hx
      subst hx
      rintro ⟨k, p, hp, -⟩; exact predS_ne_renameRewPred k p hp
    · intro x hx
      simp only [compileAction_def, FOFormula.atoms_eq6, FOFormula.atoms_eq3, FOFormula.atoms_eq5,
        List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | h1 | rfl | h2
      · rintro ⟨k, p, hp, -⟩; exact predS_ne_renameRewPred k p hp
      · exact origGuard_atoms_no_trimPred _ _ x h1
      · rintro ⟨k, p, hp, -⟩; exact predPBot_ne_renameRewPred k p hp
      · exact compileECQ_atoms_no_trimPred _ _ hans _ x h2
  have heff_congr : ∀ act ∈ fullTask.domain.actions, ∀ e ∈ act.effs, ∀ s θ,
      e.cond.evalCW trimTask.objs.toFinset (trimTask.derivedModel s) θ ↔
      e.cond.evalCW fullTask.objs.toFinset (fullTask.derivedModel s) θ := by
    intro act hact e he s θ
    apply evalCW_congr_no_trimPred task.domain _ _ _ (hagree s)
    simp only [fullTask, compileDomain_def, List.mem_cons, List.mem_map] at hact
    rcases hact with rfl | ⟨a0, _, rfl⟩
    · simp only [initAction_def, List.mem_singleton] at he; subst he
      intro x hx; simp [FOFormula.atoms_eq1] at hx
    · simp only [compileAction_def, List.mem_map] at he
      obtain ⟨e0, _, rfl⟩ := he
      intro x hx
      simp only [compileEffect_def, FOFormula.atoms_eq6, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact origGuard_atoms_no_trimPred _ _ x h1
      · exact compileECQ_atoms_no_trimPred _ _ hans _ x h2
  have happ : ∀ s g, trimTask.Applicable s g ↔ fullTask.Applicable s g := by
    intro s g
    simp only [PDDLTask.Applicable_def]
    change (g.action ∈ fullTask.domain.actions ∧ _) ↔ (g.action ∈ fullTask.domain.actions ∧ _)
    constructor
    · rintro ⟨ha, hl, ho, hp⟩
      exact ⟨ha, hl, ho, (hpre_congr g.action ha s _).mp hp⟩
    · rintro ⟨ha, hl, ho, hp⟩
      exact ⟨ha, hl, ho, (hpre_congr g.action ha s _).mpr hp⟩
  have happly : ∀ s g, g.action ∈ fullTask.domain.actions →
      trimTask.apply s g = fullTask.apply s g := by
    intro s g ha
    have heff : ∀ e σ, trimTask.EffectFires s g e σ ↔ fullTask.EffectFires s g e σ := by
      intro e σ
      simp only [PDDLTask.EffectFires_def]
      constructor
      · rintro ⟨he, hv1, hv2, hc⟩
        exact ⟨he, hv1, hv2, (heff_congr g.action ha e he s σ).mp hc⟩
      · rintro ⟨he, hv1, hv2, hc⟩
        exact ⟨he, hv1, hv2, (heff_congr g.action ha e he s σ).mpr hc⟩
    ext α
    simp only [PDDLTask.apply_def, Set.mem_ofPred, heff]
  have hexec : ∀ s s', trimTask.Executes s π s' ↔ fullTask.Executes s π s' := by
    induction π with
    | nil => intro s s'; simp [PDDLTask.Executes_eq1]
    | cons g rest ih =>
      intro s s'
      simp only [PDDLTask.Executes_eq2, happ]
      constructor
      · rintro ⟨hg, hrest⟩
        rw [happly s g hg.1] at hrest
        exact ⟨hg, (ih _ _).mp hrest⟩
      · rintro ⟨hg, hrest⟩
        rw [← happly s g hg.1] at hrest
        exact ⟨hg, (ih _ _).mpr hrest⟩
  have hgoal : ∀ s', trimTask.goal.evalCW trimTask.objs.toFinset (trimTask.derivedModel s')
      (fun _ => 0) ↔
      fullTask.goal.evalCW fullTask.objs.toFinset (fullTask.derivedModel s') (fun _ => 0) := by
    intro s'
    apply evalCW_congr_no_trimPred task.domain _ _ _ (hagree s')
    intro x hx
    simp only [trimTask, compileGoal_def, FOFormula.atoms_eq6, FOFormula.atoms_eq3,
      FOFormula.atoms_eq5, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rintro ⟨k, p, hp, -⟩; exact predS_ne_renameRewPred k p hp
    · rintro ⟨k, p, hp, -⟩; exact predPBot_ne_renameRewPred k p hp
    · rintro ⟨k, p, hp, -⟩; exact shiftBase_ne_renameRewPred k _ p hp
  simp only [PDDLTask.IsPlan_def]
  exact exists_congr fun s' => and_congr (hexec _ s') (hgoal s')

theorem compileTaskTrim_norm_arities (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    let t : PDDLTask := ⟨compileDomainTrim task.domain D, task.objs ++ D.allConsts,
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
    simp only [t, compileDomainTrim, compileDomain_def, List.mem_cons, List.mem_map] at hact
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
    · exact ⟨List.mem_append_left _
        (by dsimp [t]; simp [compileDomainTrim, compileDomain_def]), rfl⟩
    · exact ⟨List.mem_append_right _ (by dsimp [t]; simp [compileDomainTrim, compileDomain_def]),
        rfl⟩
    · refine ⟨List.mem_append_left _ ?_, ?_⟩
      · dsimp [t]
        simp only [compileDomainTrim, compileDomain_def, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨task.goal.pred, hwf.2.2.2.1, rfl⟩)
      · simp [GroundAtom.toAtom_def, GroundAtom.mapPred_def, shiftBase_def, hwf.2.2.2.2.1]

end Papers.arxiv_2203_09361
