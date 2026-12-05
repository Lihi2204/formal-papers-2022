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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingDef
public import Papers.arxiv_2203_09361.HornALCHOIQRewritingDefAPI

/-!
# Bit-Vector Datalog¬ Rewriting for Horn-ALCHOIQ: Freshness, Stratification & Safety

Proves freshness (`hornALCHOIQProg_disj`), 5-stratum stratification (`hornALCHOIQStrat`),
safety (`hornALCHOIQProg_isSafe`), and constant inclusion (`hornALCHOIQProg_consts_superset`)
for `hornALCHOIQProg`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Freshness, Stratification, Safety, and Constants Inclusion -/

private theorem mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => ⟨hd, Or.inl rfl, h1⟩)
      (fun ⟨a, ha, h2⟩ => ⟨a, Or.inr ha, h2⟩),
      fun ⟨a, ha, hx⟩ => ha.elim (fun heq => Or.inl (heq ▸ hx))
        (fun htl => Or.inr ⟨a, htl, hx⟩)⟩

private theorem mem_foldr_insert_iff {α β : Type*} [DecidableEq β] (f : α → β)
    (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => insert (f a) acc) (∅ : Finset β) ↔ ∃ a ∈ l, f a = x := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_insert, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => ⟨hd, Or.inl rfl, h1.symm⟩)
      (fun ⟨a, ha, h2⟩ => ⟨a, Or.inr ha, h2⟩),
      fun ⟨a, ha, hx⟩ => ha.elim (fun heq => Or.inl (heq ▸ hx.symm))
        (fun htl => Or.inr ⟨a, htl, hx⟩)⟩

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem mem_vBlock_iff {base len : ℕ} {t : Term} :
    t ∈ vBlock base len ↔ ∃ i < len, t = Term.var (base + i) := by
  simp only [vBlock_def, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

private theorem vBlock_length (base len : ℕ) : (vBlock base len).length = len := by
  simp [vBlock_def]

private theorem mem_vars_of_mem_args {a : Atom} {v : ℕ} (h : Term.var v ∈ a.args) :
    v ∈ a.vars :=
  (Atom.mem_vars_iff a v).mpr h

private theorem isSafe_of_mem_pos {r : DatalogRule}
    (hhead : ∀ v ∈ r.head.vars, ∃ l ∈ r.body, l.pos = true ∧ v ∈ l.atom.vars)
    (hneg : ∀ l ∈ r.body, l.pos = false → ∀ v ∈ l.atom.vars,
      ∃ l' ∈ r.body, l'.pos = true ∧ v ∈ l'.atom.vars) :
    r.IsSafe := by
  intro v hv
  rw [DatalogRule.mem_posBodyVars_iff]
  dsimp only [DatalogRule.vars_def] at hv
  rcases Finset.mem_union.mp hv with hvh | hvb
  · exact hhead v hvh
  · rw [mem_foldr_union_iff] at hvb
    obtain ⟨l, hl, hvl⟩ := hvb
    cases hpos : l.pos
    · exact hneg l hl hpos v hvl
    · exact ⟨l, hl, hpos, hvl⟩

private theorem var_not_mem_replicate_const {n c v : ℕ} :
    Term.var v ∉ List.replicate n (Term.const c) := by
  intro h; rw [List.mem_replicate] at h; cases h.2

private theorem var_not_mem_cList {cs : List ℕ} {v : ℕ} :
    Term.var v ∉ cList cs := by
  intro h; simp [cList_def] at h

private theorem var_mem_set_imp {ts : List Term} {idx c v : ℕ}
    (h : Term.var v ∈ ts.set idx (.const c)) : Term.var v ∈ ts := by
  induction ts generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with h | h
      · cases h
      · exact List.mem_cons_of_mem _ h
    | succ n =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem var_mem_indVec_imp {t : Term} {m v : ℕ}
    (h : Term.var v ∈ indVec t m) : Term.var v = t := by
  simp only [indVec_def, List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with h | h | h
  · cases h
  · exact h
  · exact absurd h var_not_mem_replicate_const

private theorem var_mem_coNamedVec_imp {u : List Term} {k v : ℕ}
    (h : Term.var v ∈ coNamedVec u k) : Term.var v ∈ u := by
  simp only [coNamedVec_def, List.mem_append, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with h | (h | h) | h
  · cases h
  · exact h
  · exact absurd h var_not_mem_replicate_const
  · cases h

private theorem var_mem_coAnonVec_imp {x r : List Term} {c : Term} {v : ℕ}
    (h : Term.var v ∈ coAnonVec x r c) :
    Term.var v ∈ x ∨ Term.var v ∈ r ∨ Term.var v = c := by
  simp only [coAnonVec_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((h | h | h) | h) | h) | h
  · cases h
  · cases h
  · cases h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem var_mem_matchAllVars_iff {E L v : ℕ} :
    Term.var v ∈ matchAllVars E L ↔ v < L * E := by
  simp only [matchAllVars_def, mem_vBlock_iff, Nat.zero_add, Term.var.injEq]
  exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hv => ⟨v, hv, rfl⟩⟩

private theorem var_mem_matchSlot_imp {E L : ℕ} (i : Fin L) {v : ℕ}
    (h : Term.var v ∈ matchSlot E i.val) : Term.var v ∈ matchAllVars E L := by
  dsimp only [matchSlot_def] at h
  rw [mem_vBlock_iff] at h
  obtain ⟨j, hj, heq⟩ := h
  cases heq
  rw [var_mem_matchAllVars_iff]
  have hi : i.val + 1 ≤ L := i.isLt
  have hmul : (i.val + 1) * E ≤ L * E := Nat.mul_le_mul_right E hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem var_mem_maxLits_iff {freshId : ℕ} {a b c : List Term} {v : ℕ}
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    (Term.var v ∈ c) →
    ∃ l ∈ maxLits freshId a b c, l.pos = true ∧ v ∈ l.atom.vars := by
  intro hv
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hv
  have ha : idx < a.length := by omega
  have hb : idx < b.length := by omega
  have hzip : idx < ((a.zip b).zip c).length := by simp [ha, hb, hidx_lt]
  refine ⟨posLit (pMax freshId) [a[idx], b[idx], c[idx]], ?_, rfl, ?_⟩
  · dsimp only [maxLits_def]
    refine List.mem_map.mpr ⟨((a[idx], b[idx]), c[idx]), ?_, rfl⟩
    have hmem := List.getElem_mem hzip
    simpa [List.getElem_zip] using hmem
  · exact mem_vars_of_mem_args (by simp [posLit_def, hidx_eq])

private theorem var_mem_bitGuards_iff {freshId : ℕ} {ts : List Term} {v : ℕ}
    (hv : Term.var v ∈ ts) :
    ∃ l ∈ bitGuards freshId ts, l.pos = true ∧ v ∈ l.atom.vars := by
  refine ⟨posLit (pBit freshId) [.var v], List.mem_map.mpr ⟨.var v, hv, rfl⟩, rfl, ?_⟩
  exact mem_vars_of_mem_args List.mem_cons_self

/-- Every rule in `hornALCHOIQProg` has head predicate with `id ≥ rewFreshId T sigList`. -/
theorem hornALCHOIQProg_head_ge (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) {r : DatalogRule}
    (hr : r ∈ hornALCHOIQProg T uq freeVars sigList) :
    rewFreshId T sigList ≤ r.head.pred.id := by
  set f := rewFreshId T sigList
  simp only [hornALCHOIQProg_def, List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h1
    rcases h1 with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨_, _, rfl⟩)) <;> exact rewPred_id_ge ..
  · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨_, _, rfl | rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩ <;> exact rewPred_id_ge ..
  · simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h3
    rcases h3 with ((((((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      (rfl | rfl)) | ⟨_, _, _, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl⟩) | (rfl | rfl)) <;> exact rewPred_id_ge ..
  · simp only [satAxiomRules_def, List.mem_flatMap] at h4
    obtain ⟨ax, _, hax⟩ := h4
    cases ax with
    | conj lhs hd =>
      cases hd with
      | none => simp only [List.mem_singleton] at hax; subst hax; exact rewPred_id_ge ..
      | some d =>
        cases hci : T.cIdx d <;> simp only [hci, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; exact rewPred_id_ge ..
    | exR c r' d =>
      cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_singleton] at hax
      subst hax; exact rewPred_id_ge ..
    | exL r' c d =>
      cases h1 : T.rIdx r' <;> cases h2 : T.cIdx c <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at hax
      rcases hax with rfl | rfl <;> exact rewPred_id_ge ..
    | func c r' d =>
      cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_append, List.mem_cons, List.mem_map,
          or_false] at hax
      rcases hax with (((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        ⟨_, _, rfl⟩ <;> exact rewPred_id_ge ..
    | nomR c a =>
      cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
      subst hax; exact rewPred_id_ge ..
    | roleSub _ _ => cases hax
    | nomL a c =>
      cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
      subst hax; exact rewPred_id_ge ..
  · simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h5
    rcases h5 with (((((⟨_, _, (rfl | rfl | rfl) | ⟨_, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
      ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) <;>
      exact rewPred_id_ge ..
  · simp only [List.mem_flatMap] at h6
    obtain ⟨qIdx, _, hcq⟩ := h6
    simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hcq
    rcases hcq with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, rfl⟩
    · exact rewPred_id_ge ..
    · cases a with
      | top _ | bot _ | concept _ _ => cases ha
      | role r' t₁ t₂ =>
        cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
        cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
        cases hjr : T.rIdx r' <;>
          simp only [hi1, hi2, hjr, List.not_mem_nil, List.mem_cons, or_false] at ha
        rcases ha with rfl | rfl <;> exact rewPred_id_ge ..
    all_goals exact rewPred_id_ge ..
  · simp only [ansRules_def, List.mem_cons, List.mem_map] at h7
    rcases h7 with rfl | ⟨_, _, rfl⟩ <;> exact rewPred_id_ge ..

/-- Every predicate in `sigList` is strictly below `rewFreshId T sigList`, hence disjoint from
`headPreds` and `pAns`. -/
theorem hornALCHOIQProg_disj (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    ∀ p ∈ sigList.toFinset,
      p ∉ (hornALCHOIQProg T uq freeVars sigList).headPreds ∧
      p ≠ pAns (rewFreshId T sigList) freeVars.length := by
  intro p hp
  have hpmem : p ∈ sigList := List.mem_toFinset.mp hp
  have hlt : p.id < rewFreshId T sigList := by
    have hle : p.id ≤ sigList.foldr (fun q acc => max q.id acc) 0 := by
      clear hp
      induction sigList with
      | nil => cases hpmem
      | cons hd tl ih =>
        rcases List.mem_cons.mp hpmem with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    dsimp only [rewFreshId_def]; omega
  constructor
  · intro hin
    dsimp only [DatalogProgram.headPreds_def] at hin
    rw [mem_foldr_insert_iff] at hin
    obtain ⟨r, hr, hpeq⟩ := hin
    have hge := hornALCHOIQProg_head_ge T uq freeVars sigList hr
    rw [hpeq] at hge; omega
  · intro heq
    have hge := rewPred_id_ge (rewFreshId T sigList) 21 0 freeVars.length
    change rewFreshId T sigList ≤ (pAns (rewFreshId T sigList) freeVars.length).id at hge
    rw [← heq] at hge; omega

/-- Stratification of `hornALCHOIQProg` in 5 strata (`0..4`). -/
@[expose]
def hornALCHOIQStrat (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) : Stratification (hornALCHOIQProg T uq freeVars sigList) where
  numStrata := 5
  stratum := hornALCHOIQStratumFun (rewFreshId T sigList)
  head_lt := fun r _ => hornALCHOIQStratumFun_lt _ r.head.pred
  pos_le := by
    intro r hr l hl hpos
    simp only [hornALCHOIQProg_def, List.mem_append] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
    · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at h1
      rcases h1 with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
        (rfl | ⟨_, _, rfl⟩))
      all_goals try cases hl
      · simp only [bitGuards_def, List.mem_map] at hl
        obtain ⟨_, _, rfl⟩ := hl
        simp [pAnonLe_def, pBit_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
      · simp only [List.mem_append, bitGuards_def, List.mem_map] at hl
        rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
          simp [pAnonLe_def, pBit_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with ⟨_, _, rfl | rfl⟩ | ⟨p, hp, _, _, rfl | rfl⟩
      · cases hl
      · cases hl
      · simp only [List.mem_singleton] at hl; subst hl
        have hlt : p.id < rewFreshId T sigList := by
          have hle : p.id ≤ sigList.foldr (fun q acc => max q.id acc) 0 := by
            induction sigList with
            | nil => cases hp
            | cons hd tl ih =>
              rcases List.mem_cons.mp hp with rfl | htl
              · exact le_max_left _ _
              · exact (ih htl).trans (le_max_right _ _)
          dsimp only [rewFreshId_def]; omega
        simp [pActive_def, posLit_def, hornALCHOIQStratumFun_def, hlt, catStratum_def]
      · simp only [List.mem_singleton] at hl; subst hl
        have hlt : p.id < rewFreshId T sigList := by
          have hle : p.id ≤ sigList.foldr (fun q acc => max q.id acc) 0 := by
            induction sigList with
            | nil => cases hp
            | cons hd tl ih =>
              rcases List.mem_cons.mp hp with rfl | htl
              · exact le_max_left _ _
              · exact (ih htl).trans (le_max_right _ _)
          dsimp only [rewFreshId_def]; omega
        simp [pNamed_def, posLit_def, hornALCHOIQStratumFun_def, hlt, catStratum_def]
    · simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      have hconcept_lt : ∀ ic : Fin T.concepts.length,
          (conceptPred (T.concepts.get ic)).id < rewFreshId T sigList := by
        intro ic
        have hle := le_foldr_max (List.get_mem T.concepts ic)
        simp only [conceptPred_def, rewFreshId_def]; omega
      have hrole_lt : ∀ jr : Fin T.roles.length,
          (rolePred (T.roles.get jr)).id < rewFreshId T sigList := by
        intro jr
        have hle := le_foldr_max (List.get_mem T.roles jr)
        simp only [rolePred_def, rewFreshId_def]; omega
      rcases h3 with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        (rfl | rfl)) | ⟨_, _, _, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        ⟨_, _, rfl⟩) | (rfl | rfl))
      · simp only [List.mem_singleton] at hl; subst hl
        have hlt := hconcept_lt ic; simp only [List.get_eq_getElem] at hlt
        simp only [pConcept_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
        simp [hornALCHOIQStratumFun_def, hlt]
      · simp only [List.mem_singleton] at hl; subst hl
        have hlt := hrole_lt jr; simp only [List.get_eq_getElem] at hlt
        simp only [pRole_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
        simp [hornALCHOIQStratumFun_def, hlt]
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;>
          simp [pConcept_def, pRole_def, pRoles_def, pNamed_def, pActive_def, pEq_def, posLit_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]
    · simp only [satAxiomRules_def, List.mem_flatMap] at h4
      obtain ⟨ax, _, hax⟩ := h4
      cases ax with
      | conj lhs hd =>
        cases hd with
        | none =>
          simp only [List.mem_singleton] at hax; subst hax
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;>
            simp [pBot_def, pActive_def, pConcept_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
        | some d =>
          cases hci : T.cIdx d <;> simp only [hci, List.not_mem_nil, List.mem_singleton] at hax
          subst hax
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;>
            simp [pActive_def, pConcept_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
      | exR c r' d =>
        cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; simp only [List.mem_singleton] at hl; subst hl
        simp [pRoles_def, pConcept_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
      | exL r' c d =>
        cases h1 : T.rIdx r' <;> cases h2 : T.cIdx c <;> cases h3 : T.cIdx d <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at hax
        rcases hax with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
            simp [pConcept_def, pRole_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
            simp [pRoles_def, pConcept_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
      | func c r' d =>
        cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_append, List.mem_cons, List.mem_map,
            or_false] at hax
        rcases hax with (((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pEq_def, pConcept_def, pRole_def, pNamed_def, posLit_def,
              hornALCHOIQStratumFun_rewPred, catStratum_def]
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with ((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
            simp [pRoles_def, pConcept_def, pMax_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;>
            simp [pRoles_def, pConcept_def, pMax_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;>
            simp [pNamed_def, pConcept_def, pRole_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pEq_def, pRoles_def, pConcept_def, pRole_def, pNamed_def, posLit_def,
              hornALCHOIQStratumFun_rewPred, catStratum_def]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;>
            simp [pConcept_def, pRoles_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pRole_def, pConcept_def, pRoles_def, pNamed_def, posLit_def,
              hornALCHOIQStratumFun_rewPred, catStratum_def]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pConcept_def, pRoles_def, pRole_def, pNamed_def, posLit_def,
              hornALCHOIQStratumFun_rewPred, catStratum_def]
      | nomR c a =>
        cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; simp only [List.mem_singleton] at hl; subst hl
        simp [pEq_def, pConcept_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
      | roleSub _ _ => cases hax
      | nomL a c =>
        cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; cases hl
    · simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at h5
      rcases h5 with (((((⟨_, _, (rfl | rfl | rfl) | ⟨_, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
        ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl))
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;>
          simp [pRoleTr_def, pCOActive_def, pConceptCO_def, pRoleCO_def, pCOEq_def, pNamed_def,
            pRole_def, pRoles_def,
            pAnonLe_def, pNextCol_def, pConcept_def, pEq_def, posLit_def, negLit_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]
    · simp only [List.mem_flatMap] at h6
      obtain ⟨qIdx, _, hcq⟩ := h6
      simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.not_mem_nil, or_false] at hcq
      rcases hcq with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩) |
        ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, _, _, rfl⟩
      · simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
        rcases hl with ⟨_, _, rfl⟩ | ⟨a, _, ha⟩
        · simp [pMatch_def, pCOActive_def, posLit_def, hornALCHOIQStratumFun_rewPred,
            catStratum_def]
        · cases a with
          | top _ => cases ha
          | bot _ =>
            simp only [Option.some.injEq] at ha; subst ha
            simp [pMatch_def, pBot_def, posLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
          | concept c t =>
            cases hi : (uq.get qIdx).terms.finIdxOf? t <;> cases hc : T.cIdx c <;>
              simp only [hi, hc, Option.some.injEq, reduceCtorEq] at ha
            subst ha
            simp [pMatch_def, pConceptCO_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
          | role r' t₁ t₂ =>
            cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
            cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
            cases hjr : T.rIdx r' <;>
              simp only [hi1, hi2, hjr, Option.some.injEq, reduceCtorEq] at ha
            subst ha
            simp [pMatch_def, pRoleCO_def, posLit_def, hornALCHOIQStratumFun_rewPred,
              catStratum_def]
      · cases a with
        | top _ | bot _ | concept _ _ => cases ha
        | role r' t₁ t₂ =>
          cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
          cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
          cases hjr : T.rIdx r' <;>
            simp only [hi1, hi2, hjr, List.not_mem_nil, List.mem_cons, or_false] at ha
          rcases ha with rfl | rfl <;>
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;>
              simp [pFiltEdge_def, pMatch_def, pRoleTr_def, posLit_def, negLit_def,
                hornALCHOIQStratumFun_rewPred, catStratum_def]
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;>
          simp [pFiltEq_def, pFiltEdge_def, pFiltReach_def, pFiltBad_def, pMatch_def, pCOEq_def,
            posLit_def, negLit_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]
    · simp only [ansRules_def, List.mem_cons, List.mem_map] at h7
      rcases h7 with rfl | ⟨_, _, rfl⟩
      · simp only [List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | ⟨_, _, rfl⟩ <;>
          simp [pAns_def, pBot_def, pNamed_def, posLit_def, hornALCHOIQStratumFun_rewPred,
            catStratum_def]
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
        rcases hl with (rfl | rfl) | ⟨_, _, rfl⟩ <;>
          simp [pAns_def, pMatch_def, pFiltBad_def, pNamed_def, posLit_def, negLit_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]
  neg_lt := by
    intro r hr l hl hneg
    simp only [hornALCHOIQProg_def, List.mem_append] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
    · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at h1
      rcases h1 with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
        (rfl | ⟨_, _, rfl⟩))
      all_goals try cases hl
      · simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; cases hneg
      · simp only [List.mem_append, bitGuards_def, List.mem_map] at hl
        rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hneg
    · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with ⟨_, _, rfl | rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩
      · cases hl
      · cases hl
      · simp only [List.mem_singleton] at hl; subst hl; cases hneg
      · simp only [List.mem_singleton] at hl; subst hl; cases hneg
    · simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with ((((((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        (rfl | rfl)) | ⟨_, _, _, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        ⟨_, _, rfl⟩) | (rfl | rfl))
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hneg
    · simp only [satAxiomRules_def, List.mem_flatMap] at h4
      obtain ⟨ax, _, hax⟩ := h4
      cases ax with
      | conj lhs hd =>
        cases hd with
        | none =>
          simp only [List.mem_singleton] at hax; subst hax
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;> cases hneg
        | some d =>
          cases hci : T.cIdx d <;> simp only [hci, List.not_mem_nil, List.mem_singleton] at hax
          subst hax
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;> cases hneg
      | exR c r' d =>
        cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; simp only [List.mem_singleton] at hl; subst hl; cases hneg
      | exL r' c d =>
        cases h1 : T.rIdx r' <;> cases h2 : T.cIdx c <;> cases h3 : T.cIdx d <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at hax
        rcases hax with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> cases hneg
      | func c r' d =>
        cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_append, List.mem_cons, List.mem_map,
            or_false] at hax
        rcases hax with (((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hneg
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with ((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hneg
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> cases hneg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> cases hneg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hneg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases hneg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hneg
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hneg
      | nomR c a =>
        cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; simp only [List.mem_singleton] at hl; subst hl; cases hneg
      | roleSub _ _ => cases hax
      | nomL a c =>
        cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; cases hl
    · simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at h5
      rcases h5 with (((((⟨_, _, (rfl | rfl | rfl) | ⟨_, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
        ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl))
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;>
          first
          | (cases hneg; done)
          | simp [pRoleTr_def, pNamed_def, pAnonLe_def, negLit_def, hornALCHOIQStratumFun_rewPred,
            catStratum_def]
    · simp only [List.mem_flatMap] at h6
      obtain ⟨qIdx, _, hcq⟩ := h6
      simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.not_mem_nil, or_false] at hcq
      rcases hcq with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩) |
        ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, _, _, rfl⟩
      · simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
        rcases hl with ⟨_, _, rfl⟩ | ⟨a, _, ha⟩
        · cases hneg
        · cases a with
          | top _ => cases ha
          | bot _ => simp only [Option.some.injEq] at ha; subst ha; cases hneg
          | concept c t =>
            cases hi : (uq.get qIdx).terms.finIdxOf? t <;> cases hc : T.cIdx c <;>
              simp only [hi, hc, Option.some.injEq, reduceCtorEq] at ha
            subst ha; cases hneg
          | role r' t₁ t₂ =>
            cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
            cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
            cases hjr : T.rIdx r' <;>
              simp only [hi1, hi2, hjr, Option.some.injEq, reduceCtorEq] at ha
            subst ha; cases hneg
      · cases a with
        | top _ | bot _ | concept _ _ => cases ha
        | role r' t₁ t₂ =>
          cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
          cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
          cases hjr : T.rIdx r' <;>
            simp only [hi1, hi2, hjr, List.not_mem_nil, List.mem_cons, or_false] at ha
          rcases ha with rfl | rfl <;>
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;>
              first
              | (cases hneg; done)
              | simp [pFiltEdge_def, pRoleTr_def, negLit_def, hornALCHOIQStratumFun_rewPred,
                catStratum_def]
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;>
          first
          | (cases hneg; done)
          | simp [pFiltBad_def, pCOEq_def, pFiltEq_def, negLit_def, hornALCHOIQStratumFun_rewPred,
            catStratum_def]
    · simp only [ansRules_def, List.mem_cons, List.mem_map] at h7
      rcases h7 with rfl | ⟨_, _, rfl⟩
      · simp only [List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | ⟨_, _, rfl⟩ <;> cases hneg
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
        rcases hl with (rfl | rfl) | ⟨_, _, rfl⟩ <;>
          first
          | (cases hneg; done)
          | simp [pAns_def, pFiltBad_def, negLit_def, hornALCHOIQStratumFun_rewPred, catStratum_def]

/-- Every rule in `hornALCHOIQProg` is safe (range-restricted). -/
theorem hornALCHOIQProg_isSafe (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    (hornALCHOIQProg T uq freeVars sigList).IsSafe := by
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  set E := coAr m k
  intro r hr
  simp only [hornALCHOIQProg_def, List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h1
    rcases h1 with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨pos, _, rfl⟩))
    all_goals try
      (apply isSafe_of_mem_pos
       · intro v hv; rw [Atom.mem_vars_iff] at hv
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
         rcases hv with h | h | h <;> cases h
       · intro _ hl; cases hl)
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with hv | hv <;> exact var_mem_bitGuards_iff hv
      · intro l hl hn; simp only [bitGuards_def, List.mem_map] at hl
        obtain ⟨_, _, rfl⟩ := hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with ((hv | hv) | hv) | ((hv | hv) | hv)
        · obtain ⟨l, hl, hp, hvl⟩ := var_mem_bitGuards_iff hv
          exact ⟨l, List.mem_append_left _ (List.mem_append_left _ hl), hp, hvl⟩
        · cases hv
        · obtain ⟨l, hl, hp, hvl⟩ := var_mem_bitGuards_iff hv
          exact ⟨l, List.mem_append_left _ (List.mem_append_right _ hl), hp, hvl⟩
        · obtain ⟨l, hl, hp, hvl⟩ := var_mem_bitGuards_iff hv
          exact ⟨l, List.mem_append_left _ (List.mem_append_left _ hl), hp, hvl⟩
        · cases hv
        · obtain ⟨l, hl, hp, hvl⟩ := var_mem_bitGuards_iff hv
          exact ⟨l, List.mem_append_right _ hl, hp, hvl⟩
      · intro l hl hn
        simp only [bitGuards_def, List.mem_append, List.mem_map] at hl
        rcases hl with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hn
  · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨c, _, rfl | rfl⟩ | ⟨p, _, pos, hpos, rfl | rfl⟩
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv; cases var_mem_indVec_imp hv
      · intro _ hl; cases hl
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv; cases var_mem_indVec_imp hv
      · intro _ hl; cases hl
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        have heq := var_mem_indVec_imp hv; cases heq
        refine ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args ?_⟩
        dsimp only [posLit_def]; rw [mem_vBlock_iff]
        exact ⟨pos, List.mem_range.mp hpos, by simp⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        have heq := var_mem_indVec_imp hv; cases heq
        refine ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args ?_⟩
        dsimp only [posLit_def]; rw [mem_vBlock_iff]
        exact ⟨pos, List.mem_range.mp hpos, by simp⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
  · simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h3
    rcases h3 with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) |
      (rfl | rfl)) | ⟨jr, _, ic, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨ic, _, rfl⟩) | ⟨jr, _, rfl⟩) |
      ⟨jr, _, rfl⟩) | (rfl | rfl))
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        have heq := var_mem_indVec_imp hv; cases heq
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args List.mem_cons_self⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · have heq := var_mem_indVec_imp h; cases heq
          exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args List.mem_cons_self⟩
        · have heq := var_mem_indVec_imp h; cases heq
          exact ⟨_, List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (by
          dsimp only [posLit_def]; simp only [List.mem_append] at hv ⊢
          rcases hv with h | h <;> simp [h])⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_append] at hv
        rcases hv with (h | h) | h
        · exact absurd h var_not_mem_cList
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_left _ h)⟩
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_append] at hv
        refine ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args ?_⟩
        rcases hv with (h | h) | h
        · simp only [invRoleVars_def, List.mem_map, List.mem_finRange, true_and] at h
          obtain ⟨j, hj⟩ := h; cases hj
          apply List.mem_append_left; apply List.mem_append_left
          rw [mem_vBlock_iff]; exact ⟨(T.invFin j).val, (T.invFin j).isLt, rfl⟩
        · exact List.mem_append_right _ h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
          mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (by
          dsimp only [posLit_def]; simp only [List.mem_append] at hv ⊢; exact hv.symm)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_left _ h)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
          mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ h)⟩
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_left _ h)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_append] at hv
        rcases hv with (h | h) | h
        · exact ⟨_, List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_left _ h))⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ h)⟩
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_append] at hv
        rcases hv with (h | h) | h
        · exact ⟨_, List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_left _ h))⟩
        · exact ⟨_, List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_right _ h))⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
  · simp only [satAxiomRules_def, List.mem_flatMap] at h4
    obtain ⟨ax, _, hax⟩ := h4
    cases ax with
    | conj lhs hd =>
      cases hd with
      | none =>
        simp only [List.mem_singleton] at hax; subst hax
        apply isSafe_of_mem_pos
        · intro v hv; simp [Atom.vars_def] at hv
        · intro l hl hn
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;> cases hn
      | some d =>
        cases hci : T.cIdx d <;> simp only [hci, List.not_mem_nil, List.mem_singleton] at hax
        subst hax
        apply isSafe_of_mem_pos
        · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
        · intro l hl hn
          simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;> cases hn
    | exR c r' d =>
      cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_singleton] at hax
      subst hax
      apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [anonVec_def, List.mem_append, List.cons_append, List.nil_append,
          List.mem_cons] at hv
        rcases hv with (h | h) | (h | h | h)
        · exact absurd h var_not_mem_cList
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args h⟩
        · cases h
        · cases h
        · exact absurd h var_not_mem_cList
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    | exL r' c d =>
      cases h1 : T.rIdx r' <;> cases h2 : T.cIdx c <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at hax
      rcases hax with rfl | rfl
      · apply isSafe_of_mem_pos
        · intro v hv; rw [Atom.mem_vars_iff] at hv
          exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_left _ hv)⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv; rw [Atom.mem_vars_iff] at hv
          refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, mem_vars_of_mem_args ?_⟩
          dsimp only [posLit_def]
          simp only [anonVec_def, List.mem_append, List.cons_append, List.nil_append,
            List.mem_cons] at hv ⊢
          rcases hv with (h | h) | (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · cases h
          · cases h
          · exact Or.inr (Or.inr (Or.inr (var_mem_set_imp h)))
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> cases hn
    | func c r' d =>
      cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_append, List.mem_cons, List.mem_map,
          or_false] at hax
      rcases hax with (((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        ⟨_, _, rfl⟩
      · apply isSafe_of_mem_pos
        · intro v hv; rw [Atom.mem_vars_iff] at hv
          rcases List.mem_append.mp hv with h | h
          · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args h⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl,
              mem_vars_of_mem_args h⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv; rw [Atom.mem_vars_iff] at hv
          simp only [anonVec_def, List.mem_append, List.cons_append, List.nil_append,
            List.mem_cons] at hv
          rcases hv with (h | h) | (h | h | h)
          · obtain ⟨l, hl, hp, hvl⟩ := var_mem_maxLits_iff
              (a := (vBlock N k).set _ (.const 1)) (b := (vBlock (N + k + m) k).set _ (.const 1))
              (c := vBlock (N + 2 * k + 2 * m) k) (by simp [vBlock_length])
              (by simp [vBlock_length]) h
            exact ⟨l, List.mem_append_left _ (List.mem_append_right _ hl), hp, hvl⟩
          · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), rfl,
              mem_vars_of_mem_args h⟩
          · cases h
          · cases h
          · obtain ⟨l, hl, hp, hvl⟩ := var_mem_maxLits_iff
              (a := vBlock (N + k) m) (b := vBlock (N + 2 * k + m) m)
              (c := vBlock (N + 3 * k + 2 * m) m) (by simp [vBlock_length])
              (by simp [vBlock_length]) h
            exact ⟨l, List.mem_append_right _ hl, hp, hvl⟩
        · intro l hl hn
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with ((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv; rw [Atom.mem_vars_iff] at hv
          simp only [List.mem_append] at hv
          rcases hv with (h | h) | h
          · obtain ⟨l, hl, hp, hvl⟩ := var_mem_maxLits_iff
              (a := (vBlock (2 * N) k).set _ (.const 1))
              (b := (List.finRange k).map fun j =>
                if T.invFin j = _ then .const 1 else Term.var (2 * N + k + (T.invFin j).val))
              (c := vBlock (2 * N + k + k + m) k) (by simp [vBlock_length])
              (by simp [vBlock_length]) h
            exact ⟨l, List.mem_append_right _ hl, hp, hvl⟩
          · exact ⟨_, List.mem_append_left _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl,
              mem_vars_of_mem_args h⟩
          · exact ⟨_, List.mem_append_left _ List.mem_cons_self, rfl, mem_vars_of_mem_args h⟩
        · intro l hl hn
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv; rw [Atom.mem_vars_iff] at hv
          rcases List.mem_append.mp hv with h | h
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl,
              mem_vars_of_mem_args h⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl,
              mem_vars_of_mem_args h⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, hv⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, hv⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hn
      · apply isSafe_of_mem_pos
        · intro v hv
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, hv⟩
        · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hn
    | nomR c a =>
      cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
      subst hax
      apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args h⟩
        · simp only [indVec_def, List.cons_append, List.nil_append, List.mem_cons] at h
          rcases h with h | h | h
          · cases h
          · cases h
          · exact absurd h var_not_mem_replicate_const
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    | roleSub _ _ => cases hax
    | nomL a c =>
      cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
      subst hax
      apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [indVec_def, List.cons_append, List.nil_append, List.mem_cons] at hv
        rcases hv with h | h | h
        · cases h
        · cases h
        · exact absurd h var_not_mem_replicate_const
      · intro _ hl; cases hl
  · simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h5
    rcases h5 with (((((⟨jr, _, (rfl | rfl | rfl) | ⟨r0, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
      ⟨r0, _, rfl⟩) | ⟨ic, _, rfl | ⟨r0, _, rfl⟩⟩) | ⟨jr, _, rfl | rfl⟩) | (rfl | rfl))
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl,
            mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl,
            mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
        · rcases var_mem_coAnonVec_imp h with h | h | h
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ h)))⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_left _ h))⟩
          · cases h
      · intro l hl hn v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · cases hn
        · cases hn
        · rw [Atom.mem_vars_iff] at hv
          exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
        · rcases var_mem_coAnonVec_imp h with h | h | h
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ h)))⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_left _ h))⟩
          · cases h
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))), rfl,
              mem_vars_of_mem_args (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · intro l hl hn v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl
        · cases hn
        · cases hn
        · rw [Atom.mem_vars_iff] at hv
          exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
        · cases hn
        · cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
        · rcases var_mem_coAnonVec_imp h with h | h | h
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ h)))⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_left _ h))⟩
          · cases h
            exact ⟨_, List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _
                (List.mem_append_right _ List.mem_cons_self))⟩
      · intro l hl hn v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · cases hn
        · cases hn
        · rw [Atom.mem_vars_iff] at hv
          exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
        · rw [Atom.mem_vars_iff] at hv
          dsimp only [negLit_def] at hv
          simp only [List.mem_append] at hv
          rcases hv with ((h | h) | h) | h
          · exact ⟨_, List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _
                (List.mem_append_left _ (List.mem_append_right _ h)))⟩
          · exact ⟨_, List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _
                (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_left _ (List.mem_append_left _ h))⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
              mem_vars_of_mem_args (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))⟩
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl,
            mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl,
            mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_coNamedVec_imp hv)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_coNamedVec_imp hv)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (List.mem_append_right _ hv)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (by
          dsimp only [posLit_def]; simp only [List.mem_append] at hv ⊢; exact hv.symm)⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h <;>
          exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args h⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        rcases List.mem_append.mp hv with h | h
        · exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
            mem_vars_of_mem_args (var_mem_coNamedVec_imp h)⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hn
  · simp only [List.mem_flatMap] at h6
    obtain ⟨qIdx, _, hcq⟩ := h6
    simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hcq
    rcases hcq with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) |
      ⟨i, _, j, _, l, _, n, _, rfl⟩
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [cqMatchTuple_def, List.mem_flatMap, List.mem_finRange, true_and] at hv
        obtain ⟨idx, hidx⟩ := hv
        refine ⟨posLit (pCOActive f m k) (cqMatchSlot (uq.get qIdx) m k _ idx),
          List.mem_append_left _ (List.mem_map.mpr ⟨idx, List.mem_finRange _, rfl⟩), rfl,
          mem_vars_of_mem_args hidx⟩
      · intro l hl hn
        simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
        rcases hl with ⟨_, _, rfl⟩ | ⟨a, _, ha⟩
        · cases hn
        · cases a with
          | top _ => cases ha
          | bot _ => simp only [Option.some.injEq] at ha; subst ha; cases hn
          | concept c t =>
            cases hi : (uq.get qIdx).terms.finIdxOf? t <;> cases hc : T.cIdx c <;>
              simp only [hi, hc, Option.some.injEq, reduceCtorEq] at ha
            subst ha; cases hn
          | role r' t₁ t₂ =>
            cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
            cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
            cases hjr : T.rIdx r' <;>
              simp only [hi1, hi2, hjr, Option.some.injEq, reduceCtorEq] at ha
            subst ha; cases hn
    · cases a with
      | top _ | bot _ | concept _ _ => cases ha
      | role r' t₁ t₂ =>
        cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
        cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
        cases hjr : T.rIdx r' <;>
          simp only [hi1, hi2, hjr, List.not_mem_nil, List.mem_cons, or_false] at ha
        rcases ha with rfl | rfl
        · apply isSafe_of_mem_pos
          · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
          · intro l hl hn v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · cases hn
            · cases hn
            · rw [Atom.mem_vars_iff] at hv
              rcases List.mem_append.mp hv with h | h <;>
                exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_matchSlot_imp _ h)⟩
        · apply isSafe_of_mem_pos
          · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
          · intro l hl hn v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · cases hn
            · cases hn
            · rw [Atom.mem_vars_iff] at hv
              rcases List.mem_append.mp hv with h | h <;>
                exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_matchSlot_imp _ h)⟩
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn; simp only [List.mem_singleton] at hl; subst hl; cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · cases hn
        · rw [Atom.mem_vars_iff] at hv
          rcases List.mem_append.mp hv with h | h <;>
            exact ⟨_, List.mem_cons_self, rfl, mem_vars_of_mem_args (var_mem_matchSlot_imp _ h)⟩
    · apply isSafe_of_mem_pos
      · intro v hv; exact ⟨_, List.mem_cons_self, rfl, hv⟩
      · intro l hl hn v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl
        · cases hn
        · cases hn
        · exact ⟨_, List.mem_cons_self, rfl, hv⟩
        · cases hn
        · cases hn
  · simp only [ansRules_def, List.mem_cons, List.mem_map] at h7
    rcases h7 with rfl | ⟨qIdx, _, rfl⟩
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_map] at hv
        obtain ⟨x, hx, hxv⟩ := hv; cases hxv
        exact ⟨posLit (pNamed f m) (indVec (.var v) m),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hx, rfl⟩), rfl,
          mem_vars_of_mem_args (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · intro l hl hn
        simp only [List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | ⟨_, _, rfl⟩ <;> cases hn
    · apply isSafe_of_mem_pos
      · intro v hv; rw [Atom.mem_vars_iff] at hv
        simp only [List.mem_map] at hv
        obtain ⟨x, hx, hxv⟩ := hv; cases hxv
        exact ⟨posLit (pNamed f m) (indVec (.var (_ + x)) m),
          List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl,
          mem_vars_of_mem_args (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · intro l hl hn v hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
        rcases hl with (rfl | rfl) | ⟨_, _, rfl⟩
        · cases hn
        · exact ⟨_, List.mem_append_left _ List.mem_cons_self, rfl, hv⟩
        · cases hn

/-- Constants `{0, 1, 2} ∪ T.nominals ∪ uq.consts` are all contained in
`(hornALCHOIQProg T uq freeVars sigList).consts`. -/
theorem hornALCHOIQProg_consts_superset (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts ⊆
      (hornALCHOIQProg T uq freeVars sigList).consts := by
  intro c hc
  have hmem : c ∈ [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_toList]
    rcases hc with ((rfl | rfl | rfl) | hT) | hq
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inl (Or.inr hT)
    · exact Or.inr hq
  let r : DatalogRule :=
    ⟨⟨pActive (rewFreshId T sigList) T.concepts.length, indVec (.const c) T.concepts.length⟩, []⟩
  have hr : r ∈ hornALCHOIQProg T uq freeVars sigList := by
    simp only [hornALCHOIQProg_def, List.mem_append]
    left; left; left; left; left; right
    simp only [indSeedRules_def, List.mem_append, List.mem_flatMap]
    left
    exact ⟨c, by simpa only [List.mem_append] using hmem, List.mem_cons_self⟩
  dsimp only [DatalogProgram.consts_def]
  rw [mem_foldr_union_iff]
  refine ⟨r, hr, Finset.mem_union_left _ ?_⟩
  rw [Atom.mem_consts_iff]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem hornALCHOIQStrat_stratum (T : HornALCHOIQTBox) (uq : UCQ)
    (freeVars : List ℕ) (sigList : List PredSym) :
    (hornALCHOIQStrat T uq freeVars sigList).stratum =
      hornALCHOIQStratumFun (rewFreshId T sigList) := rfl

theorem hornALCHOIQStrat_numStrata (T : HornALCHOIQTBox) (uq : UCQ)
    (freeVars : List ℕ) (sigList : List PredSym) :
    (hornALCHOIQStrat T uq freeVars sigList).numStrata = 5 := rfl

end Papers.arxiv_2203_09361
