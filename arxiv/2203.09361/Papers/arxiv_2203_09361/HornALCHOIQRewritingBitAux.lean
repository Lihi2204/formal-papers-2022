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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingBitPrune
public import Papers.arxiv_2203_09361.HornALCHOIQRewritingConsts
import Papers.arxiv_2203_09361.HornALCHOIQRewritingDefAPI

/-!
# Auxiliary Size and Predicate/Variable Bounds for Horn-ALCHOIQ Rewriting

Rule-by-rule predicate bit-length and variable-index bounds used by `HornALCHOIQRewritingBitSize`.
-/

public section

namespace Papers.arxiv_2203_09361

private theorem Atom.size_def (a : Atom) : a.size = 1 + a.args.length := rfl

private theorem DatalogRule.size_def (r : DatalogRule) :
    r.size = r.head.size + r.body.foldr (fun l acc => l.atom.size + acc) 0 := rfl

private theorem DatalogProgram.size_def (R : DatalogProgram) :
    R.size = R.foldr (fun r acc => r.size + acc) 0 := rfl

theorem prog_size_bounds (R : DatalogProgram) :
    R.length ≤ R.size ∧
    (∀ r ∈ R, r.body.length ≤ R.size) ∧
    (∀ r ∈ R, r.head.args.length ≤ R.size ∧ ∀ l ∈ r.body, l.atom.args.length ≤ R.size) := by
  have hrule_ge : ∀ r : DatalogRule,
      1 + r.body.length ≤ r.size ∧ r.head.args.length ≤ r.size ∧
      ∀ l ∈ r.body, l.atom.args.length ≤ r.size := by
    intro r
    have hbody_len : r.body.length ≤ r.body.foldr (fun l acc => l.atom.size + acc) 0 := by
      generalize r.body = bs
      induction bs with
      | nil => simp
      | cons l tl ih =>
        simp only [List.foldr_cons, List.length_cons, Atom.size_def] at ih ⊢; omega
    have hbody_mem : ∀ l ∈ r.body, l.atom.args.length ≤
        r.body.foldr (fun l acc => l.atom.size + acc) 0 := by
      intro l hl; generalize r.body = bs at hl
      induction bs with
      | nil => cases hl
      | cons l' tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | htl
        · rw [Atom.size_def]; omega
        · exact (ih htl).trans (Nat.le_add_left _ _)
    rw [DatalogRule.size_def, Atom.size_def]
    refine ⟨by omega, by omega, fun l hl => (hbody_mem l hl).trans (Nat.le_add_left _ _)⟩
  have hlen_le : R.length ≤ R.size := by
    induction R with
    | nil => simp [DatalogProgram.size_def]
    | cons r' tl ih =>
      have h1 := (hrule_ge r').1; have h2 : tl.length ≤ DatalogProgram.size tl := ih
      rw [DatalogProgram.size_def] at h2 ⊢
      simp only [List.foldr_cons, List.length_cons]; omega
  have hmem_le : ∀ r ∈ R, r.size ≤ R.size := by
    intro r hr; clear hlen_le
    induction R generalizing r with
    | nil => cases hr
    | cons r' tl ih =>
      simp only [DatalogProgram.size_def, List.foldr_cons] at hr ⊢
      rcases List.mem_cons.mp hr with rfl | htl
      · exact Nat.le_add_right _ _
      · exact (ih r htl).trans (Nat.le_add_left _ _)
  exact ⟨hlen_le, fun r hr => (le_trans (by omega) (hrule_ge r).1).trans (hmem_le r hr),
    fun r hr => ⟨(hrule_ge r).2.1.trans (hmem_le r hr),
      fun l hl => ((hrule_ge r).2.2 l hl).trans (hmem_le r hr)⟩⟩

theorem var_le_vBlock {base len v : ℕ} (h : Term.var v ∈ vBlock base len) :
    v < base + len := by
  simp only [vBlock_def, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, heq⟩ := h
  cases heq; omega

theorem term_of_indVec {t : Term} {m : ℕ} {x : Term} (h : x ∈ indVec t m) :
    (∃ c, x = .const c) ∨ x = t := by
  simp only [indVec_def, List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with rfl | rfl | hr
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr rfl
  · rw [List.mem_replicate] at hr; exact Or.inl ⟨0, hr.2⟩

theorem var_lt_of_indVec {t : Term} {m v : ℕ} (h : Term.var v ∈ indVec t m) :
    t = .var v := by
  rcases term_of_indVec h with ⟨c, hc⟩ | rfl
  · cases hc
  · rfl

theorem var_lt_of_anonVec {xs : List Term} {v : ℕ} (h : Term.var v ∈ anonVec xs) :
    Term.var v ∈ xs := by
  simp only [anonVec_def, List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with h1 | h2 | h3
  · cases h1
  · cases h2
  · exact h3

theorem var_lt_of_coNamedVec {u : List Term} {k v : ℕ}
    (h : Term.var v ∈ coNamedVec u k) : Term.var v ∈ u := by
  simp only [coNamedVec_def, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.mem_replicate] at h
  rcases h with h1 | hu | ⟨_, h0⟩ | h1
  · cases h1
  · exact hu
  · cases h0
  · cases h1

theorem var_lt_of_coAnonVec {x r : List Term} {ct : Term} {v : ℕ}
    (h : Term.var v ∈ coAnonVec x r ct) :
    Term.var v ∈ x ∨ Term.var v ∈ r ∨ ct = .var v := by
  simp only [coAnonVec_def, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at h
  rcases h with h1 | h2 | h3 | hx | hr | hct
  · cases h1
  · cases h2
  · cases h3
  · exact Or.inl hx
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hct.symm)

theorem var_lt_of_set {ts : List Term} {idx c v : ℕ}
    (h : Term.var v ∈ ts.set idx (.const c)) : Term.var v ∈ ts := by
  induction ts generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with h1 | h2
      · cases h1
      · exact List.mem_cons_of_mem _ h2
    | succ n =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | h2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h2)

theorem len_vBlock (b n : ℕ) : (vBlock b n).length = n := by simp [vBlock_def]
theorem len_cList (cs : List ℕ) : (cList cs).length = cs.length := by simp [cList_def]
theorem len_indVec (t : Term) (m : ℕ) : (indVec t m).length = nodeAr m := by
  simp [indVec_def, nodeAr_def]
theorem len_anonVec (xs : List Term) : (anonVec xs).length = xs.length + 2 := by
  simp [anonVec_def]

theorem len_coNamedVec (u : List Term) (k : ℕ) :
    (coNamedVec u k).length = u.length + k + 2 := by simp [coNamedVec_def]; omega

theorem len_coAnonVec (x r : List Term) (ct : Term) :
    (coAnonVec x r ct).length = x.length + r.length + 4 := by simp [coAnonVec_def]; omega

theorem len_invRoleVars (T : HornALCHOIQTBox) (b : ℕ) :
    (invRoleVars T b).length = T.roles.length :=
  (by simp [invRoleVars_def] : (invRoleVars T b).length = T.roles.length)

theorem len_matchSlot (E i : ℕ) : (matchSlot E i).length = E := by simp [matchSlot_def, len_vBlock]

theorem len_matchAllVars (E L : ℕ) : (matchAllVars E L).length = L * E := by
  simp [matchAllVars_def, len_vBlock]

theorem len_cqMatchSlot (cq : CQ) (m k base : ℕ) (i : Fin cq.terms.length) :
    (cqMatchSlot cq m k base i).length = coAr m k := by
  dsimp only [cqMatchSlot_def]
  cases cq.terms.get i with
  | const _ => simp [len_coNamedVec, len_indVec, coAr_def, nodeAr_def]; omega
  | var _ =>
    dsimp only; split_ifs
    · simp [len_matchSlot, coAr_def]
    · simp [len_coNamedVec, len_indVec, coAr_def, nodeAr_def]; omega

theorem len_cqMatchTuple (cq : CQ) (m k base : ℕ) :
    (cqMatchTuple cq m k base).length = cq.terms.length * coAr m k :=
  (by dsimp only [cqMatchTuple_def]; rw [List.length_flatMap]; simp [len_cqMatchSlot] :
    (cqMatchTuple cq m k base).length = cq.terms.length * coAr m k)

private lemma hp_act_aux {T : HornALCHOIQTBox} {f SR B_pred : ℕ}
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {args : List Term} (hl : args.length ≤ SR) (har : args.length = nodeAr T.concepts.length) :
    (encPredSym (pActive f T.concepts.length)).length ≤ B_pred := by
  rw [pActive_def]; exact hrew_pred 4 0 _ (by omega) (har ▸ hl) (by omega)

private lemma hp_nam_aux {T : HornALCHOIQTBox} {f SR B_pred : ℕ}
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {args : List Term} (hl : args.length ≤ SR) (har : args.length = nodeAr T.concepts.length) :
    (encPredSym (pNamed f T.concepts.length)).length ≤ B_pred := by
  rw [pNamed_def]; exact hrew_pred 5 0 _ (by omega) (har ▸ hl) (by omega)

private lemma hp_eq_aux {T : HornALCHOIQTBox} {f SR B_pred : ℕ}
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {args : List Term} (hl : args.length ≤ SR)
    (har : args.length = 2 * nodeAr T.concepts.length) :
    (encPredSym (pEq f T.concepts.length)).length ≤ B_pred := by
  rw [pEq_def]; exact hrew_pred 6 0 _ (by omega) (har ▸ hl) (by omega)

private lemma hp_con_aux {T : HornALCHOIQTBox} {f SR B_pred : ℕ}
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {args : List Term} (ic : ℕ) (hs : ic ≤ max T.concepts.length T.roles.length)
    (hl : args.length ≤ SR) (har : args.length = nodeAr T.concepts.length) :
    (encPredSym (pConcept f T.concepts.length ic)).length ≤ B_pred := by
  rw [pConcept_def]; exact hrew_pred 7 _ _ (by omega) (har ▸ hl) hs

private lemma hp_rol_aux {T : HornALCHOIQTBox} {f SR B_pred : ℕ}
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {args : List Term} (jr : ℕ) (hs : jr ≤ max T.concepts.length T.roles.length)
    (hl : args.length ≤ SR) (har : args.length = 2 * nodeAr T.concepts.length) :
    (encPredSym (pRole f T.concepts.length jr)).length ≤ B_pred := by
  rw [pRole_def]; exact hrew_pred 8 _ _ (by omega) (har ▸ hl) hs

private lemma hp_rols_aux {T : HornALCHOIQTBox} {f SR B_pred : ℕ}
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {args : List Term} (hl : args.length ≤ SR)
    (har : args.length = T.roles.length + 2 * nodeAr T.concepts.length) :
    (encPredSym (pRoles f T.concepts.length T.roles.length)).length ≤ B_pred := by
  rw [pRoles_def]; exact hrew_pred 9 0 _ (by omega) (har ▸ hl) (by omega)

theorem pred_satCoreRules (T : HornALCHOIQTBox) (f SR B_pred : ℕ)
    (hcon_pred : ∀ c ∈ T.concepts, (encPredSym (conceptPred c)).length ≤ B_pred)
    (hrol_pred : ∀ r0 ∈ T.roles, (encPredSym (rolePred r0)).length ≤ B_pred)
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {r : DatalogRule} (hr : r ∈ satCoreRules T f)
    (hr_ar : r.head.args.length ≤ SR ∧ ∀ l ∈ r.body, l.atom.args.length ≤ SR) :
    (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred := by
  have hp_act := @hp_act_aux T f SR B_pred hrew_pred
  have hp_nam := @hp_nam_aux T f SR B_pred hrew_pred
  have hp_eq := @hp_eq_aux T f SR B_pred hrew_pred
  have hp_con := @hp_con_aux T f SR B_pred hrew_pred
  have hp_rol := @hp_rol_aux T f SR B_pred hrew_pred
  have hp_rols := @hp_rols_aux T f SR B_pred hrew_pred
  simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) |
    (rfl | rfl)) | ⟨jr, _, ic, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨ic, _, rfl⟩) |
    ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | (rfl | rfl))
  · refine ⟨hp_con _ (by have := ic.isLt; omega) hr_ar.1 (by rw [len_indVec]), fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl; subst hl; exact hcon_pred _ (List.get_mem T.concepts _)
  · refine ⟨hp_rol _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_indVec]; omega), fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl; subst hl; exact hrol_pred _ (List.get_mem T.roles _)
  · refine ⟨hp_rol _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rols hl_ar (by
      simp only [posLit_def, List.length_append, List.length_set, len_vBlock]; omega)
  · refine ⟨hp_rols hr_ar.1 (by
      simp only [List.length_append, len_cList, encRSet_length, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
      simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_rols hr_ar.1 (by
      simp only [List.length_append, len_invRoleVars, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_rols hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_act hr_ar.1 (by rw [len_vBlock]), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rols hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_con _ (by have := ic.isLt; omega) hr_ar.1 (by
      simp only [len_anonVec, List.length_set, len_vBlock, nodeAr_def]), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
      simp only [posLit_def, List.length_append, len_vBlock, len_anonVec, List.length_set,
        nodeAr_def]; omega)
  · refine ⟨hp_nam hr_ar.1 (by rw [len_vBlock]), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_eq hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_eq hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;>
      exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_con _ (by have := ic.isLt; omega) hr_ar.1 (by rw [len_vBlock]), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_rol _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_rol _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_rols hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_rols hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_rols hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_rols hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)

theorem pred_stratum1Rules (T : HornALCHOIQTBox) (f SR B_pred : ℕ)
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {r : DatalogRule} (hr : r ∈ stratum1Rules T f)
    (hr_ar : r.head.args.length ≤ SR ∧ ∀ l ∈ r.body, l.atom.args.length ≤ SR) :
    (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred := by
  have hp_nc : ∀ {args : List Term}, args.length ≤ SR → args.length = 2 →
      (encPredSym (pNextCol f)).length ≤ B_pred :=
    fun hl har => by rw [pNextCol_def]; exact hrew_pred 2 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_al : ∀ {args : List Term}, args.length ≤ SR →
      args.length = 2 * (T.roles.length + T.concepts.length) →
      (encPredSym (pAnonLe f T.concepts.length T.roles.length)).length ≤ B_pred :=
    fun hl har => by rw [pAnonLe_def]; exact hrew_pred 3 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_nam := @hp_nam_aux T f SR B_pred hrew_pred
  have hp_eq := @hp_eq_aux T f SR B_pred hrew_pred
  have hp_con := @hp_con_aux T f SR B_pred hrew_pred
  have hp_rol := @hp_rol_aux T f SR B_pred hrew_pred
  have hp_rols := @hp_rols_aux T f SR B_pred hrew_pred
  have hp_rtr : ∀ {args : List Term} jr, jr ≤ max T.concepts.length T.roles.length →
      args.length ≤ SR → args.length = 2 * coAr T.concepts.length T.roles.length →
      (encPredSym (pRoleTr f T.concepts.length T.roles.length jr)).length ≤ B_pred :=
    fun _ hs hl har => by rw [pRoleTr_def]; exact hrew_pred 11 _ _ (by omega) (har ▸ hl) hs
  have hp_ca : ∀ {args : List Term}, args.length ≤ SR →
      args.length = coAr T.concepts.length T.roles.length →
      (encPredSym (pCOActive f T.concepts.length T.roles.length)).length ≤ B_pred :=
    fun hl har => by rw [pCOActive_def]; exact hrew_pred 12 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_cc : ∀ {args : List Term} ic, ic ≤ max T.concepts.length T.roles.length →
      args.length ≤ SR → args.length = coAr T.concepts.length T.roles.length →
      (encPredSym (pConceptCO f T.concepts.length T.roles.length ic)).length ≤ B_pred :=
    fun _ hs hl har => by rw [pConceptCO_def]; exact hrew_pred 13 _ _ (by omega) (har ▸ hl) hs
  have hp_cr : ∀ {args : List Term} jr, jr ≤ max T.concepts.length T.roles.length →
      args.length ≤ SR → args.length = 2 * coAr T.concepts.length T.roles.length →
      (encPredSym (pRoleCO f T.concepts.length T.roles.length jr)).length ≤ B_pred :=
    fun _ hs hl har => by rw [pRoleCO_def]; exact hrew_pred 14 _ _ (by omega) (har ▸ hl) hs
  have hp_ceq : ∀ {args : List Term}, args.length ≤ SR →
      args.length = 2 * coAr T.concepts.length T.roles.length →
      (encPredSym (pCOEq f T.concepts.length T.roles.length)).length ≤ B_pred :=
    fun hl har => by rw [pCOEq_def]; exact hrew_pred 15 0 _ (by omega) (har ▸ hl) (by omega)
  simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((⟨jr, _, (rfl | rfl | rfl) | ⟨r0, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
    ⟨r0, _, rfl⟩) | ⟨ic, _, rfl | ⟨r0, _, rfl⟩⟩) | ⟨jr, _, rfl | rfl⟩) | (rfl | rfl))
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coNamedVec, len_vBlock, nodeAr_def, coAr_def]; omega),
      fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coNamedVec, len_vBlock, nodeAr_def, coAr_def]; omega),
      fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_rol _ (by have := (T.invFin jr).isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_vBlock]; omega)
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coNamedVec, len_coAnonVec, len_vBlock, List.length_set,
        nodeAr_def, coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_rols hl_ar (by
        simp only [posLit_def, List.length_append, List.length_set, len_vBlock, len_anonVec,
          nodeAr_def]; omega)
    · exact hp_nam hl_ar (by simp only [negLit_def, len_anonVec, len_vBlock, nodeAr_def])
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coAnonVec, len_vBlock, List.length_set,
        coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact hp_rtr _ (by have := r0.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_coAnonVec, len_vBlock, coAr_def]; omega)
    · exact hp_rols hl_ar (by
        simp only [posLit_def, List.length_append, List.length_set, len_vBlock, len_anonVec,
          nodeAr_def]; omega)
    · exact hp_nam hl_ar (by simp only [negLit_def, len_anonVec, len_vBlock, nodeAr_def])
    · exact hp_al hl_ar (by
        simp only [posLit_def, List.length_append, List.length_set, len_vBlock]; omega)
    · exact hp_nc hl_ar (by simp only [posLit_def, List.length_cons, List.length_nil])
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coAnonVec, len_vBlock, List.length_set,
        coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact hp_rtr _ (by have := r0.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_coAnonVec, len_vBlock, coAr_def]; omega)
    · exact hp_rols hl_ar (by
        simp only [posLit_def, List.length_append, List.length_set, len_vBlock, len_anonVec,
          nodeAr_def]; omega)
    · exact hp_nam hl_ar (by simp only [negLit_def, len_anonVec, len_vBlock, nodeAr_def])
    · exact hp_al hl_ar (by
        simp only [negLit_def, List.length_append, List.length_set, len_vBlock]; omega)
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coAnonVec, len_coNamedVec, len_vBlock, nodeAr_def,
        coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp_rtr _ (by have := r0.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_coAnonVec, len_vBlock, coAr_def]; omega)
    · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_anonVec, len_vBlock, nodeAr_def]; omega)
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_rtr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_coNamedVec, len_coAnonVec, len_vBlock, nodeAr_def,
        coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp_rtr _ (by have := r0.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_coAnonVec, len_vBlock, coAr_def]; omega)
    · exact hp_rol _ (by have := (T.invFin jr).isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_anonVec, len_vBlock, nodeAr_def]; omega)
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_ca hr_ar.1 (by
      simp only [len_coNamedVec, len_vBlock, nodeAr_def, coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_ca hr_ar.1 (by
      simp only [len_coAnonVec, len_vBlock, coAr_def]), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rtr _ (by have := r0.isLt; omega) hl_ar (by
      simp only [posLit_def, List.length_append, len_coAnonVec, len_vBlock, coAr_def]; omega)
  · refine ⟨hp_cc _ (by have := ic.isLt; omega) hr_ar.1 (by
      simp only [len_coNamedVec, len_vBlock, nodeAr_def, coAr_def]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_cc _ (by have := ic.isLt; omega) hr_ar.1 (by
      simp only [len_coAnonVec, len_vBlock, coAr_def]), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp_rtr _ (by have := r0.isLt; omega) hl_ar (by
        simp only [posLit_def, List.length_append, len_coAnonVec, len_vBlock, coAr_def]; omega)
    · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by
        simp only [posLit_def, len_anonVec, len_vBlock, nodeAr_def])
  · refine ⟨hp_cr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rtr _ (by have := jr.isLt; omega) hl_ar (by
      simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_cr _ (by have := jr.isLt; omega) hr_ar.1 (by
      simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_rtr _ (by have := (T.invFin jr).isLt; omega) hl_ar (by
      simp only [posLit_def, List.length_append, len_vBlock]; omega)
  · refine ⟨hp_ceq hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega),
      fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_singleton] at hl; subst hl
    exact hp_ca hl_ar (by rw [posLit_def, len_vBlock])
  · refine ⟨hp_ceq hr_ar.1 (by
      simp only [List.length_append, len_coNamedVec, len_vBlock, nodeAr_def, coAr_def]; omega),
      fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · exact hp_eq hl_ar (by simp only [posLit_def, List.length_append, len_vBlock]; omega)

theorem pred_satAxiomRules (T : HornALCHOIQTBox) (f SR B_pred : ℕ)
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length T.roles.length →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {r : DatalogRule} (hr : r ∈ satAxiomRules T f)
    (hr_ar : r.head.args.length ≤ SR ∧ ∀ l ∈ r.body, l.atom.args.length ≤ SR) :
    (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred := by
  have hp_max : ∀ {args : List Term}, args.length ≤ SR → args.length = 3 →
      (encPredSym (pMax f)).length ≤ B_pred :=
    fun hl har => by rw [pMax_def]; exact hrew_pred 1 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_bot : ∀ {args : List Term}, args.length ≤ SR → args.length = 0 →
      (encPredSym (pBot f)).length ≤ B_pred :=
    fun hl har => by rw [pBot_def]; exact hrew_pred 10 0 _ (by omega) (har ▸ hl) (by omega)
  let hp_act := @hp_act_aux T f SR B_pred hrew_pred
  let hp_nam := @hp_nam_aux T f SR B_pred hrew_pred
  let hp_eq := @hp_eq_aux T f SR B_pred hrew_pred
  let hp_con := @hp_con_aux T f SR B_pred hrew_pred
  let hp_rol := @hp_rol_aux T f SR B_pred hrew_pred
  let hp_rols := @hp_rols_aux T f SR B_pred hrew_pred
  simp only [satAxiomRules_def, List.mem_flatMap] at hr
  obtain ⟨ax, _, hr⟩ := hr
  cases ax with
  | conj lhs rhs =>
    cases rhs with
    | some d =>
      dsimp only at hr
      cases hd : T.cIdx d with
      | none => simp [hd] at hr
      | some id_ =>
        simp only [hd, List.mem_singleton] at hr; subst hr
        refine ⟨hp_con _ (by have := id_.isLt; omega) hr_ar.1
          (by simp [len_vBlock, nodeAr_def]), fun l hl => ?_⟩
        have hl_ar := hr_ar.2 l hl
        simp only [List.mem_cons, List.mem_filterMap] at hl
        rcases hl with rfl | ⟨c, _, heq⟩
        · exact hp_act hl_ar (by simp [posLit_def, len_vBlock, nodeAr_def])
        · cases hci : T.cIdx c with
          | none => simp [hci] at heq
          | some ic =>
            simp only [hci, Option.map_some, Option.some.injEq] at heq; subst heq
            exact hp_con _ (by have := ic.isLt; omega) hl_ar
              (by simp [posLit_def, len_vBlock, nodeAr_def])
    | none =>
      simp only [List.mem_singleton] at hr; subst hr
      refine ⟨hp_bot hr_ar.1 rfl, fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl
      simp only [List.mem_cons, List.mem_filterMap] at hl
      rcases hl with rfl | ⟨c, _, heq⟩
      · exact hp_act hl_ar (by simp [posLit_def, len_vBlock, nodeAr_def])
      · cases hci : T.cIdx c with
        | none => simp [hci] at heq
        | some ic =>
          simp only [hci, Option.map_some, Option.some.injEq] at heq; subst heq
          exact hp_con _ (by have := ic.isLt; omega) hl_ar
            (by simp [posLit_def, len_vBlock, nodeAr_def])
  | exR c r0 d =>
    dsimp only at hr
    rcases h1 : T.cIdx c with _ | ic; · simp [h1] at hr
    rcases h2 : T.rIdx r0 with _ | jr; · simp [h1, h2] at hr
    rcases h3 : T.cIdx d with _ | id_; · simp [h1, h2, h3] at hr
    simp only [h1, h2, h3, List.mem_singleton] at hr; subst hr
    refine ⟨hp_rols hr_ar.1 (by
      simp [len_cList, len_vBlock, len_anonVec, encRSet_length, encCSet_length, nodeAr_def]; omega),
      fun l hl => ?_⟩
    have hl_ar := hr_ar.2 l hl
    simp only [List.mem_singleton] at hl; subst hl
    exact hp_con _ (by have := ic.isLt; omega) hl_ar
      (by simp [posLit_def, len_vBlock, nodeAr_def])
  | exL r0 c d =>
    dsimp only at hr
    rcases h1 : T.rIdx r0 with _ | jr; · simp [h1] at hr
    rcases h2 : T.cIdx c with _ | ic; · simp [h1, h2] at hr
    rcases h3 : T.cIdx d with _ | id_; · simp [h1, h2, h3] at hr
    simp only [h1, h2, h3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨hp_con _ (by have := id_.isLt; omega) hr_ar.1
        (by simp [len_vBlock, nodeAr_def]), fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hp_rol _ (by have := jr.isLt; omega) hl_ar
          (by simp [posLit_def, len_vBlock, nodeAr_def]; omega)
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar
          (by simp [posLit_def, len_vBlock, nodeAr_def])
    · refine ⟨hp_rols hr_ar.1 (by simp [len_vBlock, len_anonVec, nodeAr_def]; omega),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar
          (by simp [posLit_def, len_vBlock, nodeAr_def])
      · exact hp_rols hl_ar (by simp [posLit_def, len_vBlock, len_anonVec, nodeAr_def]; omega)
  | func c r0 d =>
    dsimp only at hr
    rcases h1 : T.cIdx c with _ | ic; · simp [h1] at hr
    rcases h2 : T.rIdx r0 with _ | jr; · simp [h1, h2] at hr
    rcases h3 : T.cIdx d with _ | id_; · simp [h1, h2, h3] at hr
    simp only [h1, h2, h3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl) | ⟨ie, _, rfl⟩) | ⟨js, _, rfl⟩) |
      ⟨ie, _, rfl⟩
    · refine ⟨hp_eq hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rol _ (by have := (T.invFin jr).isLt; omega) hl_ar (by
          simp only [posLit_def, List.length_append, len_vBlock]; omega)
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
          simp only [posLit_def, List.length_append, len_vBlock]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · refine ⟨hp_rols hr_ar.1 (by
        simp only [List.length_append, len_anonVec, len_vBlock, nodeAr_def]; omega),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with ((rfl | rfl | rfl | rfl | rfl) | hl) | hl
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_anonVec, len_vBlock,
            nodeAr_def]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by
          simp only [posLit_def, len_anonVec, len_vBlock, nodeAr_def])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_anonVec, len_vBlock,
            nodeAr_def]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by
          simp only [posLit_def, len_anonVec, len_vBlock, nodeAr_def])
      · simp only [maxLits_def, List.mem_map] at hl; obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := hl
        exact hp_max hl_ar rfl
      · simp only [maxLits_def, List.mem_map] at hl; obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := hl
        exact hp_max hl_ar rfl
    · refine ⟨hp_rols hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with (rfl | rfl | rfl | rfl | rfl) | hl
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_vBlock]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_anonVec, len_vBlock,
            nodeAr_def]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by
          simp only [posLit_def, len_anonVec, len_vBlock, nodeAr_def])
      · simp only [maxLits_def, List.mem_map] at hl; obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := hl
        exact hp_max hl_ar rfl
    · refine ⟨hp_nam hr_ar.1 (by rw [len_vBlock]), fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rol _ (by have := (T.invFin jr).isLt; omega) hl_ar (by
          simp only [posLit_def, List.length_append, len_vBlock]; omega)
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · refine ⟨hp_eq hr_ar.1 (by simp only [List.length_append, len_vBlock]; omega),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_vBlock]; omega)
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
          simp only [posLit_def, List.length_append, len_vBlock]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · refine ⟨hp_con _ (by have := ie.isLt; omega) hr_ar.1 (by rw [len_vBlock]),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_vBlock]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_anonVec, len_vBlock,
            nodeAr_def]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by
          simp only [posLit_def, len_anonVec, List.length_set, len_vBlock, nodeAr_def])
    · refine ⟨hp_rol _ (by have := js.isLt; omega) hr_ar.1 (by
        simp only [List.length_append, len_vBlock]; omega), fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_anonVec, len_vBlock,
            nodeAr_def]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by
          simp only [posLit_def, len_anonVec, len_vBlock, nodeAr_def])
      · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
          simp only [posLit_def, List.length_append, len_vBlock]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
    · refine ⟨hp_con _ (by have := ie.isLt; omega) hr_ar.1 (by rw [len_vBlock]),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp_con _ (by have := ic.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_rols hl_ar (by
          simp only [posLit_def, List.length_append, List.length_set, len_anonVec, len_vBlock,
            nodeAr_def]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by
          simp only [posLit_def, len_anonVec, List.length_set, len_vBlock, nodeAr_def])
      · exact hp_rol _ (by have := jr.isLt; omega) hl_ar (by
          simp only [posLit_def, List.length_append, len_vBlock]; omega)
      · exact hp_con _ (by have := id_.isLt; omega) hl_ar (by rw [posLit_def, len_vBlock])
      · exact hp_nam hl_ar (by rw [posLit_def, len_vBlock])
  | nomR c a =>
    dsimp only at hr
    cases h1 : T.cIdx c with
    | none => simp [h1] at hr
    | some ic =>
      simp only [h1, List.mem_singleton] at hr; subst hr
      refine ⟨hp_eq hr_ar.1 (by simp [len_vBlock, len_indVec, nodeAr_def]; omega),
        fun l hl => ?_⟩
      have hl_ar := hr_ar.2 l hl
      simp only [List.mem_singleton] at hl; subst hl
      dsimp only [posLit_def]
      exact hp_con _ (by have := ic.isLt; omega) hl_ar
        (by simp [posLit_def, len_vBlock, nodeAr_def])
  | roleSub _ _ => simp at hr
  | nomL a c =>
    dsimp only at hr
    cases h1 : T.cIdx c with
    | none => simp [h1] at hr
    | some ic =>
      simp only [h1, List.mem_singleton] at hr; subst hr
      exact ⟨hp_con _ (by have := ic.isLt; omega) hr_ar.1 (by simp [len_indVec]),
        fun _ hl => by cases hl⟩

theorem pred_cqFiltRules (T : HornALCHOIQTBox) (uq : UCQ) (f SR B_pred M : ℕ)
    (hcq_len : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ 3 * M)
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      (sub ≤ max T.concepts.length (max T.roles.length uq.length) ∨
        ∃ qIdx i j, qIdx < uq.length ∧ i < 3 * M ∧ j < 3 * M ∧
          sub = Nat.pair qIdx (Nat.pair i j)) →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {r : DatalogRule}
    (hr : r ∈ (List.finRange uq.length).flatMap fun qIdx => cqFiltRules T f qIdx.val (uq.get qIdx))
    (hr_ar : r.head.args.length ≤ SR ∧ ∀ l ∈ r.body, l.atom.args.length ≤ SR) :
    (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred := by
  have hp_bot : ∀ (args : List Term), args.length ≤ SR → args.length = 0 →
      (encPredSym (pBot f)).length ≤ B_pred :=
    fun _ hl har => by
      rw [pBot_def]; exact hrew_pred 10 0 _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_rtr : ∀ jr (args : List Term), jr < T.roles.length → args.length ≤ SR →
      args.length = 2 * coAr T.concepts.length T.roles.length →
      (encPredSym (pRoleTr f T.concepts.length T.roles.length jr)).length ≤ B_pred :=
    fun _ _ _ hl har => by
      rw [pRoleTr_def]; exact hrew_pred 11 _ _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_ca : ∀ (args : List Term), args.length ≤ SR →
      args.length = coAr T.concepts.length T.roles.length →
      (encPredSym (pCOActive f T.concepts.length T.roles.length)).length ≤ B_pred :=
    fun _ hl har => by
      rw [pCOActive_def]; exact hrew_pred 12 0 _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_cc : ∀ ic (args : List Term), ic < T.concepts.length → args.length ≤ SR →
      args.length = coAr T.concepts.length T.roles.length →
      (encPredSym (pConceptCO f T.concepts.length T.roles.length ic)).length ≤ B_pred :=
    fun _ _ _ hl har => by
      rw [pConceptCO_def]; exact hrew_pred 13 _ _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_cr : ∀ jr (args : List Term), jr < T.roles.length → args.length ≤ SR →
      args.length = 2 * coAr T.concepts.length T.roles.length →
      (encPredSym (pRoleCO f T.concepts.length T.roles.length jr)).length ≤ B_pred :=
    fun _ _ _ hl har => by
      rw [pRoleCO_def]; exact hrew_pred 14 _ _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_ceq : ∀ (args : List Term), args.length ≤ SR →
      args.length = 2 * coAr T.concepts.length T.roles.length →
      (encPredSym (pCOEq f T.concepts.length T.roles.length)).length ≤ B_pred :=
    fun _ hl har => by
      rw [pCOEq_def]; exact hrew_pred 15 0 _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_match : ∀ qIdx L (args : List Term), qIdx < uq.length → args.length ≤ SR →
      args.length = L * coAr T.concepts.length T.roles.length →
      (encPredSym (pMatch f T.concepts.length T.roles.length qIdx L)).length ≤ B_pred :=
    fun _ _ _ _ hl har => by
      rw [pMatch_def]; exact hrew_pred 16 _ _ (by omega) (har ▸ hl) (Or.inl (by omega))
  have hp_fe : ∀ qIdx i j L (args : List Term), qIdx < uq.length → i < 3 * M → j < 3 * M →
      args.length ≤ SR → args.length = L * coAr T.concepts.length T.roles.length →
      (encPredSym (pFiltEdge f T.concepts.length T.roles.length qIdx i j L)).length ≤ B_pred :=
    fun _ _ _ _ _ hq hi hj hl har => by
      rw [pFiltEdge_def]
      exact hrew_pred 17 _ _ (by omega) (har ▸ hl) (Or.inr ⟨_, _, _, hq, hi, hj, rfl⟩)
  have hp_feq : ∀ qIdx i j L (args : List Term), qIdx < uq.length → i < 3 * M → j < 3 * M →
      args.length ≤ SR → args.length = L * coAr T.concepts.length T.roles.length →
      (encPredSym (pFiltEq f T.concepts.length T.roles.length qIdx i j L)).length ≤ B_pred :=
    fun _ _ _ _ _ hq hi hj hl har => by
      rw [pFiltEq_def]
      exact hrew_pred 18 _ _ (by omega) (har ▸ hl) (Or.inr ⟨_, _, _, hq, hi, hj, rfl⟩)
  have hp_fr : ∀ qIdx i j L (args : List Term), qIdx < uq.length → i < 3 * M → j < 3 * M →
      args.length ≤ SR → args.length = L * coAr T.concepts.length T.roles.length →
      (encPredSym (pFiltReach f T.concepts.length T.roles.length qIdx i j L)).length ≤ B_pred :=
    fun _ _ _ _ _ hq hi hj hl har => by
      rw [pFiltReach_def]
      exact hrew_pred 19 _ _ (by omega) (har ▸ hl) (Or.inr ⟨_, _, _, hq, hi, hj, rfl⟩)
  have hp_fbad : ∀ qIdx L (args : List Term), qIdx < uq.length → args.length ≤ SR →
      args.length = L * coAr T.concepts.length T.roles.length →
      (encPredSym (pFiltBad f T.concepts.length T.roles.length qIdx L)).length ≤ B_pred :=
    fun _ _ _ _ hl har => by
      rw [pFiltBad_def]; exact hrew_pred 20 _ _ (by omega) (har ▸ hl) (Or.inl (by omega))
  simp only [List.mem_flatMap] at hr
  obtain ⟨qIdx, _, hr⟩ := hr
  have hL3M : uq[qIdx.val].terms.length ≤ 3 * M := by
    have := hcq_len _ (List.getElem_mem qIdx.isLt); omega
  simp only [cqFiltRules_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_map, List.get_eq_getElem] at hr
  rcases hr with ((((((((((((rfl | ⟨a, _, hax⟩) | ⟨i, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) |
    ⟨i, _, j, _, l', _, rfl⟩) | ⟨i, _, j, _, l', _, rfl⟩) |
    ⟨i, _, j, _, l', _, n', _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, l', _, rfl⟩) |
    ⟨i, _, j, _, l', _, rfl⟩) | ⟨i, _, j, _, l', _, rfl⟩) | ⟨i, _, rfl⟩) |
    ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, l', _, n', _, rfl⟩
  · refine ⟨hp_match _ _ _ qIdx.isLt hr_ar.1 (by simp [len_cqMatchTuple]), fun l hl => ?_⟩
    have hl_ar : l.atom.args.length ≤ SR := hr_ar.2 l hl
    simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
    rcases hl with ⟨i, _, rfl⟩ | ⟨a, _, heq⟩
    · dsimp only [posLit_def] at hl_ar ⊢
      exact hp_ca _ hl_ar (by simp [len_cqMatchSlot])
    · cases a with
      | top _ => simp at heq
      | bot _ =>
        simp only [Option.some.injEq] at heq; rw [← heq] at hl_ar ⊢
        exact hp_bot _ hl_ar (by simp [posLit_def])
      | concept c' t =>
        dsimp only at heq
        cases hi : uq[qIdx.val].terms.finIdxOf? t with
        | none => simp [hi] at heq
        | some idx =>
          cases hci : T.cIdx c' with
          | none => simp [hi, hci] at heq
          | some ic =>
            simp only [hi, hci, Option.some.injEq] at heq; rw [← heq] at hl_ar ⊢
            dsimp only [posLit_def] at hl_ar ⊢
            exact hp_cc _ _ ic.isLt hl_ar (by simp [len_cqMatchSlot])
      | role r' t₁ t₂ =>
        dsimp only at heq
        cases hi₁ : uq[qIdx.val].terms.finIdxOf? t₁ with
        | none => simp [hi₁] at heq
        | some i₁ =>
          cases hi₂ : uq[qIdx.val].terms.finIdxOf? t₂ with
          | none => simp [hi₁, hi₂] at heq
          | some i₂ =>
            cases hrj : T.rIdx r' with
            | none => simp [hi₁, hi₂, hrj] at heq
            | some jr =>
              simp only [hi₁, hi₂, hrj, Option.some.injEq] at heq; rw [← heq] at hl_ar ⊢
              dsimp only [posLit_def] at hl_ar ⊢
              exact hp_cr _ _ jr.isLt hl_ar (by simp [len_cqMatchSlot]; omega)
  · cases a with
    | top _ | bot _ | concept _ _ => simp at hax
    | role r' t₁ t₂ =>
      dsimp only at hax
      cases hi₁ : uq[qIdx.val].terms.finIdxOf? t₁ with
      | none => simp [hi₁] at hax
      | some i₁ =>
        cases hi₂ : uq[qIdx.val].terms.finIdxOf? t₂ with
        | none => simp [hi₁, hi₂] at hax
        | some i₂ =>
          cases hrj : T.rIdx r' with
          | none => simp [hi₁, hi₂, hrj] at hax
          | some jr =>
            simp only [hi₁, hi₂, hrj, List.mem_cons, List.not_mem_nil, or_false] at hax
            have hi₁' : i₁.val < 3 * M := Nat.lt_of_lt_of_le i₁.isLt hL3M
            have hi₂' : i₂.val < 3 * M := Nat.lt_of_lt_of_le i₂.isLt hL3M
            rcases hax with hax | hax <;> rw [hax] at hr_ar ⊢ <;> refine ⟨?_, fun l hl => ?_⟩
            · exact hp_fe _ _ _ _ _ qIdx.isLt hi₁' hi₂' hr_ar.1 (by simp [len_matchAllVars])
            · have hl_ar := hr_ar.2 l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl
              · exact hp_match _ _ _ qIdx.isLt hl_ar (by simp [posLit_def, len_matchAllVars])
              · exact hp_rtr _ _ jr.isLt hl_ar (by simp [posLit_def, len_matchSlot]; omega)
              · exact hp_rtr _ _ (T.invFin jr).isLt hl_ar
                  (by simp [negLit_def, len_matchSlot]; omega)
            · exact hp_fe _ _ _ _ _ qIdx.isLt hi₂' hi₁' hr_ar.1 (by simp [len_matchAllVars])
            · have hl_ar := hr_ar.2 l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl
              · exact hp_match _ _ _ qIdx.isLt hl_ar (by simp [posLit_def, len_matchAllVars])
              · exact hp_rtr _ _ (T.invFin jr).isLt hl_ar
                  (by simp [posLit_def, len_matchSlot]; omega)
              · exact hp_rtr _ _ jr.isLt hl_ar (by simp [negLit_def, len_matchSlot]; omega)
  all_goals
    have hi_lt := i.isLt; (try have hj_lt := j.isLt)
    (try have hl'_lt := l'.isLt); (try have hn'_lt := n'.isLt)
    refine ⟨?_, fun l hl => ?_⟩
  all_goals try
    have hl_ar : l.atom.args.length ≤ SR := hr_ar.2 l hl
    dsimp only [posLit_def, negLit_def] at hl hl_ar
    repeat' rw [List.mem_cons] at hl
    repeat' (rcases hl with rfl | hl)
  all_goals
    dsimp only [posLit_def, negLit_def]
    first
    | ((with_reducible apply hp_ceq); exact hl_ar; simp [len_matchSlot]; omega)
    | ((with_reducible apply hp_match); exact qIdx.isLt; exact hl_ar; simp [len_matchAllVars])
    | ((with_reducible apply hp_fe); exact qIdx.isLt; omega; omega; exact hl_ar;
        simp [len_matchAllVars])
    | ((with_reducible apply hp_feq); exact qIdx.isLt; omega; omega;
        (first | exact hl_ar | exact hr_ar.1); simp [len_matchAllVars])
    | ((with_reducible apply hp_fr); exact qIdx.isLt; omega; omega;
        (first | exact hl_ar | exact hr_ar.1); simp [len_matchAllVars])
    | ((with_reducible apply hp_fbad); exact qIdx.isLt; exact hr_ar.1; simp [len_matchAllVars])

theorem pred_ansRules (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (f SR B_pred : ℕ)
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      sub ≤ max T.concepts.length (max T.roles.length uq.length) →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred)
    {r : DatalogRule} (hr : r ∈ ansRules T uq freeVars f)
    (hr_ar : r.head.args.length ≤ SR ∧ ∀ l ∈ r.body, l.atom.args.length ≤ SR) :
    (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred := by
  have hp_ans : ∀ (a : List Term), a.length = freeVars.length → a.length ≤ SR →
      (encPredSym (pAns f freeVars.length)).length ≤ B_pred := fun _ har hl => by
    rw [pAns_def]; exact hrew_pred 21 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_bot : ∀ (a : List Term), a.length = 0 → a.length ≤ SR →
      (encPredSym (pBot f)).length ≤ B_pred := fun _ har hl => by
    rw [pBot_def]; exact hrew_pred 10 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_nam : ∀ (a : List Term), a.length = nodeAr T.concepts.length → a.length ≤ SR →
      (encPredSym (pNamed f T.concepts.length)).length ≤ B_pred := fun _ har hl => by
    rw [pNamed_def]; exact hrew_pred 5 0 _ (by omega) (har ▸ hl) (by omega)
  have hp_match : ∀ qIdx L (a : List Term), qIdx < uq.length →
      a.length = L * coAr T.concepts.length T.roles.length → a.length ≤ SR →
      (encPredSym (pMatch f T.concepts.length T.roles.length qIdx L)).length ≤ B_pred :=
    fun _ _ _ hq har hl => by
      rw [pMatch_def]; exact hrew_pred 16 _ _ (by omega) (har ▸ hl) (by omega)
  have hp_fbad : ∀ qIdx L (a : List Term), qIdx < uq.length →
      a.length = L * coAr T.concepts.length T.roles.length → a.length ≤ SR →
      (encPredSym (pFiltBad f T.concepts.length T.roles.length qIdx L)).length ≤ B_pred :=
    fun _ _ _ hq har hl => by
      rw [pFiltBad_def]; exact hrew_pred 20 _ _ (by omega) (har ▸ hl) (by omega)
  simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨qIdx, _, rfl⟩
  · refine ⟨hp_ans _ (by simp) hr_ar.1, fun l hl => ?_⟩
    have hl_ar : l.atom.args.length ≤ SR := hr_ar.2 l hl
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨v, _, rfl⟩
    · exact hp_bot _ (by simp [posLit_def]) hl_ar
    · exact hp_nam _ (by simp [posLit_def, len_indVec]) hl_ar
  · refine ⟨hp_ans _ (by simp) hr_ar.1, fun l hl => ?_⟩
    have hl_ar : l.atom.args.length ≤ SR := hr_ar.2 l hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
    rcases hl with (rfl | rfl) | ⟨v, _, rfl⟩
    · exact hp_match _ _ _ qIdx.isLt (by simp [posLit_def, len_cqMatchTuple]) hl_ar
    · exact hp_fbad _ _ _ qIdx.isLt (by simp [negLit_def, len_cqMatchTuple]) hl_ar
    · exact hp_nam _ (by simp [posLit_def, len_indVec]) hl_ar

theorem termVar_satCoreRules (T : HornALCHOIQTBox) (f M : ℕ)
    (hm_len : T.concepts.length ≤ M) (hk_len : T.roles.length ≤ M)
    {r : DatalogRule} (hr : r ∈ satCoreRules T f) :
    (∀ v, Term.var v ∈ r.head.args → v ≤ 20 * M + 40) ∧
    ∀ l ∈ r.body, ∀ v, Term.var v ∈ l.atom.args → v ≤ 20 * M + 40 := by
  have hN_le : nodeAr T.concepts.length ≤ M + 2 := by rw [nodeAr_def]; omega
  have hinv_le : ∀ {base v}, Term.var v ∈ invRoleVars T base → v < base + T.roles.length := by
    intro base v hv
    simp only [invRoleVars_def, List.mem_map] at hv
    obtain ⟨j, _, heq⟩ := hv; cases heq; exact Nat.add_lt_add_left (T.invFin j).isLt base
  simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) |
    (rfl | rfl)) | ⟨jr, _, ic, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨ic, _, rfl⟩) |
    ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | (rfl | rfl))
  all_goals refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
  all_goals try
    dsimp only [posLit_def] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    repeat' (obtain hl | hl := (hl : _ ∨ _))
    all_goals subst hl
  all_goals
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    repeat' (obtain hv | hv := (hv : _ ∨ _))
  all_goals first
    | (have := var_lt_of_indVec hv; cases this; omega)
    | (have := var_le_vBlock hv; omega)
    | (have := var_le_vBlock (var_lt_of_set hv); omega)
    | (have := var_le_vBlock (var_lt_of_set (var_lt_of_anonVec hv)); omega)
    | (have := hinv_le hv; omega)
    | (cases (hv : Term.var _ = Term.var _); omega)
    | (simp only [cList_def, List.mem_map] at hv; obtain ⟨_, _, hc⟩ := hv; cases hc)

theorem termVar_satAxiomRules (T : HornALCHOIQTBox) (f M : ℕ)
    (hm_len : T.concepts.length ≤ M) (hk_len : T.roles.length ≤ M)
    {r : DatalogRule} (hr : r ∈ satAxiomRules T f) :
    (∀ v, Term.var v ∈ r.head.args → v ≤ 20 * M + 40) ∧
    ∀ l ∈ r.body, ∀ v, Term.var v ∈ l.atom.args → v ≤ 20 * M + 40 := by
  have hN_le : nodeAr T.concepts.length ≤ M + 2 := by rw [nodeAr_def]; omega
  simp only [satAxiomRules_def, List.mem_flatMap] at hr
  obtain ⟨ax, _, hr⟩ := hr
  cases ax with
  | conj lhs rhs =>
    cases rhs with
    | some d =>
      dsimp only at hr
      rcases hd : T.cIdx d with _ | _
      · simp [hd] at hr
      · simp only [hd, List.mem_singleton] at hr; subst hr
        refine ⟨fun v hv => by have := var_le_vBlock hv; omega, fun l hl v hv => ?_⟩
        simp only [List.mem_cons, List.mem_filterMap] at hl
        rcases hl with rfl | ⟨c, _, heq⟩
        · have := var_le_vBlock hv; omega
        · cases hci : T.cIdx c <;> simp only [hci, Option.map_none, Option.map_some] at heq
          · cases heq
          · simp only [Option.some.injEq] at heq; rw [← heq] at hv
            have := var_le_vBlock hv; omega
    | none =>
      simp only [List.mem_singleton] at hr; subst hr
      refine ⟨fun _ hv => (by cases hv), fun l hl v hv => ?_⟩
      simp only [List.mem_cons, List.mem_filterMap] at hl
      rcases hl with rfl | ⟨c, _, heq⟩
      · have := var_le_vBlock hv; omega
      · cases hci : T.cIdx c <;> simp only [hci, Option.map_none, Option.map_some] at heq
        · cases heq
        · simp only [Option.some.injEq] at heq; rw [← heq] at hv
          have := var_le_vBlock hv; omega
  | exR c r0 d =>
    dsimp only at hr
    rcases h1 : T.cIdx c with _ | _ <;> [simp [h1] at hr; skip]
    rcases h2 : T.rIdx r0 with _ | _ <;> [simp [h1, h2] at hr; skip]
    rcases h3 : T.cIdx d with _ | _ <;> [simp [h1, h2, h3] at hr; skip]
    simp only [h1, h2, h3, List.mem_singleton] at hr; subst hr
    refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
    · simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · simp only [cList_def, List.mem_map] at hv; obtain ⟨_, _, hc⟩ := hv; cases hc
      · have := var_le_vBlock hv; omega
      · have h2' := var_lt_of_anonVec hv
        simp only [cList_def, List.mem_map] at h2'; obtain ⟨_, _, hc⟩ := h2'; cases hc
    · simp only [List.mem_singleton] at hl; subst hl; have := var_le_vBlock hv; omega
  | exL r0 c d =>
    dsimp only at hr
    rcases h1 : T.rIdx r0 with _ | _ <;> [simp [h1] at hr; skip]
    rcases h2 : T.cIdx c with _ | _ <;> [simp [h1, h2] at hr; skip]
    rcases h3 : T.cIdx d with _ | _ <;> [simp [h1, h2, h3] at hr; skip]
    simp only [h1, h2, h3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
    · have := var_le_vBlock hv; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, posLit_def] at hl
      rcases hl with rfl | rfl
      · rcases List.mem_append.mp hv with h | h <;> have := var_le_vBlock h <;> omega
      · have := var_le_vBlock hv; omega
    · simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · have := var_le_vBlock (var_lt_of_set hv); omega
      · have := var_le_vBlock hv; omega
      · have := var_le_vBlock (var_lt_of_set (var_lt_of_anonVec hv)); omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, posLit_def] at hl
      rcases hl with rfl | rfl
      · have := var_le_vBlock hv; omega
      · simp only [List.mem_append] at hv
        rcases hv with (hv | hv) | hv
        · have := var_le_vBlock (var_lt_of_set hv); omega
        · have := var_le_vBlock hv; omega
        · have := var_le_vBlock (var_lt_of_anonVec hv); omega
  | func c r0 d =>
    dsimp only at hr
    rcases h1 : T.cIdx c with _ | _ <;> [simp [h1] at hr; skip]
    rcases h2 : T.rIdx r0 with _ | _ <;> [simp [h1, h2] at hr; skip]
    rcases h3 : T.cIdx d with _ | _ <;> [simp [h1, h2, h3] at hr; skip]
    simp only [h1, h2, h3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl) | ⟨ie, _, rfl⟩) | ⟨js, _, rfl⟩) |
      ⟨ie, _, rfl⟩
    all_goals refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
    all_goals try
      dsimp only [posLit_def] at hl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      repeat' (obtain hl | hl := (hl : _ ∨ _))
      all_goals (try subst hl)
    all_goals try
      simp only [List.mem_append] at hv
      repeat' (obtain hv | hv := (hv : _ ∨ _))
    all_goals first
      | (have := var_le_vBlock hv; omega)
      | (have := var_le_vBlock (var_lt_of_set hv); omega)
      | (have := var_le_vBlock (var_lt_of_set (var_lt_of_set hv)); omega)
      | (have := var_le_vBlock (var_lt_of_anonVec hv); omega)
      | (have := var_le_vBlock (var_lt_of_set (var_lt_of_anonVec hv)); omega)
      | (simp only [maxLits_def, List.mem_map] at hl; obtain ⟨⟨⟨x, y⟩, z⟩, hxyz, rfl⟩ := hl
         have hz := List.of_mem_zip hxyz; have hxy := List.of_mem_zip hz.1
         simp only [posLit_def, List.mem_cons, List.not_mem_nil, or_false] at hv
         rcases hv with rfl | rfl | rfl
         · first | (have := var_le_vBlock (var_lt_of_set hxy.1); omega)
                 | (have := var_le_vBlock hxy.1; omega)
         · first | (have := var_le_vBlock (var_lt_of_set hxy.2); omega)
                 | (have := var_le_vBlock hxy.2; omega)
                 | (rw [List.mem_map] at hxy; obtain ⟨j, _, hj⟩ := hxy.2
                    split_ifs at hj; cases hj
                    have := (T.invFin j).isLt; omega)
         · have := var_le_vBlock hz.2; omega)
  | nomR c a =>
    dsimp only at hr
    rcases h1 : T.cIdx c with _ | _ <;> [simp [h1] at hr; skip]
    simp only [h1, List.mem_singleton] at hr; subst hr
    refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
    · rcases List.mem_append.mp hv with h | h
      · have := var_le_vBlock h; omega
      · cases var_lt_of_indVec h
    · simp only [List.mem_singleton] at hl; subst hl; have := var_le_vBlock hv; omega
  | roleSub _ _ => simp at hr
  | nomL a c =>
    dsimp only at hr
    rcases h1 : T.cIdx c with _ | _ <;> [simp [h1] at hr; skip]
    simp only [h1, List.mem_singleton] at hr; subst hr
    exact ⟨fun v hv => (by cases var_lt_of_indVec hv), fun _ hl _ _ => by cases hl⟩

theorem termVar_stratum1Rules (T : HornALCHOIQTBox) (f M : ℕ)
    (hm_len : T.concepts.length ≤ M) (hk_len : T.roles.length ≤ M)
    {r : DatalogRule} (hr : r ∈ stratum1Rules T f) :
    (∀ v, Term.var v ∈ r.head.args → v ≤ 20 * M + 40) ∧
    ∀ l ∈ r.body, ∀ v, Term.var v ∈ l.atom.args → v ≤ 20 * M + 40 := by
  have hN_le : nodeAr T.concepts.length ≤ M + 2 := by rw [nodeAr_def]; omega
  have hE_le : coAr T.concepts.length T.roles.length ≤ 2 * M + 4 := by
    rw [coAr_def]; omega
  simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((⟨jr, _, (rfl | rfl | rfl) | ⟨r0, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
    ⟨r0, _, rfl⟩) | ⟨ic, _, rfl | ⟨r0, _, rfl⟩⟩) | ⟨jr, _, rfl | rfl⟩) | (rfl | rfl))
  all_goals refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
  all_goals try
    dsimp only [posLit_def, negLit_def] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    repeat' (obtain hl | hl := (hl : _ ∨ _))
    all_goals subst hl
  all_goals
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    repeat' (obtain hv | hv := (hv : _ ∨ _))
  all_goals first
    | (have := var_le_vBlock hv; omega)
    | (have := var_le_vBlock (var_lt_of_coNamedVec hv); omega)
    | (have := var_le_vBlock (var_lt_of_anonVec hv); omega)
    | (have := var_le_vBlock (var_lt_of_set hv); omega)
    | (rcases var_lt_of_coAnonVec hv with h | h | h
       · have := var_le_vBlock h; omega
       · first
         | (have := var_le_vBlock h; omega)
         | (have h' := var_le_vBlock (var_lt_of_set h); omega)
       · first
         | (cases (h : Term.const _ = Term.var _))
         | (cases (h : Term.var _ = Term.var _); omega))
    | (cases (hv : Term.var _ = Term.var _); omega)

end Papers.arxiv_2203_09361
