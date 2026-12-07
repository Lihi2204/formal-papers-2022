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
import Papers.arxiv_2203_09361.HornALCHOIQRewritingBitAux
import Papers.arxiv_2203_09361.HornALCHOIQRewritingDefAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Length Rewriting Bounds for Horn-ALCHOIQ

Proves `hornALCHOIQProgFast_bitLength_poly_of_bounds` and `hornALCHOIQProgFast_bitLength_poly`,
bounding the binary bit-encoding length `(encDatalogProgram R).length` of the Datalog¬ rewriting
polynomially in the input bit-encoding length (`thm:alchoiq-rewriting`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private theorem sigListSize_def (sigList : List PredSym) :
    sigListSize sigList = sigList.foldr (fun p acc => p.arity + 1 + acc) 0 + 1 := rfl

private theorem Atom.size_def (a : Atom) : a.size = 1 + a.args.length := rfl

private theorem DatalogRule.size_def (r : DatalogRule) :
    r.size = r.head.size + r.body.foldr (fun l acc => l.atom.size + acc) 0 := rfl

private theorem DatalogProgram.size_def (R : DatalogProgram) :
    R.size = R.foldr (fun r acc => r.size + acc) 0 := rfl

private theorem ha_pred_of_rule_aux (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) (M SR B_pred : ℕ)
    (hcq_len : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ 3 * M)
    (hSR_bds : ∀ r ∈ hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++
        extraSeedRules T (rewFreshId T sigList),
      r.head.args.length ≤ SR ∧ ∀ l ∈ r.body, l.atom.args.length ≤ SR)
    (hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      (sub ≤ max T.concepts.length (max T.roles.length uq.length) ∨
        ∃ qIdx i j, qIdx < uq.length ∧ i < 3 * M ∧ j < 3 * M ∧
          sub = Nat.pair qIdx (Nat.pair i j)) →
      (encPredSym (rewPred (rewFreshId T sigList) cat sub ar)).length ≤ B_pred)
    (hcon_pred : ∀ c ∈ T.concepts, (encPredSym (conceptPred c)).length ≤ B_pred)
    (hrol_pred : ∀ r0 ∈ T.roles, (encPredSym (rolePred r0)).length ≤ B_pred) :
    ∀ r ∈ hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++
        extraSeedRules T (rewFreshId T sigList),
      (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred := by
  intro r hr
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  have hf_eq : rewFreshId T [⟨sigMaxId sigList, 0⟩] = f := rewFreshId_sigMax T sigList
  have hr_ar := hSR_bds r hr
  have hrew_direct : ∀ (a : Atom) (cat sub : ℕ), cat ≤ 21 → a.args.length ≤ SR →
      a.pred = rewPred f cat sub a.args.length →
      (sub ≤ max m (max k uq.length) ∨
        ∃ qIdx i j, qIdx < uq.length ∧ i < 3 * M ∧ j < 3 * M ∧
          sub = Nat.pair qIdx (Nat.pair i j)) →
      (encPredSym a.pred).length ≤ B_pred :=
    fun a cat sub hc har heq hs => by rw [heq]; exact hrew_pred cat sub a.args.length hc har hs
  simp only [List.mem_append, hornALCHOIQProg_def] at hr
  rw [hf_eq] at hr
  rcases hr with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr
  · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hr
    rcases hr with (((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨pos, hp, rfl⟩)
    all_goals refine ⟨?_, fun l hl => ?_⟩
    all_goals first
    | exact hrew_direct _ 0 0 (by omega) hr_ar.1 rfl (Or.inl (by omega))
    | exact hrew_direct _ 1 0 (by omega) hr_ar.1 rfl (Or.inl (by omega))
    | exact hrew_direct _ 2 0 (by omega) hr_ar.1 rfl (Or.inl (by omega))
    | exact hrew_direct _ 3 0 (by omega) hr_ar.1 (by
        dsimp only; rw [pAnonLe_def]; congr 1; simp [vBlock_def]; omega) (Or.inl (by omega))
    | exact absurd hl List.not_mem_nil
    | (simp only [bitGuards_def, List.mem_map, posLit_def] at hl; rcases hl with ⟨t, ht, rfl⟩
       exact hrew_direct _ 0 0 (by omega)
         (hr_ar.2 _ (by simp only [bitGuards_def, List.mem_map]; exact ⟨t, ht, rfl⟩))
         rfl (Or.inl (by omega)))
    | (simp only [List.mem_append, bitGuards_def, List.mem_map, posLit_def] at hl
       rcases hl with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
       all_goals
         refine hrew_direct _ 0 0 (by omega) (hr_ar.2 _ ?_) rfl (Or.inl (by omega))
         simp only [List.mem_append, bitGuards_def, List.mem_map]
         first | exact Or.inl (Or.inl ⟨t, ht, rfl⟩) | exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
               | exact Or.inr ⟨t, ht, rfl⟩)
  · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨c, _, rfl | rfl⟩ | ⟨p, hp, pos, hpos, _⟩
    · exact ⟨hrew_direct _ 4 0 (by omega) hr_ar.1
        (by simp [pActive_def, indVec_def, nodeAr_def, Nat.add_assoc])
        (Or.inl (by omega)), fun _ hl => by cases hl⟩
    · exact ⟨hrew_direct _ 5 0 (by omega) hr_ar.1
        (by simp [pNamed_def, indVec_def, nodeAr_def, Nat.add_assoc])
        (Or.inl (by omega)), fun _ hl => by cases hl⟩
    · subst hp; simp at hpos
  · exact pred_satCoreRules T f SR B_pred hcon_pred hrol_pred
      (fun cat sub ar hc har hs => hrew_pred cat sub ar hc har (Or.inl (by omega))) hr hr_ar
  · exact pred_satAxiomRules T f SR B_pred
      (fun cat sub ar hc har hs => hrew_pred cat sub ar hc har (Or.inl (by omega))) hr hr_ar
  · exact pred_stratum1Rules T f SR B_pred
      (fun cat sub ar hc har hs => hrew_pred cat sub ar hc har (Or.inl (by omega))) hr hr_ar
  · exact pred_cqFiltRules T uq f SR B_pred M hcq_len hrew_pred hr hr_ar
  · exact pred_ansRules T uq freeVars f SR B_pred
      (fun cat sub ar hc har hs => hrew_pred cat sub ar hc har (Or.inl hs)) hr hr_ar
  · simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hrew_direct _ 4 0 (by omega) hr_ar.1
        (by rw [pActive_def, len_indVec]) (Or.inl (by omega)), fun _ hl => by cases hl⟩
    · exact ⟨hrew_direct _ 5 0 (by omega) hr_ar.1
        (by rw [pNamed_def, len_indVec]) (Or.inl (by omega)), fun _ hl => by cases hl⟩

private theorem hv_cq_slot_aux (T : HornALCHOIQTBox) (uq : UCQ) (M B_max : ℕ)
    (hcq_len : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ 3 * M)
    (hcqv_enc : ∀ cq ∈ uq, ∀ t ∈ cq.terms, match t with
      | .var v => (encNat v).length ≤ B_max
      | .const c => (encNat c).length ≤ B_max)
    (hE_le : coAr T.concepts.length T.roles.length ≤ 2 * M + 4)
    {cq : CQ} (hq : cq ∈ uq) (i : Fin cq.terms.length) (v : ℕ)
    (hv : Term.var v ∈ cqMatchSlot cq T.concepts.length T.roles.length
      (cq.terms.length * coAr T.concepts.length T.roles.length) i) :
    v ≤ 10 * M ^ 2 + 20 * M + 40 ∨
    ∃ L fv, L ≤ 3 * M ∧ (encNat fv).length ≤ B_max ∧
      v = L * coAr T.concepts.length T.roles.length + fv := by
  have hL3 : cq.terms.length ≤ 3 * M := by have := hcq_len cq hq; omega
  dsimp only [cqMatchSlot_def] at hv
  cases hgi : cq.terms.get i with
  | const _ =>
    rw [hgi] at hv
    exact absurd (var_lt_of_indVec (var_lt_of_coNamedVec hv)) (by simp)
  | var fv =>
    rw [hgi] at hv; dsimp only at hv
    split_ifs at hv
    · have hlt := var_le_vBlock hv
      have hi_lt := i.isLt
      have hle : i.val * coAr T.concepts.length T.roles.length +
          coAr T.concepts.length T.roles.length ≤ (3 * M) * (2 * M + 4) := by
        calc i.val * coAr T.concepts.length T.roles.length + coAr T.concepts.length T.roles.length
            = (i.val + 1) * coAr T.concepts.length T.roles.length := by ring
          _ ≤ cq.terms.length * coAr T.concepts.length T.roles.length :=
            Nat.mul_le_mul_right _ hi_lt
          _ ≤ (3 * M) * (2 * M + 4) := Nat.mul_le_mul hL3 hE_le
      exact Or.inl (by nlinarith)
    · have heq := var_lt_of_indVec (var_lt_of_coNamedVec hv)
      cases heq
      have hfv := hcqv_enc cq hq (.var fv) (hgi ▸ List.get_mem cq.terms i)
      exact Or.inr ⟨cq.terms.length, fv, hL3, hfv, rfl⟩

private theorem ha_term_of_rule_aux (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) (M B_max B_term : ℕ)
    (hm_len : T.concepts.length ≤ M) (hk_len : T.roles.length ≤ M)
    (hcq_len : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ 3 * M)
    (hcqv_enc : ∀ cq ∈ uq, ∀ t ∈ cq.terms, match t with
      | .var v => (encNat v).length ≤ B_max
      | .const c => (encNat c).length ≤ B_max)
    (hfv_enc : ∀ v ∈ freeVars, (encNat v).length ≤ B_max)
    (hR_consts : (hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++
        extraSeedRules T (rewFreshId T sigList)).consts ⊆
      ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    (hterm_of_var_bound : ∀ t : Term,
      (∀ v, t = .var v →
        v ≤ 10 * M ^ 2 + 20 * M + 40 ∨
        (∃ L fv, L ≤ 3 * M ∧ (encNat fv).length ≤ B_max ∧
          v = L * coAr T.concepts.length T.roles.length + fv)) →
      (∀ c, t = .const c → c ∈ ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) →
      (encTerm t).length ≤ B_term) :
    ∀ r ∈ hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++
        extraSeedRules T (rewFreshId T sigList),
      (∀ t ∈ r.head.args, (encTerm t).length ≤ B_term) ∧
      ∀ l ∈ r.body, ∀ t ∈ l.atom.args, (encTerm t).length ≤ B_term := by
  intro r hr
  have hf_eq : rewFreshId T [⟨sigMaxId sigList, 0⟩] = rewFreshId T sigList :=
    rewFreshId_sigMax T sigList
  have hN_le : nodeAr T.concepts.length ≤ M + 2 := by rw [nodeAr_def]; omega
  have hE_le : coAr T.concepts.length T.roles.length ≤ 2 * M + 4 := by rw [coAr_def]; omega
  have hfold : ∀ (c : ℕ) (rs : DatalogProgram), r ∈ rs → c ∈ r.consts →
      c ∈ rs.foldr (fun x acc => x.consts ∪ acc) ∅ := by
    intro c rs hrs hcr; induction rs with
    | nil => cases hrs
    | cons x tl ih =>
      rcases List.mem_cons.mp hrs with rfl | htl
      · exact Finset.mem_union_left _ hcr
      · exact Finset.mem_union_right _ (ih htl)
  have hr_const : ∀ t ∈ r.head.args, ∀ c, t = .const c →
      c ∈ ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts := by
    intro t ht c htc; subst htc; apply hR_consts; rw [DatalogProgram.consts_def]
    refine hfold c _ hr ?_; rw [DatalogRule.consts_def]
    exact Finset.mem_union_left _ ((Atom.mem_consts_iff _ _).mpr ht)
  have hb_const : ∀ l ∈ r.body, ∀ t ∈ l.atom.args, ∀ c, t = .const c →
      c ∈ ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts := by
    intro l hl t ht c htc; subst htc; apply hR_consts; rw [DatalogProgram.consts_def]
    apply hfold c _ hr; rw [DatalogRule.consts_def]; refine Finset.mem_union_right _ ?_
    have hbody : ∀ (bs : List Literal), l ∈ bs → c ∈ l.atom.consts →
        c ∈ bs.foldr (fun x acc => x.atom.consts ∪ acc) ∅ := by
      intro bs hbs hcl; induction bs with
      | nil => cases hbs
      | cons x tl ih =>
        rcases List.mem_cons.mp hbs with rfl | htl
        · exact Finset.mem_union_left _ hcl
        · exact Finset.mem_union_right _ (ih htl)
    exact hbody r.body hl ((Atom.mem_consts_iff _ _).mpr ht)
  have hv_small_ok : (∀ v, Term.var v ∈ r.head.args → v ≤ 10 * M ^ 2 + 20 * M + 40) ∧
      (∀ l ∈ r.body, ∀ v, Term.var v ∈ l.atom.args → v ≤ 10 * M ^ 2 + 20 * M + 40) →
      (∀ t ∈ r.head.args, (encTerm t).length ≤ B_term) ∧
      ∀ l ∈ r.body, ∀ t ∈ l.atom.args, (encTerm t).length ≤ B_term := by
    rintro ⟨hvh, hvb⟩
    refine ⟨fun t ht => hterm_of_var_bound t (fun v hv => Or.inl (hvh v (hv ▸ ht)))
      (hr_const t ht), fun l hl t ht =>
      hterm_of_var_bound t (fun v hv => Or.inl (hvb l hl v (hv ▸ ht))) (hb_const l hl t ht)⟩
  simp only [List.mem_append, hornALCHOIQProg_def] at hr
  rw [hf_eq] at hr
  rcases hr with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr
  · apply hv_small_ok
    simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hr
    rcases hr with (((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨pos, hp, rfl⟩)
    all_goals try exact ⟨fun v hv => by simp at hv, fun _ hl _ _ => by cases hl⟩
    · refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
      · rw [List.mem_append] at hv
        rcases hv with h | h <;> (have := var_le_vBlock h; omega)
      · simp only [bitGuards_def, List.mem_map, posLit_def] at hl
        rcases hl with ⟨t, ht, rfl⟩; simp only [List.mem_singleton] at hv
        have := var_le_vBlock (hv ▸ ht); omega
    · refine ⟨fun v hv => ?_, fun l hl v hv => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with ((h | h) | h) | (h | h) | h
        all_goals try cases h
        all_goals (have := var_le_vBlock h; omega)
      · simp only [List.mem_append, bitGuards_def, List.mem_map] at hl
        rcases hl with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          simp only [posLit_def, List.mem_singleton] at hv <;>
          have := var_le_vBlock (hv ▸ ht) <;> omega
  · apply hv_small_ok
    simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨c, _, rfl | rfl⟩ | ⟨p, hp, pos, hpos, _⟩
    · refine ⟨fun v hv => (by cases var_lt_of_indVec hv), fun _ hl _ _ => by cases hl⟩
    · refine ⟨fun v hv => (by cases var_lt_of_indVec hv), fun _ hl _ _ => by cases hl⟩
    · subst hp; simp at hpos
  · apply hv_small_ok
    have hsub := termVar_satCoreRules T (rewFreshId T sigList) M hm_len hk_len hr
    exact ⟨fun v hv => (hsub.1 v hv).trans (by omega),
      fun l hl v hv => (hsub.2 l hl v hv).trans (by omega)⟩
  · apply hv_small_ok
    have hsub := termVar_satAxiomRules T (rewFreshId T sigList) M hm_len hk_len hr
    exact ⟨fun v hv => (hsub.1 v hv).trans (by omega),
      fun l hl v hv => (hsub.2 l hl v hv).trans (by omega)⟩
  · apply hv_small_ok
    have hsub := termVar_stratum1Rules T (rewFreshId T sigList) M hm_len hk_len hr
    exact ⟨fun v hv => (hsub.1 v hv).trans (by omega),
      fun l hl v hv => (hsub.2 l hl v hv).trans (by omega)⟩
  · simp only [List.mem_flatMap] at hr
    obtain ⟨qIdx, _, hr⟩ := hr
    set cq := uq.get qIdx
    have hcq_m := List.get_mem uq qIdx
    have hL3M : cq.terms.length ≤ 3 * M := by have := hcq_len cq hcq_m; omega
    have hV_le : ∀ v, Term.var v ∈ matchAllVars
        (coAr T.concepts.length T.roles.length) cq.terms.length →
        v ≤ 10 * M ^ 2 + 20 * M + 40 := by
      intro v hv; have hlt := var_le_vBlock hv
      have hle : cq.terms.length * coAr T.concepts.length T.roles.length ≤
          (3 * M) * (2 * M + 4) := Nat.mul_le_mul hL3M hE_le
      nlinarith
    have hVs_le : ∀ (i : Fin cq.terms.length) v,
        Term.var v ∈ matchSlot (coAr T.concepts.length T.roles.length) i.val →
        v ≤ 10 * M ^ 2 + 20 * M + 40 := by
      intro i v hv; have hlt := var_le_vBlock hv
      have hle : i.val * coAr T.concepts.length T.roles.length +
          coAr T.concepts.length T.roles.length ≤ (3 * M) * (2 * M + 4) := by
        calc i.val * coAr T.concepts.length T.roles.length + coAr T.concepts.length T.roles.length
            = (i.val + 1) * coAr T.concepts.length T.roles.length := by ring
          _ ≤ cq.terms.length * coAr T.concepts.length T.roles.length :=
            Nat.mul_le_mul_right _ i.isLt
          _ ≤ (3 * M) * (2 * M + 4) := Nat.mul_le_mul hL3M hE_le
      nlinarith
    simp only [cqFiltRules_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_map] at hr
    rcases hr with ((((((((((((rfl | ⟨a, _, hax⟩) | ⟨i, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) |
      ⟨i, _, j, _, l', _, rfl⟩) | ⟨i, _, j, _, l', _, rfl⟩) |
      ⟨i, _, j, _, l', _, n', _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, l', _, rfl⟩) |
      ⟨i, _, j, _, l', _, rfl⟩) | ⟨i, _, j, _, l', _, rfl⟩) | ⟨i, _, rfl⟩) |
      ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, l', _, n', _, rfl⟩
    · refine ⟨fun t ht => hterm_of_var_bound t (fun v hv => ?_) (hr_const t ht),
        fun l hl t ht => hterm_of_var_bound t (fun v hv => ?_) (hb_const l hl t ht)⟩
      · rw [hv] at ht; simp only [cqMatchTuple_def, List.mem_flatMap] at ht
        obtain ⟨i, _, hi⟩ := ht
        exact hv_cq_slot_aux T uq M B_max hcq_len hcqv_enc hE_le hcq_m i v hi
      · simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
        rcases hl with ⟨i, _, rfl⟩ | ⟨a, _, heq⟩
        · exact hv_cq_slot_aux T uq M B_max hcq_len hcqv_enc hE_le hcq_m i v (hv ▸ ht)
        · cases a with
          | top _ => simp at heq
          | bot _ => cases heq; cases ht
          | concept c' t' =>
            dsimp only at heq
            cases hi : cq.terms.finIdxOf? t' <;> cases hci : T.cIdx c' <;>
              simp only [hi, hci] at heq <;> cases heq
            exact hv_cq_slot_aux T uq M B_max hcq_len hcqv_enc hE_le hcq_m _ v (hv ▸ ht)
          | role r' t₁ t₂ =>
            dsimp only at heq
            cases hi₁ : cq.terms.finIdxOf? t₁ <;> cases hi₂ : cq.terms.finIdxOf? t₂ <;>
              cases hrj : T.rIdx r' <;> simp only [hi₁, hi₂, hrj] at heq <;> cases heq
            rcases List.mem_append.mp (hv ▸ ht) with h | h <;>
              exact hv_cq_slot_aux T uq M B_max hcq_len hcqv_enc hE_le hcq_m _ v h
    · cases a with
      | top _ | bot _ | concept _ _ => simp at hax
      | role r' t₁ t₂ =>
        dsimp only at hax
        cases hi₁ : cq.terms.finIdxOf? t₁ <;> cases hi₂ : cq.terms.finIdxOf? t₂ <;>
          cases hrj : T.rIdx r' <;> simp only [hi₁, hi₂, hrj] at hax <;>
          (try exact absurd hax List.not_mem_nil)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
        rcases hax with rfl | rfl <;> apply hv_small_ok <;>
          refine ⟨hV_le, fun l hl v hv => ?_⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl | rfl <;>
          first
            | exact hV_le v hv
            | (rcases List.mem_append.mp hv with h | h <;> exact hVs_le _ v h)
    all_goals apply hv_small_ok
    all_goals refine ⟨hV_le, fun l hl v hv => ?_⟩
    all_goals
      dsimp only [posLit_def, negLit_def] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      repeat' (obtain hl | hl := (hl : _ ∨ _))
      all_goals subst hl
      all_goals first
        | exact hV_le v hv
        | (rcases List.mem_append.mp hv with h | h <;> exact hVs_le _ v h)
  · simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨qIdx, _, rfl⟩
    · refine ⟨fun t ht => hterm_of_var_bound t (fun v hv => ?_) (hr_const t ht),
        fun l hl t ht => hterm_of_var_bound t (fun v hv => ?_) (hb_const l hl t ht)⟩
      · rw [hv] at ht; simp only [List.mem_map] at ht
        obtain ⟨fv, hfv, hveq⟩ := ht
        exact Or.inr ⟨0, fv, by omega, hfv_enc fv hfv,
          by have := Term.var.inj hveq; omega⟩
      · simp only [List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | ⟨fv, hfv, rfl⟩
        · cases ht
        · exact Or.inr ⟨0, fv, by omega, hfv_enc fv hfv,
            by have := Term.var.inj (var_lt_of_indVec (by
              dsimp only [posLit_def] at ht; exact hv ▸ ht)); omega⟩
    · set cq := uq.get qIdx
      have hcq_m := List.get_mem uq qIdx
      have hL3M : cq.terms.length ≤ 3 * M := by have := hcq_len cq hcq_m; omega
      refine ⟨fun t ht => hterm_of_var_bound t (fun v hv => ?_) (hr_const t ht),
        fun l hl t ht => hterm_of_var_bound t (fun v hv => ?_) (hb_const l hl t ht)⟩
      · rw [hv] at ht; simp only [List.mem_map] at ht
        obtain ⟨fv, hfv, hveq⟩ := ht
        exact Or.inr ⟨cq.terms.length, fv, hL3M, hfv_enc fv hfv, (Term.var.inj hveq).symm⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
        rcases hl with (rfl | rfl) | ⟨fv, hfv, rfl⟩
        · simp only [posLit_def, cqMatchTuple_def, List.mem_flatMap] at ht
          obtain ⟨i, _, hi⟩ := ht
          exact hv_cq_slot_aux T uq M B_max hcq_len hcqv_enc hE_le hcq_m i v (hv ▸ hi)
        · simp only [negLit_def, cqMatchTuple_def, List.mem_flatMap] at ht
          obtain ⟨i, _, hi⟩ := ht
          exact hv_cq_slot_aux T uq M B_max hcq_len hcqv_enc hE_le hcq_m i v (hv ▸ hi)
        · exact Or.inr ⟨cq.terms.length, fv, hL3M, hfv_enc fv hfv,
            (Term.var.inj (var_lt_of_indVec (by
              dsimp only [posLit_def] at ht; exact hv ▸ ht))).symm⟩
  · apply hv_small_ok
    simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> refine ⟨fun v hv => ?_, fun _ hl _ _ => by cases hl⟩ <;>
      [have := var_lt_of_indVec hv; have := var_lt_of_indVec hv] <;> cases this <;> omega

theorem hornALCHOIQProgFast_bitLength_poly_of_bounds (T : HornALCHOIQTBox) (uq : UCQ)
    (freeVars : List ℕ) (sigList : List PredSym) (M B_max : ℕ)
    (hM1 : 1 ≤ M) (hB1 : 1 ≤ B_max)
    (hm_len : T.concepts.length ≤ M) (hk_len : T.roles.length ≤ M)
    (hnom : T.nominals.card ≤ 2 * M)
    (_hax_len : T.axioms.length ≤ M)
    (_hlhs_len : ∀ ax ∈ T.axioms, match ax with | .conj lhs _ => lhs.length ≤ M | _ => True)
    (huq_len : uq.length ≤ M) (_huq_ccard : uq.consts.card ≤ 2 * M)
    (hcq_len : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ 3 * M)
    (hfv_len : freeVars.length ≤ M)
    (hsig_id : (encNat (sigMaxId sigList)).length ≤ B_max)
    (hc_enc : ∀ c ∈ T.concepts, (encNat c).length ≤ B_max)
    (hr_enc : ∀ r ∈ T.roles, (encNat r).length ≤ B_max)
    (hnom_enc : ∀ a ∈ T.nominals, (encNat a).length ≤ B_max)
    (hqc_enc : ∀ c ∈ uq.consts, (encNat c).length ≤ B_max)
    (hcqv_enc : ∀ cq ∈ uq, ∀ t ∈ cq.terms, match t with
      | .var v => (encNat v).length ≤ B_max
      | .const c => (encNat c).length ≤ B_max)
    (hfv_enc : ∀ v ∈ freeVars, (encNat v).length ≤ B_max)
    (hT_size : T.size ≤ 3 * M ^ 2) (huq_size : uq.size ≤ 5 * M ^ 2 + 2) :
    let f := rewFreshId T sigList
    let R := hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩] ++ extraSeedRules T f
    (encDatalogProgram R).length ≤ 10 ^ 39 * (M + B_max) ^ 45 := by
  intro f R
  set B := M + B_max
  have hB2 : 2 ≤ B := by omega
  have hMB : M ≤ B := by omega
  have hBB : B_max ≤ B := by omega
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  set E := coAr m k
  have hmB : m ≤ M := hm_len
  have hkB : k ≤ M := hk_len
  have hN_le : N ≤ M + 2 := by dsimp [N, nodeAr_def]; omega
  have hE_le : E ≤ 2 * M + 4 := by dsimp [E, coAr_def]; omega
  -- 1. Bound R.size via hornALCHOIQProg_size_poly
  have hf_eq : rewFreshId T [⟨sigMaxId sigList, 0⟩] = f := rewFreshId_sigMax T sigList
  set R0 := hornALCHOIQProg T uq freeVars [⟨sigMaxId sigList, 0⟩]
  have hR_eq : R = R0 ++ extraSeedRules T f := rfl
  set S := T.size + uq.size + freeVars.length + sigListSize [⟨sigMaxId sigList, 0⟩]
  have hsig_s : sigListSize [⟨sigMaxId sigList, 0⟩] = 2 := by simp [sigListSize_def]
  have hS_le : S ≤ 13 * M ^ 2 := by
    dsimp [S]; rw [hsig_s]
    have h1 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
    have h2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega); nlinarith
  have hR0_size : R0.size ≤ 5000 * S ^ 7 := hornALCHOIQProg_size_poly T uq freeVars _
  have hS7_le : S ^ 7 ≤ 13 ^ 7 * B ^ 14 := by
    have h1 : S ≤ 13 * B ^ 2 := hS_le.trans (Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hMB 2))
    calc S ^ 7 ≤ (13 * B ^ 2) ^ 7 := Nat.pow_le_pow_left h1 7
      _ = 13 ^ 7 * (B ^ 2) ^ 7 := by ring
      _ = 13 ^ 7 * B ^ 14 := by rw [← pow_mul]
  have hR0_B14 : R0.size ≤ 4 * 10 ^ 11 * B ^ 14 := by
    have hconst : 5000 * 13 ^ 7 ≤ 4 * 10 ^ 11 := by decide
    calc R0.size ≤ 5000 * S ^ 7 := hR0_size
      _ ≤ 5000 * (13 ^ 7 * B ^ 14) := Nat.mul_le_mul_left _ hS7_le
      _ = (5000 * 13 ^ 7) * B ^ 14 := by ring
      _ ≤ 4 * 10 ^ 11 * B ^ 14 := Nat.mul_le_mul_right _ hconst
  have hEx_size : (extraSeedRules T f).size ≤ 8 * B := by
    simp only [extraSeedRules_def, DatalogProgram.size_def, List.foldr_cons, List.foldr_nil,
      DatalogRule.size_def, Atom.size_def, indVec_def, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate]; omega
  have hB14_ge : B ≤ B ^ 14 := Nat.le_self_pow (by decide) B
  have hR_size : R.size ≤ 5 * 10 ^ 11 * B ^ 14 := by
    have hfold : ∀ (a : DatalogProgram) (init : ℕ),
        a.foldr (fun r acc => r.size + acc) init = a.size + init := by
      intro a init; induction a with
      | nil => simp [DatalogProgram.size_def]
      | cons r' tl ih => simp only [DatalogProgram.size_def, List.foldr_cons] at ih ⊢; omega
    have happ : R.size = R0.size + (extraSeedRules T f).size := by
      dsimp only [R]; rw [DatalogProgram.size_def, List.foldr_append]; exact hfold R0 _
    omega
  set SR := R.size
  have hSR_bds := prog_size_bounds R
  have hf_enc : (encNat f).length ≤ B_max + 8 := by
    rw [← hf_eq]; exact rewFreshId_encNat_le T sigList B_max hsig_id hc_enc hr_enc
  set B_pred := 50 * B + 23 + SR
  have hrew_pred : ∀ cat sub ar, cat ≤ 21 → ar ≤ SR →
      (sub ≤ max m (max k uq.length) ∨
        ∃ qIdx i j, qIdx < uq.length ∧ i < 3 * M ∧ j < 3 * M ∧
          sub = Nat.pair qIdx (Nat.pair i j)) →
      (encPredSym (rewPred f cat sub ar)).length ≤ B_pred := by
    intro cat sub ar hcat har hsub
    have hcat_e : (encNat cat).length ≤ 5 := by
      have : cat < 2 ^ 5 := by omega
      rw [encNat_bits_length]; exact bits_length_le_of_lt_two_pow this
    have hsub_e : (encNat sub).length ≤ 12 * B := by
      rcases hsub with hs | ⟨qIdx, i, j, hq, hi, hj, rfl⟩
      · exact (encNat_le_self sub).trans (by omega)
      · have hq_e := (encNat_le_self qIdx).trans (by omega : qIdx ≤ M)
        have hi_e := (encNat_le_self i).trans (by omega : i ≤ 3 * M)
        have hj_e := (encNat_le_self j).trans (by omega : j ≤ 3 * M)
        have hp1 := encNat_pair_le i j; have hp2 := encNat_pair_le qIdx (Nat.pair i j); omega
    have hpair_e := encNat_pair_le cat sub
    have hadd_e := encNat_add_le f (Nat.pair cat sub)
    have har_e : (encNat ar).length ≤ SR := encNat_le_self ar |>.trans har
    simp only [encPredSym_length_eq, rewPred_def]; omega
  have hcon_pred : ∀ c ∈ T.concepts, (encPredSym (conceptPred c)).length ≤ B_pred := by
    intro c hc; simp only [encPredSym_length_eq, conceptPred_def]
    have h1 := hc_enc c hc; have h2 : (encNat 1).length = 1 := by decide
    omega
  have hrol_pred : ∀ r0 ∈ T.roles, (encPredSym (rolePred r0)).length ≤ B_pred := by
    intro r0 hr0; simp only [encPredSym_length_eq, rolePred_def]
    have h1 := hr_enc r0 hr0; have h2 : (encNat 2).length = 2 := by decide
    omega
  have ha_pred_of_rule := ha_pred_of_rule_aux T uq freeVars sigList M SR B_pred
    hcq_len hSR_bds.2.2 hrew_pred hcon_pred hrol_pred
  -- 4. Bound (encTerm t).length for all terms in R
  set B_term := 100 * B ^ 2 + 1
  have hB_le_B2 : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hM2_le_B2 : M ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hMB 2
  have h1_le_B2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
  have hconst_term : ∀ c, c ∈ ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts →
      (encTerm (.const c)).length ≤ B_term := by
    intro c hc
    have hnat : (encNat c).length ≤ max 2 B_max := by
      rcases Finset.mem_union.mp hc with h1 | hq
      · rcases Finset.mem_union.mp h1 with h012 | hnomc
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h012
          rcases h012 with rfl | rfl | rfl <;> exact le_trans (by decide) (le_max_left 2 B_max)
        · exact (hnom_enc c hnomc).trans (le_max_right _ _)
      · exact (hqc_enc c hq).trans (le_max_right _ _)
    have ht := encTerm_length_le (.const c)
    dsimp only at ht
    dsimp only [B_term]; omega
  have hvar_small : ∀ v, v ≤ 10 * M ^ 2 + 20 * M + 40 → (encTerm (.var v)).length ≤ B_term := by
    intro v hv
    have hnat := (encNat_le_self v).trans hv
    have ht := encTerm_length_le (.var v)
    dsimp only at ht
    dsimp only [B_term]; omega
  have hvar_shift : ∀ L fv, L ≤ 3 * M → (encNat fv).length ≤ B_max →
      (encTerm (.var (L * E + fv))).length ≤ B_term := by
    intro L fv hL hfv
    have hle : L * E ≤ 3 * M * (2 * M + 4) := Nat.mul_le_mul hL hE_le
    have hM_mul : 3 * M * (2 * M + 4) = 6 * M ^ 2 + 12 * M := by ring
    have he1 : (encNat (L * E)).length ≤ 6 * M ^ 2 + 12 * M :=
      (encNat_le_self _).trans (hle.trans_eq hM_mul)
    have hadd := encNat_add_le (L * E) fv
    have ht := encTerm_length_le (.var (L * E + fv))
    dsimp only at ht
    dsimp only [B_term]; omega
  have hR_consts := hornALCHOIQProg_consts_subset T uq freeVars [⟨sigMaxId sigList, 0⟩]
  rw [hf_eq] at hR_consts
  have hterm_of_var_bound : ∀ t : Term,
      (∀ v, t = .var v →
        v ≤ 10 * M ^ 2 + 20 * M + 40 ∨
        (∃ L fv, L ≤ 3 * M ∧ (encNat fv).length ≤ B_max ∧ v = L * E + fv)) →
      (∀ c, t = .const c → c ∈ ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) →
      (encTerm t).length ≤ B_term := by
    intro t hv hc
    cases t with
    | const c => exact hconst_term c (hc c rfl)
    | var v =>
      rcases hv v rfl with hs | ⟨L, fv, hL, hfv, rfl⟩
      · exact hvar_small v hs
      · exact hvar_shift L fv hL hfv
  have ha_term_of_rule := ha_term_of_rule_aux T uq freeVars sigList M B_max B_term
    hm_len hk_len hcq_len hcqv_enc hfv_enc hR_consts hterm_of_var_bound
  -- 5. Combine via encDatalogProgram_length_le_of_bounds
  have henc := encDatalogProgram_length_le_of_bounds R SR SR SR B_pred B_term
    hSR_bds.1 hSR_bds.2.1 hSR_bds.2.2 ha_pred_of_rule ha_term_of_rule
  have h1B2 := Nat.one_le_pow 2 B (by omega); have h1B14 := Nat.one_le_pow 14 B (by omega)
  have h1B16 := Nat.one_le_pow 16 B (by omega); have h1B30 := Nat.one_le_pow 30 B (by omega)
  have h1B45 := Nat.one_le_pow 45 B (by omega)
  have hB14 : B ≤ B ^ 14 := Nat.le_self_pow (by decide) B
  have hB_pred_le : B_pred ≤ 6 * 10 ^ 11 * B ^ 14 := by dsimp only [B_pred]; omega
  have hB_term_le : B_term ≤ 101 * B ^ 2 := by dsimp only [B_term]; omega
  have hSR_pos : 1 ≤ SR :=
    (by simp only [R, hR_eq, List.length_append, extraSeedRules_def, List.length_cons]; omega :
      0 < R.length).trans_le hSR_bds.1
  have hterm1 : 2 * B_pred + SR * (2 * B_term + 2) + 6 ≤ 2 * 10 ^ 14 * B ^ 16 := by
    have h1 : SR * (2 * B_term + 2) ≤ (5 * 10 ^ 11 * B ^ 14) * (204 * B ^ 2) :=
      Nat.mul_le_mul hR_size (by omega)
    have h2 : (5 * 10 ^ 11 * B ^ 14) * (204 * B ^ 2) = 1020 * 10 ^ 11 * B ^ 16 := by ring
    have h3 : B ^ 14 ≤ B ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hterm2 : (2 * SR + 2) * (2 * B_pred + SR * (2 * B_term + 2) + 6) ≤
      3 * 10 ^ 26 * B ^ 30 := by
    calc (2 * SR + 2) * (2 * B_pred + SR * (2 * B_term + 2) + 6)
        ≤ (11 * 10 ^ 11 * B ^ 14) * (2 * 10 ^ 14 * B ^ 16) :=
          Nat.mul_le_mul (by omega) hterm1
      _ = 22 * 10 ^ 25 * B ^ 30 := by ring
      _ ≤ 3 * 10 ^ 26 * B ^ 30 := by omega
  have hterm3 : SR * (2 * ((2 * SR + 2) * (2 * B_pred + SR * (2 * B_term + 2) + 6)) + 2) + 1 ≤
      10 ^ 39 * B ^ 45 := by
    have h2 : SR * (7 * 10 ^ 26 * B ^ 30) ≤ (5 * 10 ^ 11 * B ^ 14) * (7 * 10 ^ 26 * B ^ 30) :=
      Nat.mul_le_mul_right _ hR_size
    have h3 : (5 * 10 ^ 11 * B ^ 14) * (7 * 10 ^ 26 * B ^ 30) = 35 * 10 ^ 37 * B ^ 44 := by ring
    have h4 : B ^ 44 ≤ B ^ 45 := Nat.pow_le_pow_right (by omega) (by decide)
    have h5 : SR * (2 * ((2 * SR + 2) * (2 * B_pred + SR * (2 * B_term + 2) + 6)) + 2) ≤
        35 * 10 ^ 37 * B ^ 45 :=
      calc SR * (2 * ((2 * SR + 2) * (2 * B_pred + SR * (2 * B_term + 2) + 6)) + 2)
          ≤ SR * (7 * 10 ^ 26 * B ^ 30) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 35 * 10 ^ 37 * B ^ 44 := h2.trans (le_of_eq h3)
        _ ≤ 35 * 10 ^ 37 * B ^ 45 := Nat.mul_le_mul_left _ h4
    omega
  exact henc.trans hterm3

/-- Bit-encoding length polynomial bound for `hornALCHOIQProg` after signature pruning
(`thm:alchoiq-rewriting`). -/
theorem hornALCHOIQProgFast_bitLength_poly (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) :
    let T' := T.pruneForUCQs [uq]
    let f := rewFreshId T' sigList
    let R := hornALCHOIQProg T' uq freeVars [⟨sigMaxId sigList, 0⟩] ++ extraSeedRules T' f
    let S := (encList encFOFormula T.toTBox).length + (encUCQ uq).length +
      (encList encNat freeVars).length + (encList encPredSym sigList).length + 1
    (encDatalogProgram R).length ≤ 10 ^ 71 * S ^ 45 := by
  intro T' f R S
  set B_T := (encList encFOFormula T.toTBox).length
  set B_uq := (encUCQ uq).length
  set B_fv := (encList encNat freeVars).length
  set B_sig := (encList encPredSym sigList).length
  have hB_uqs : (encList encUCQ [uq]).length = 2 * B_uq + 1 := by
    simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]; rfl
  have hS_def : S = B_T + B_uq + B_fv + B_sig + 1 := rfl
  have hb := pruneForUCQs_bounds hwf [uq] uq List.mem_cons_self
  have hB_T_uqs : B_T + (encList encUCQ [uq]).length ≤ 2 * S := by omega
  have hsig_id : (encNat (sigMaxId sigList)).length ≤ B_sig := by
    rcases sigMaxId_mem_or_zero sigList with hz | ⟨p, hp, hpeq⟩
    · rw [hz]; simp
    · rw [hpeq]; have h1 := enc_mem_le_encList encPredSym hp; have h2 := encPredSym_length_eq p
      omega
  have hfv_len : freeVars.length ≤ B_fv := len_le_encList encNat freeVars
  have hfv_enc : ∀ v ∈ freeVars, (encNat v).length ≤ B_fv :=
    fun v hv => enc_mem_le_encList encNat hv
  set M := 3 * S; set B_max := 2 * S
  have hpb := hornALCHOIQProgFast_bitLength_poly_of_bounds T' uq freeVars sigList M B_max
    (by omega) (by omega)
    (by dsimp only [M, T']; have := hb.1; omega)
    (by dsimp only [M, T']; have := hb.2.1; omega)
    (by dsimp only [M, T']; have := hb.2.2.2.2.1; omega)
    (by dsimp only [M, T']; have := hb.2.2.2.1; omega)
    (fun ax hax => by
      dsimp only [T'] at hax; have h1 := hb.2.2.2.2.2.1 ax hax
      cases ax with | conj lhs rhs => dsimp only [M] at h1 ⊢; omega | _ => trivial)
    (by dsimp only [M]; have := hb.2.2.2.2.2.2.2.2.2.1; omega)
    (by dsimp only [M]; have := hb.2.2.2.2.2.2.2.2.2.2.1; omega)
    (fun cq hcq => by dsimp only [M]; have := hb.2.2.2.2.2.2.2.2.2.2.2.1 cq hcq; omega)
    (by dsimp only [M]; omega) (by dsimp only [B_max]; omega)
    (fun c hc => by dsimp only [T'] at hc; exact (hb.2.2.2.2.2.2.1 c hc).trans (by omega))
    (fun r hr => by dsimp only [T'] at hr; exact (hb.2.2.2.2.2.2.2.1 r hr).trans (by omega))
    (fun a ha => by dsimp only [T'] at ha; exact (hb.2.2.2.2.2.2.2.2.1 a ha).trans (by omega))
    (fun c hc => (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc).trans (by omega))
    (fun cq hcq t ht => by
      have := hb.2.2.2.2.2.2.2.2.2.2.2.2.1 cq hcq t ht; cases t <;> dsimp only at this ⊢ <;> omega)
    (fun v hv => (hfv_enc v hv).trans (by omega))
    (by
      dsimp only [T']
      have h1 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : B_T + (encList encUCQ [uq]).length + 1 ≤ M := by omega
      exact h1.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2 2)))
    (by
      have h1 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have h2 : B_uq ≤ M := by omega
      exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h2 2)) 2))
  have hpow5 : (M + B_max) ^ 45 = 5 ^ 45 * S ^ 45 := by
    have : M + B_max = 5 * S := by omega
    rw [this, mul_pow]
  have h10_71 : 10 ^ 39 * 5 ^ 45 ≤ 10 ^ 71 := by decide
  exact hpb.trans (by rw [hpow5]; nlinarith)

end Papers.arxiv_2203_09361
