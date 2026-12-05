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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingS1

/-!
# Stratum-2 Exact Characterization of `hornALCHOIQProg`

This module defines the match-vector encoding `encMatchVec`, the intended Stratum-2 model
`S2Model` (`pMatch`, `pFiltEdge`, `pFiltEq`, `pFiltReach`), and proves exact least-Herbrand-model
equivalence `evalStrata_2_eq_S2Model`.
-/

namespace Papers.arxiv_2203_09361

public section

/-! ### Match-Vector Encoding Helpers -/

/-- Uniform bit-vector encoding of a `CQ` variable match `V : Fin L → COElem m k`. -/
@[expose]
def encMatchVec {m k L : ℕ} (V : Fin L → COElem m k) : List ℕ :=
  (List.finRange L).flatMap (fun i => encCOElem (V i))

private theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf hd List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)),
      Nat.succ_mul, Nat.add_comm]

private theorem flatMap_const_drop_take {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) (n : ℕ) (hn : n < l.length) :
    ((l.flatMap f).drop (n * c)).take c = f l[n] := by
  induction l generalizing n with
  | nil => simp at hn
  | cons hd tl ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hf hd List.mem_cons_self])]
      exact List.take_of_length_le (by rw [hf hd List.mem_cons_self])
    | succ n' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (f hd).length = c := hf hd List.mem_cons_self
      rw [Nat.succ_mul, Nat.add_comm, List.drop_append]
      have hge : (f hd).length ≤ c + n' * c := by rw [hlen]; omega
      rw [List.drop_eq_nil_of_le hge, List.nil_append, hlen, Nat.add_sub_cancel_left]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) n' (by simpa using hn)

theorem encMatchVec_length {m k L : ℕ} (V : Fin L → COElem m k) :
    (encMatchVec V).length = L * coAr m k := by
  unfold encMatchVec
  rw [flatMap_const_length _ _ (coAr m k) (fun i _ => encCOElem_length (V i)), List.length_finRange]

theorem encMatchVec_slot {m k L : ℕ} (V : Fin L → COElem m k) (i : Fin L) :
    ((encMatchVec V).drop (i.val * coAr m k)).take (coAr m k) = encCOElem (V i) := by
  unfold encMatchVec
  have h := flatMap_const_drop_take (List.finRange L) (fun j => encCOElem (V j)) (coAr m k)
    (fun j _ => encCOElem_length (V j)) i.val (by simp)
  simpa using h

theorem encMatchVec_injective {m k L : ℕ} :
    Function.Injective (encMatchVec (m := m) (k := k) (L := L)) := by
  intro V₁ V₂ h
  funext i
  apply encCOElem_injective
  have h1 := encMatchVec_slot V₁ i
  have h2 := encMatchVec_slot V₂ i
  rw [← h1, ← h2, h]

private theorem vBlock_drop_take (base E L i : ℕ) (hi : i < L) :
    ((vBlock base (L * E)).drop (i * E)).take E = vBlock (base + i * E) E := by
  have h1 : i * E + E = (i + 1) * E := (Nat.succ_mul i E).symm
  have h2 : (i + 1) * E ≤ L * E := Nat.mul_le_mul_right E hi
  apply List.ext_getElem
  · simp [vBlock_def]; omega
  · intro j hj1 hj2
    simp only [vBlock_def, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range]
    congr 1; omega

theorem eval_matchSlot_of_matchAllVars {m k L : ℕ} {σ : ℕ → ℕ} {V : Fin L → COElem m k}
    (h : (matchAllVars (coAr m k) L).map (Term.eval σ) = encMatchVec V) (i : Fin L) :
    (matchSlot (coAr m k) i.val).map (Term.eval σ) = encCOElem (V i) := by
  have h1 := congrArg (fun l => (l.drop (i.val * coAr m k)).take (coAr m k)) h
  rw [← List.map_drop, ← List.map_take] at h1
  dsimp only [matchAllVars_def] at h1
  rw [vBlock_drop_take 0 (coAr m k) L i.val i.isLt, Nat.zero_add] at h1
  rw [encMatchVec_slot V i] at h1
  exact h1

theorem cqMatchSlot_length (cq : CQ) (m k freeBase : ℕ) (i : Fin cq.terms.length) :
    (cqMatchSlot cq m k freeBase i).length = coAr m k := by
  dsimp only [cqMatchSlot_def]
  cases cq.terms.get i with
  | const c => simp [coNamedVec_def, indVec_def, coAr_def]
  | var v =>
    dsimp only
    by_cases hnex : v ∉ cq.exVars
    · simp [hnex, coNamedVec_def, indVec_def, coAr_def]
    · simp [hnex, matchSlot_def, vBlock_def]

theorem eval_cqMatchTuple_slot (cq : CQ) (m k freeBase : ℕ) (σ : ℕ → ℕ)
    (i : Fin cq.terms.length) :
    (((cqMatchTuple cq m k freeBase).map (Term.eval σ)).drop (i.val * coAr m k)).take
      (coAr m k) = (cqMatchSlot cq m k freeBase i).map (Term.eval σ) := by
  rw [← List.map_drop, ← List.map_take]
  dsimp only [cqMatchTuple_def]
  have h := flatMap_const_drop_take (List.finRange cq.terms.length)
    (cqMatchSlot cq m k freeBase) (coAr m k)
    (fun j _ => cqMatchSlot_length cq m k freeBase j) i.val (by simp)
  simpa using congrArg (List.map (Term.eval σ)) h

theorem eval_coNamedVec_indVec (m k : ℕ) (t : Term) (σ : ℕ → ℕ) :
    (coNamedVec (indVec t m) k).map (Term.eval σ) =
      encCOElem (m := m) (k := k) (.named (.ind (t.eval σ))) := by
  simp [coNamedVec_def, indVec_def, encCOElem_eq1, encNode_eq1, Term.eval_eq2]

private theorem cq_terms_nodup (cq : CQ) : cq.terms.Nodup :=
  List.nodup_dedup _

theorem cq_finIdxOf_eq_some_iff (cq : CQ) {t : Term} {i : Fin cq.terms.length} :
    cq.terms.finIdxOf? t = some i ↔ cq.terms.get i = t := by
  constructor
  · intro h
    have hget := List.finIdxOf?_eq_some_iff.mp h
    simpa using hget.1
  · intro h
    rw [List.finIdxOf?_eq_some_iff]
    refine ⟨by simpa using h, fun j hj htj => ?_⟩
    have hnd := cq_terms_nodup cq
    have hget_i : cq.terms[i.val] = t := h
    have hji : j.val = i.val := (List.Nodup.getElem_inj_iff hnd).mp (htj.trans hget_i.symm)
    exact absurd (Fin.ext hji) (Fin.ne_of_lt hj)

private theorem cq_term_mem_of_atom {cq : CQ} {a : CQAtom} (ha : a ∈ cq.atoms) :
    match a with
    | .top t | .bot t | .concept _ t => t ∈ cq.terms
    | .role _ t₁ t₂ => t₁ ∈ cq.terms ∧ t₂ ∈ cq.terms := by
  cases a with
  | top t | bot t | concept _ t =>
    dsimp only; dsimp only [CQ.terms_def]
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨_, ha, List.mem_singleton_self t⟩
  | role _ t₁ t₂ =>
    dsimp only; dsimp only [CQ.terms_def]
    constructor
    · rw [List.mem_dedup, List.mem_flatMap]
      exact ⟨_, ha, List.mem_cons_self⟩
    · rw [List.mem_dedup, List.mem_flatMap]
      exact ⟨_, ha, List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem tbox_cIdx_some_of_mem {T : HornALCHOIQTBox} {c : ℕ} (hc : c ∈ T.concepts) :
    ∃ ic, T.cIdx c = some ic := by
  cases h : T.cIdx c with
  | some ic => exact ⟨ic, rfl⟩
  | none =>
    exfalso
    dsimp only [HornALCHOIQTBox.cIdx_def] at h
    exact (List.finIdxOf?_eq_none_iff.mp h) hc

private theorem tbox_rIdx_some_of_mem {T : HornALCHOIQTBox} {r : ℕ} (hr : r ∈ T.roles) :
    ∃ jr, T.rIdx r = some jr := by
  cases h : T.rIdx r with
  | some jr => exact ⟨jr, rfl⟩
  | none =>
    exfalso
    dsimp only [HornALCHOIQTBox.rIdx_def] at h
    exact (List.finIdxOf?_eq_none_iff.mp h) hr

private theorem cq_finIdxOf_some_of_mem {cq : CQ} {t : Term} (ht : t ∈ cq.terms) :
    ∃ i, cq.terms.finIdxOf? t = some i := by
  cases h : cq.terms.finIdxOf? t with
  | some i => exact ⟨i, rfl⟩
  | none => exact False.elim ((List.finIdxOf?_eq_none_iff.mp h) ht)

/-! ### Rule Stratum Classification Helpers -/

theorem stratum_eq_zero_of_part0 {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
    {r : DatalogRule}
    (hr : r ∈ primHelperRules (rewFreshId T sigList) T.concepts.length T.roles.length ∨
      r ∈ indSeedRules T uq sigList (rewFreshId T sigList) ∨
      r ∈ satCoreRules T (rewFreshId T sigList) ∨
      r ∈ satAxiomRules T (rewFreshId T sigList)) :
    hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 0 := by
  set f := rewFreshId T sigList
  rcases hr with h1 | h2 | h3 | h4
  · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h1
    rcases h1 with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨_, _, rfl⟩)) <;>
      simp [pBit_def, pMax_def, pNextCol_def, pAnonLe_def, hornALCHOIQStratumFun_rewPred,
        catStratum_def]
  · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨_, _, rfl | rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩ <;>
      simp [pActive_def, pNamed_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
  · simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h3
    rcases h3 with (((((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      (rfl | rfl)) | ⟨_, _, _, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl⟩) | (rfl | rfl) <;>
      simp [pConcept_def, pRole_def, pRoles_def, pActive_def, pNamed_def, pEq_def,
        hornALCHOIQStratumFun_rewPred,
        catStratum_def]
  · simp only [satAxiomRules_def, List.mem_flatMap] at h4
    obtain ⟨ax, _, hax⟩ := h4
    cases ax with
    | conj lhs rhs =>
      cases rhs with
      | none =>
        simp only [List.mem_singleton] at hax; subst hax
        simp [pBot_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
      | some d =>
        cases h : T.cIdx d <;> simp only [h, List.not_mem_nil, List.mem_singleton] at hax
        subst hax; simp [pConcept_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    | exR c r' d =>
      cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_singleton] at hax
      subst hax; simp [pRoles_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    | exL r' c d =>
      cases h1 : T.rIdx r' <;> cases h2 : T.cIdx c <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at hax
      rcases hax with rfl | rfl <;>
        simp [pConcept_def, pRoles_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    | func c r' d =>
      cases h1 : T.cIdx c <;> cases h2 : T.rIdx r' <;> cases h3 : T.cIdx d <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_append, List.mem_cons,
          List.mem_map, or_false] at hax
      rcases hax with (((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
        ⟨_, _, rfl⟩ <;>
        simp [pEq_def, pRoles_def, pConcept_def, pNamed_def, pRole_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]
    | nomR c a =>
      cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
      subst hax; simp [pEq_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    | nomL a c =>
      cases h1 : T.cIdx c <;> simp only [h1, List.not_mem_nil, List.mem_singleton] at hax
      subst hax; simp [pConcept_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    | roleSub _ _ => simp at hax

theorem stratum_eq_one_of_s1 {T : HornALCHOIQTBox} {f : ℕ} {r : DatalogRule}
    (hr : r ∈ stratum1Rules T f) :
    hornALCHOIQStratumFun f r.head.pred = 1 := by
  simp only [stratum1Rules_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap] at hr
  rcases hr with ((((⟨_, _, h⟩ | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) |
    ⟨_, _, rfl | rfl⟩) | (rfl | rfl)
  · rcases h with (rfl | rfl | rfl) | ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
      simp [pRoleTr_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
  all_goals simp [pCOActive_def, pConceptCO_def, pRoleCO_def, pCOEq_def,
    hornALCHOIQStratumFun_rewPred, catStratum_def]

theorem stratum_le_three_of_cqFilt {T : HornALCHOIQTBox} {f qIdx : ℕ} {cq : CQ}
    {r : DatalogRule} (hr : r ∈ cqFiltRules T f qIdx cq) :
    hornALCHOIQStratumFun f r.head.pred ≤ 3 := by
  simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
    ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩) |
    ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
    ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
    ⟨_, _, _, _, _, _, _, _, rfl⟩
  · simp [pMatch_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
  · cases a with
    | role r' t₁ t₂ =>
      cases h1 : cq.terms.finIdxOf? t₁ <;> cases h2 : cq.terms.finIdxOf? t₂ <;>
        cases h3 : T.rIdx r' <;>
        simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at ha
      rcases ha with rfl | rfl <;>
        simp [pFiltEdge_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
    | _ => simp at ha
  all_goals simp [pFiltEq_def, pFiltReach_def, pFiltBad_def, hornALCHOIQStratumFun_rewPred,
    catStratum_def]

theorem stratum_eq_four_of_ans {T : HornALCHOIQTBox} {uq : UCQ} {freeVars : List ℕ}
    {f : ℕ} {r : DatalogRule} (hr : r ∈ ansRules T uq freeVars f) :
    hornALCHOIQStratumFun f r.head.pred = 4 := by
  simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨_, _, rfl⟩ <;>
    simp [pAns_def, hornALCHOIQStratumFun_rewPred, catStratum_def]

theorem rule_stratum_two_or_three_in_cqFilt {T : HornALCHOIQTBox} {uq : UCQ}
    {freeVars : List ℕ} {sigList : List PredSym} {r : DatalogRule}
    (hr : r ∈ hornALCHOIQProg T uq freeVars sigList)
    (hstr : (hornALCHOIQStrat T uq freeVars sigList).stratum r.head.pred = 2 ∨
      (hornALCHOIQStrat T uq freeVars sigList).stratum r.head.pred = 3) :
    ∃ qIdx : Fin uq.length, r ∈ cqFiltRules T (rewFreshId T sigList) qIdx.val (uq.get qIdx) := by
  simp only [hornALCHOIQStrat_stratum] at hstr
  simp only [hornALCHOIQProg_def, List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList) (Or.inl h1); omega
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inl h2)); omega
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inr (Or.inl h3))); omega
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inr (Or.inr h4))); omega
  · have := stratum_eq_one_of_s1 h5; omega
  · simp only [List.mem_flatMap] at h6
    obtain ⟨qIdx, _, hq⟩ := h6
    exact ⟨qIdx, hq⟩
  · have := stratum_eq_four_of_ans h7; omega

theorem rule_stratum4_in_ans {T : HornALCHOIQTBox} {uq : UCQ} {freeVars : List ℕ}
    {sigList : List PredSym} {r : DatalogRule}
    (hr : r ∈ hornALCHOIQProg T uq freeVars sigList)
    (hstr : (hornALCHOIQStrat T uq freeVars sigList).stratum r.head.pred = 4) :
    r ∈ ansRules T uq freeVars (rewFreshId T sigList) := by
  simp only [hornALCHOIQStrat_stratum] at hstr
  simp only [hornALCHOIQProg_def, List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList) (Or.inl h1); omega
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inl h2)); omega
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inr (Or.inl h3))); omega
  · have := stratum_eq_zero_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inr (Or.inr h4))); omega
  · have := stratum_eq_one_of_s1 h5; omega
  · simp only [List.mem_flatMap] at h6
    obtain ⟨qIdx, _, hq⟩ := h6
    have := stratum_le_three_of_cqFilt hq; omega
  · exact h7

/-! ### Stratum-2 Intended Model `S2Model` -/

/-- Relaxed `ValidCOMatch` allowing `.bot _` atoms to be satisfied when `SatFact T s O .bot` holds
(matching the `pBot` literal in `matchRule`). -/
@[expose]
def ValidCOMatchBot (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (θ : ℕ → ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length) : Prop :=
  (∀ (idx : Fin cq.terms.length), match cq.terms.get idx with
    | .const c => V idx = .named (.ind c)
    | .var v => v ∉ cq.exVars → V idx = .named (.ind (θ v))) ∧
  (∀ (idx : Fin cq.terms.length), COActive T s O' (V idx)) ∧
  (∀ a ∈ cq.atoms, match a with
    | .top _ => True
    | .bot _ => SatFact T s O' .bot
    | .concept c t => ∃ idx ic, cq.terms.get idx = t ∧ T.cIdx c = some ic ∧
        ConceptCO T s O' ic (V idx)
    | .role r t₁ t₂ => ∃ idx₁ idx₂ jr, cq.terms.get idx₁ = t₁ ∧ cq.terms.get idx₂ = t₂ ∧
        T.rIdx r = some jr ∧ RoleCO T s O' jr (V idx₁) (V idx₂))

/-- Existential projection of `ValidCOMatchBot` over free-variable assignments (exact semantics of
`pMatch`). -/
@[expose]
def ValidCOMatchRaw (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length) : Prop :=
  ∃ θ, ValidCOMatchBot T s O' θ cq V

/-- Intended Stratum-2 model of `hornALCHOIQProg`. -/
@[expose]
def S2Model (T : HornALCHOIQTBox) (uq : UCQ) (sigList : List PredSym) (s : State)
    (O : Finset ℕ) : Set GroundAtom :=
  let f := rewFreshId T sigList
  let m := T.concepts.length
  let k := T.roles.length
  { g |
    g ∈ S1Model T sigList s O ∨
    (∃ (qIdx : Fin uq.length),
      let cq := uq.get qIdx
      let L := cq.terms.length
      (g.pred = pMatch f m k qIdx.val L ∧
        ∃ V, g.args = encMatchVec V ∧ ValidCOMatchRaw T s O cq V) ∨
      (∃ i j : Fin L, g.pred = pFiltEdge f m k qIdx.val i.val j.val L ∧
        ∃ V, g.args = encMatchVec V ∧ ValidCOMatchRaw T s O cq V ∧
          FiltEdge T s O cq V i j) ∨
      (∃ i j : Fin L, g.pred = pFiltEq f m k qIdx.val i.val j.val L ∧
        ∃ V, g.args = encMatchVec V ∧ ValidCOMatchRaw T s O cq V ∧
          FiltEqual T s O cq V i j) ∨
      (∃ i j : Fin L, g.pred = pFiltReach f m k qIdx.val i.val j.val L ∧
        ∃ V, g.args = encMatchVec V ∧ ValidCOMatchRaw T s O cq V ∧
          FiltReach T s O cq V i j)) }

theorem S1Model_ne_cat_ge16 {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {g : GroundAtom}
    (hg : g ∈ S1Model T sigList s O) {cat idx ar : ℕ} (hcat : 16 ≤ cat) :
    g.pred ≠ rewPred (rewFreshId T sigList) cat idx ar := by
  intro heq
  rcases hg with h0 | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩
  · rcases h0 with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
      ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
    · have hp_mem := List.mem_toFinset.mp (hsig g hs).1
      have hle : ∀ ps : List PredSym, g.pred ∈ ps →
          g.pred.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
        intro ps hps; induction ps with
        | nil => cases hps
        | cons hd tl ih =>
          rcases List.mem_cons.mp hps with rfl | htl
          · exact le_max_left _ _
          · exact (ih htl).trans (le_max_right _ _)
      have hlt : g.pred.id < rewFreshId T sigList := by
        have := hle sigList hp_mem; dsimp only [rewFreshId_def]; omega
      have hge := rewPred_id_ge (rewFreshId T sigList) cat idx ar
      rw [heq] at hlt; omega
    all_goals rw [hp] at heq; have := rewPred_cat_of_eq heq; omega
  all_goals rw [hp] at heq; have := rewPred_cat_of_eq heq; omega

theorem S2Model_S1_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} {g : GroundAtom}
    (h1 : hornALCHOIQStratumFun (rewFreshId T sigList) g.pred < 2) :
    g ∈ S2Model T uq sigList s O ↔ g ∈ S1Model T sigList s O := by
  constructor
  · rintro (h | ⟨qIdx, ⟨hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩⟩)
    · exact h
    all_goals
      rw [hp] at h1
      simp [pMatch_def, pFiltEdge_def, pFiltEq_def, pFiltReach_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at h1
  · exact Or.inl

private theorem pair_inj_3 {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : Nat.pair a₁ (Nat.pair b₁ c₁) = Nat.pair a₂ (Nat.pair b₂ c₂)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 := congrArg (fun n => (Nat.unpair n).1) h
  have h2 := congrArg (fun n => (Nat.unpair n).2) h
  simp only [Nat.unpair_pair] at h1 h2
  have h3 := congrArg (fun n => (Nat.unpair n).1) h2
  have h4 := congrArg (fun n => (Nat.unpair n).2) h2
  simp only [Nat.unpair_pair] at h3 h4
  exact ⟨h1, h3, h4⟩

theorem S2Model_pMatch_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (qIdx : Fin uq.length)
    {args : List ℕ} :
    ⟨pMatch (rewFreshId T sigList) T.concepts.length T.roles.length qIdx.val
      (uq.get qIdx).terms.length, args⟩ ∈ S2Model T uq sigList s O ↔
    ∃ V, args = encMatchVec V ∧ ValidCOMatchRaw T s O (uq.get qIdx) V := by
  constructor
  · rintro (h1 | ⟨q', ⟨hp, V, ha, hv⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩⟩)
    · exact False.elim (S1Model_ne_cat_ge16 hsig h1 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp
      have hq : q' = qIdx := Fin.ext h.2.1.symm
      subst hq; exact ⟨V, ha, hv⟩
    all_goals have := rewPred_cat_of_eq hp; omega
  · rintro ⟨V, ha, hv⟩
    exact Or.inr ⟨qIdx, Or.inl ⟨rfl, V, ha, hv⟩⟩

theorem S2Model_pFiltEdge_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
    {s : State} {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (qIdx : Fin uq.length)
    (i j : Fin (uq.get qIdx).terms.length) {args : List ℕ} :
    ⟨pFiltEdge (rewFreshId T sigList) T.concepts.length T.roles.length qIdx.val i.val j.val
      (uq.get qIdx).terms.length, args⟩ ∈ S2Model T uq sigList s O ↔
    ∃ V, args = encMatchVec V ∧ ValidCOMatchRaw T s O (uq.get qIdx) V ∧
      FiltEdge T s O (uq.get qIdx) V i j := by
  constructor
  · rintro (h1 | ⟨q', ⟨hp, _⟩ | ⟨i', j', hp, V, ha, hv, he⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩⟩)
    · exact False.elim (S1Model_ne_cat_ge16 hsig h1 (by omega) rfl)
    · have := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp
      obtain ⟨hqv, hiv, hjv⟩ := pair_inj_3 h.2.1
      have hq : q' = qIdx := Fin.ext hqv.symm
      subst hq
      have hi : i' = i := Fin.ext hiv.symm
      have hj : j' = j := Fin.ext hjv.symm
      subst hi; subst hj; exact ⟨V, ha, hv, he⟩
    all_goals have := rewPred_cat_of_eq hp; omega
  · rintro ⟨V, ha, hv, he⟩
    exact Or.inr ⟨qIdx, Or.inr (Or.inl ⟨i, j, rfl, V, ha, hv, he⟩)⟩

theorem S2Model_pFiltEq_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
    {s : State} {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (qIdx : Fin uq.length)
    (i j : Fin (uq.get qIdx).terms.length) {args : List ℕ} :
    ⟨pFiltEq (rewFreshId T sigList) T.concepts.length T.roles.length qIdx.val i.val j.val
      (uq.get qIdx).terms.length, args⟩ ∈ S2Model T uq sigList s O ↔
    ∃ V, args = encMatchVec V ∧ ValidCOMatchRaw T s O (uq.get qIdx) V ∧
      FiltEqual T s O (uq.get qIdx) V i j := by
  constructor
  · rintro (h1 | ⟨q', ⟨hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨i', j', hp, V, ha, hv, he⟩ | ⟨_, _, hp, _⟩⟩)
    · exact False.elim (S1Model_ne_cat_ge16 hsig h1 (by omega) rfl)
    · have := rewPred_cat_of_eq hp; omega
    · have := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp
      obtain ⟨hqv, hiv, hjv⟩ := pair_inj_3 h.2.1
      have hq : q' = qIdx := Fin.ext hqv.symm
      subst hq
      have hi : i' = i := Fin.ext hiv.symm
      have hj : j' = j := Fin.ext hjv.symm
      subst hi; subst hj; exact ⟨V, ha, hv, he⟩
    · have := rewPred_cat_of_eq hp; omega
  · rintro ⟨V, ha, hv, he⟩
    exact Or.inr ⟨qIdx, Or.inr (Or.inr (Or.inl ⟨i, j, rfl, V, ha, hv, he⟩))⟩

theorem S2Model_pFiltReach_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
    {s : State} {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (qIdx : Fin uq.length)
    (i j : Fin (uq.get qIdx).terms.length) {args : List ℕ} :
    ⟨pFiltReach (rewFreshId T sigList) T.concepts.length T.roles.length qIdx.val i.val j.val
      (uq.get qIdx).terms.length, args⟩ ∈ S2Model T uq sigList s O ↔
    ∃ V, args = encMatchVec V ∧ ValidCOMatchRaw T s O (uq.get qIdx) V ∧
      FiltReach T s O (uq.get qIdx) V i j := by
  constructor
  · rintro (h1 | ⟨q', ⟨hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨i', j', hp, V, ha, hv, hr⟩⟩)
    · exact False.elim (S1Model_ne_cat_ge16 hsig h1 (by omega) rfl)
    · have := rewPred_cat_of_eq hp; omega
    · have := rewPred_cat_of_eq hp; omega
    · have := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp
      obtain ⟨hqv, hiv, hjv⟩ := pair_inj_3 h.2.1
      have hq : q' = qIdx := Fin.ext hqv.symm
      subst hq
      have hi : i' = i := Fin.ext hiv.symm
      have hj : j' = j := Fin.ext hjv.symm
      subst hi; subst hj; exact ⟨V, ha, hv, hr⟩
  · rintro ⟨V, ha, hv, hr⟩
    exact Or.inr ⟨qIdx, Or.inr (Or.inr (Or.inr ⟨i, j, rfl, V, ha, hv, hr⟩))⟩

/-! ### Domain-Membership Helpers -/

theorem encCOElem_mem_dom {T : HornALCHOIQTBox} {s : State} {O O_dom : Finset ℕ}
    (hsO : s.adom ⊆ O) (hTO : T.nominals ⊆ O) (hO_sub : O ⊆ O_dom)
    (h0 : 0 ∈ O_dom) (h1 : 1 ∈ O_dom) (h2 : 2 ∈ O_dom)
    {e : COElem T.concepts.length T.roles.length} (hact : COActive T s O e) :
    ∀ x ∈ encCOElem e, x ∈ O_dom := by
  have hcset : ∀ X : Finset (Fin T.concepts.length), ∀ x ∈ encCSet X, x ∈ O_dom := by
    intro X x hx
    simp only [encCSet_def, List.mem_map, encBool_def] at hx
    obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> assumption
  have hrset : ∀ Rs : Finset (Fin T.roles.length), ∀ x ∈ encRSet Rs, x ∈ O_dom := by
    intro Rs x hx
    simp only [encRSet_def, List.mem_map, encBool_def] at hx
    obtain ⟨_, _, rfl⟩ := hx; split_ifs <;> assumption
  cases e with
  | named u =>
    have hOu := satFact_nodes_in_O hsO hTO hact
    intro x hx
    simp only [encCOElem_eq1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hx
    rcases hx with ((rfl | hu) | ⟨_, rfl⟩) | rfl
    · exact h1
    · cases u with
      | ind a =>
        simp only [encNode_eq1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate] at hu
        rcases hu with (rfl | rfl) | ⟨_, rfl⟩
        · exact h1
        · exact hO_sub (hOu x rfl)
        · exact h0
      | anon X =>
        simp only [encNode_eq2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl) | hX
        · exact h0
        · exact h0
        · exact hcset X x hX
    · exact h0
    · exact h0
  | anon R X c =>
    intro x hx
    simp only [encCOElem_eq2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (((rfl | rfl | rfl) | hX) | hR) | rfl
    · exact h0
    · exact h0
    · exact h0
    · exact hcset X x hX
    · exact hrset R x hR
    · have : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
      rcases this with hc | hc | hc <;> rw [hc] <;> assumption

theorem encMatchVec_mem_dom {T : HornALCHOIQTBox} {s : State} {O O_dom : Finset ℕ}
    (hsO : s.adom ⊆ O) (hTO : T.nominals ⊆ O) (hO_sub : O ⊆ O_dom)
    (h0 : 0 ∈ O_dom) (h1 : 1 ∈ O_dom) (h2 : 2 ∈ O_dom)
    {L : ℕ} {V : Fin L → COElem T.concepts.length T.roles.length}
    (hact : ∀ i, COActive T s O (V i)) :
    ∀ x ∈ encMatchVec V, x ∈ O_dom := by
  intro x hx
  simp only [encMatchVec, List.mem_flatMap] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact encCOElem_mem_dom hsO hTO hO_sub h0 h1 h2 (hact i) x hi

/-! ### Stratum-2 Soundness and Completeness -/

theorem evalStrata_2_subset_S2Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (hqSig : uq.OverTBox T) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 ⊆ S2Model T uq sigList s O := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set E := coAr m k
  have hM1 : R.evalStrata strat.stratum O_dom { a | a ∈ s } 2 = S1Model T sigList s O :=
    evalStrata_1_eq_S1Model T hwf uq freeVars sigList s hsig O_dom hO_sub
  change OrderHom.lfp
    (stratumStep R strat.stratum 2 O_dom (R.evalStrata strat.stratum O_dom { a | a ∈ s } 2)) ⊆
    S2Model T uq sigList s O
  rw [hM1]
  apply OrderHom.lfp_le
  intro g hg
  rcases hg with hbase | ⟨r, hr, hstr, σ, _, hholds, rfl⟩
  · exact Or.inl hbase
  have hpos_mem : ∀ l ∈ r.body, l.pos = true → l.atom.ground σ ∈ S2Model T uq sigList s O := by
    intro l hl hp; have hh := hholds l hl; simp only [Literal.holdsAt_def, hp, ↓reduceIte] at hh
    exact hh
  have hneg_mem : ∀ l ∈ r.body, l.pos = false → l.atom.ground σ ∉ S1Model T sigList s O := by
    intro l hl hn; have hh := hholds l hl; simp only [Literal.holdsAt_def, hn] at hh; exact hh
  have hS1 : ∀ {a : GroundAtom}, hornALCHOIQStratumFun f a.pred < 2 →
      a ∈ S2Model T uq sigList s O → a ∈ S1Model T sigList s O :=
    fun hlt ha => (S2Model_S1_iff hlt).mp ha
  obtain ⟨qIdx, hq⟩ := rule_stratum_two_or_three_in_cqFilt hr (Or.inl hstr)
  set cq := uq.get qIdx
  set L := cq.terms.length
  have hcq_mem : cq ∈ uq := List.get_mem uq qIdx
  have hcq_sig := hqSig cq hcq_mem
  simp only [cqFiltRules_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_map] at hq
  rcases hq with ((((((((((((rfl | ⟨a, ha, hax⟩) | ⟨i, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) |
    ⟨i, _, j, _, l, _, rfl⟩) | ⟨i, _, j, _, l, _, rfl⟩) | ⟨i, _, j, _, l, _, n, _, rfl⟩) |
    ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, l, _, rfl⟩) | ⟨i, _, j, _, l, _, rfl⟩) |
    ⟨i, _, j, _, l, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
    ⟨_, _, _, _, _, _, _, _, rfl⟩
  · -- matchRule
    have hact : ∀ i : Fin L, ∃ e : COElem m k,
        (cqMatchSlot cq m k (L * E) i).map (Term.eval σ) = encCOElem e ∧ COActive T s O e := by
      intro i
      have hm := hS1 (by simp [f, posLit_def, Atom.ground_def, pCOActive_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def])
        (hpos_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)) rfl)
      exact (S1Model_pCOActive_iff hsig).mp hm
    choose V hV_eq hV_act using hact
    have htup : (cqMatchTuple cq m k (L * E)).map (Term.eval σ) = encMatchVec V := by
      dsimp only [cqMatchTuple_def, encMatchVec]
      rw [List.map_flatMap]
      exact List.flatMap_congr (fun i _ => hV_eq i)
    have hvalid : ValidCOMatchBot T s O (fun v => σ (L * E + v)) cq V := by
      refine ⟨fun idx => ?_, hV_act, fun a ha => ?_⟩
      · have heq := hV_eq idx
        dsimp only [cqMatchSlot_def] at heq
        cases hget : cq.terms.get idx with
        | const c =>
          rw [hget, eval_coNamedVec_indVec] at heq
          exact (encCOElem_injective heq).symm
        | var v =>
          intro hv
          simp only [hget, hv, not_false_eq_true, ↓reduceIte, eval_coNamedVec_indVec] at heq
          exact (encCOElem_injective heq).symm
      · have hterm := cq_term_mem_of_atom ha
        have hsig_a := hcq_sig a ha
        cases a with
        | top t => trivial
        | bot t =>
          have hm := hS1 (by simp [f, posLit_def, Atom.ground_def, pBot_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
            (hpos_mem (posLit (pBot f) []) (List.mem_append_right _
              (List.mem_filterMap.mpr ⟨.bot t, ha, rfl⟩)) rfl)
          have hm0 := (S1Model_S0_iff (by simp [f, posLit_def, Atom.ground_def, pBot_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])).mp hm
          exact ((S0Model_pBot_iff hsig).mp hm0).2
        | concept c t =>
          obtain ⟨idx, hidx⟩ := cq_finIdxOf_some_of_mem hterm
          obtain ⟨ic, hic⟩ := tbox_cIdx_some_of_mem hsig_a
          have hm := hS1 (by simp [f, posLit_def, Atom.ground_def, pConceptCO_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
            (hpos_mem (posLit (pConceptCO f m k ic.val) (cqMatchSlot cq m k (L * E) idx))
              (List.mem_append_right _
                (List.mem_filterMap.mpr ⟨.concept c t, ha, by simp only [hidx, hic]; rfl⟩)) rfl)
          obtain ⟨x, hx, hcx⟩ := (S1Model_pConceptCO_iff hsig ic).mp hm
          have hVx : V idx = x := encCOElem_injective ((hV_eq idx).symm.trans hx)
          rw [← hVx] at hcx
          exact ⟨idx, ic, (cq_finIdxOf_eq_some_iff cq).mp hidx, hic, hcx⟩
        | role r t₁ t₂ =>
          obtain ⟨i₁, hi₁⟩ := cq_finIdxOf_some_of_mem hterm.1
          obtain ⟨i₂, hi₂⟩ := cq_finIdxOf_some_of_mem hterm.2
          obtain ⟨jr, hjr⟩ := tbox_rIdx_some_of_mem hsig_a
          have hm := hS1 (by simp [f, posLit_def, Atom.ground_def, pRoleCO_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
            (hpos_mem (posLit (pRoleCO f m k jr.val)
                (cqMatchSlot cq m k (L * E) i₁ ++ cqMatchSlot cq m k (L * E) i₂))
              (List.mem_append_right _
                (List.mem_filterMap.mpr ⟨.role r t₁ t₂, ha, by
                  simp only [hi₁, hi₂, hjr]; rfl⟩)) rfl)
          simp only [posLit_def, Atom.ground_def, List.map_append, hV_eq] at hm
          obtain ⟨x, y, hxy, hrx⟩ := (S1Model_pRoleCO_iff hsig jr).mp hm
          have hsp := List.append_inj hxy (by simp [encCOElem_length, m, k])
          rw [← encCOElem_injective hsp.1, ← encCOElem_injective hsp.2] at hrx
          exact ⟨i₁, i₂, jr, (cq_finIdxOf_eq_some_iff cq).mp hi₁,
            (cq_finIdxOf_eq_some_iff cq).mp hi₂, hjr, hrx⟩
    rw [Atom.ground_def]
    exact (S2Model_pMatch_iff hsig qIdx).mpr ⟨V, htup, _, hvalid⟩
  · -- edgeRules
    cases a with
    | top _ | bot _ | concept _ _ => simp at hax
    | role rn t₁ t₂ =>
      dsimp only at hax
      split at hax
      · rename_i i₁ i₂ jr hi₁ hi₂ hjr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
        rcases hax with rfl | rfl
        · have hm1 := hpos_mem _ List.mem_cons_self rfl
          have hm2 := hS1 (by simp [f, posLit_def, Atom.ground_def, pRoleTr_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
            (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
          have hm3 := hneg_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
          obtain ⟨V, hV, hraw⟩ := (S2Model_pMatch_iff hsig qIdx).mp hm1
          have hs1 := eval_matchSlot_of_matchAllVars hV i₁
          have hs2 := eval_matchSlot_of_matchAllVars hV i₂
          simp only [posLit_def, Atom.ground_def, List.map_append, hs1, hs2] at hm2
          obtain ⟨x, y, hxy, hr1⟩ := (S1Model_pRoleTr_iff hsig jr).mp hm2
          have hsp := List.append_inj hxy (by simp [encCOElem_length])
          rw [← encCOElem_injective hsp.1, ← encCOElem_injective hsp.2] at hr1
          have hninv : ¬ RoleTr T s O (T.invFin jr) (V i₂) (V i₁) := fun hinv => by
            apply hm3
            simp only [negLit_def, Atom.ground_def, List.map_append, hs1, hs2]
            exact (S1Model_pRoleTr_iff hsig (T.invFin jr)).mpr ⟨V i₂, V i₁, rfl, hinv⟩
          exact (S2Model_pFiltEdge_iff hsig qIdx i₁ i₂).mpr
            ⟨V, hV, hraw, rn, t₁, t₂, jr, ha, hjr, Or.inl ⟨(cq_finIdxOf_eq_some_iff cq).mp hi₁,
              (cq_finIdxOf_eq_some_iff cq).mp hi₂, hr1, hninv⟩⟩
        · have hm1 := hpos_mem _ List.mem_cons_self rfl
          have hm2 := hS1 (by simp [f, posLit_def, Atom.ground_def, pRoleTr_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
            (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
          have hm3 := hneg_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
          obtain ⟨V, hV, hraw⟩ := (S2Model_pMatch_iff hsig qIdx).mp hm1
          have hs1 := eval_matchSlot_of_matchAllVars hV i₁
          have hs2 := eval_matchSlot_of_matchAllVars hV i₂
          simp only [posLit_def, Atom.ground_def, List.map_append, hs1, hs2] at hm2
          obtain ⟨x, y, hxy, hr1⟩ := (S1Model_pRoleTr_iff hsig (T.invFin jr)).mp hm2
          have hsp := List.append_inj hxy (by simp [encCOElem_length])
          rw [← encCOElem_injective hsp.1, ← encCOElem_injective hsp.2] at hr1
          have hnfw : ¬ RoleTr T s O jr (V i₁) (V i₂) := fun hfw => by
            apply hm3
            simp only [negLit_def, Atom.ground_def, List.map_append, hs1, hs2]
            exact (S1Model_pRoleTr_iff hsig jr).mpr ⟨V i₁, V i₂, rfl, hfw⟩
          exact (S2Model_pFiltEdge_iff hsig qIdx i₂ i₁).mpr
            ⟨V, hV, hraw, rn, t₁, t₂, jr, ha, hjr, Or.inr ⟨(cq_finIdxOf_eq_some_iff cq).mp hi₁,
              (cq_finIdxOf_eq_some_iff cq).mp hi₂, hr1, hnfw⟩⟩
      · simp at hax
  · -- eqRefl
    obtain ⟨V, hV, hraw⟩ := (S2Model_pMatch_iff hsig qIdx).mp (hpos_mem _ List.mem_cons_self rfl)
    exact (S2Model_pFiltEq_iff hsig qIdx i i).mpr ⟨V, hV, hraw, .refl i⟩
  · -- eqSymm
    obtain ⟨V, hV, hraw, heq⟩ :=
      (S2Model_pFiltEq_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    exact (S2Model_pFiltEq_iff hsig qIdx j i).mpr ⟨V, hV, hraw, .symm heq⟩
  · -- eqTrans
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltEq_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    obtain ⟨V2, hV2, _, h2⟩ := (S2Model_pFiltEq_iff hsig qIdx j l).mp
      (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    have hVeq : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq
    exact (S2Model_pFiltEq_iff hsig qIdx i l).mpr ⟨V, hV, hraw, .trans h1 h2⟩
  · -- eqShareChild
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltEdge_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    obtain ⟨V2, hV2, _, h2⟩ := (S2Model_pFiltEdge_iff hsig qIdx l j).mp
      (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    have hVeq : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq
    exact (S2Model_pFiltEq_iff hsig qIdx i l).mpr ⟨V, hV, hraw, .share_child h1 h2⟩
  · -- eqEqChild
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltEdge_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    obtain ⟨V2, hV2, _, h2⟩ := (S2Model_pFiltEdge_iff hsig qIdx l n).mp
      (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    obtain ⟨V3, hV3, _, h3⟩ := (S2Model_pFiltEq_iff hsig qIdx j n).mp
      (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)
    have hVeq2 : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq2
    have hVeq3 : V = V3 := encMatchVec_injective (hV.symm.trans hV3); subst hVeq3
    exact (S2Model_pFiltEq_iff hsig qIdx i l).mpr ⟨V, hV, hraw, .eq_child h1 h2 h3⟩
  · -- reachBase
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltEdge_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    exact (S2Model_pFiltReach_iff hsig qIdx i j).mpr ⟨V, hV, hraw, .base h1⟩
  · -- reachEqR
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltReach_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    obtain ⟨V2, hV2, _, h2⟩ := (S2Model_pFiltEq_iff hsig qIdx j l).mp
      (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    have hVeq : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq
    exact (S2Model_pFiltReach_iff hsig qIdx i l).mpr ⟨V, hV, hraw, .eq_r h1 h2⟩
  · -- reachEqL
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltReach_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    obtain ⟨V2, hV2, _, h2⟩ := (S2Model_pFiltEq_iff hsig qIdx i l).mp
      (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    have hVeq : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq
    exact (S2Model_pFiltReach_iff hsig qIdx l j).mpr ⟨V, hV, hraw, .eq_l h1 h2⟩
  · -- reachStep
    obtain ⟨V, hV, hraw, h1⟩ :=
      (S2Model_pFiltReach_iff hsig qIdx i j).mp (hpos_mem _ List.mem_cons_self rfl)
    obtain ⟨V2, hV2, _, h2⟩ := (S2Model_pFiltEdge_iff hsig qIdx j l).mp
      (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    have hVeq : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq
    exact (S2Model_pFiltReach_iff hsig qIdx i l).mpr ⟨V, hV, hraw, .step h1 h2⟩
  all_goals
    simp [strat, hornALCHOIQStrat_stratum, pFiltBad_def,
      hornALCHOIQStratumFun_rewPred, catStratum_def] at hstr

theorem S2Model_subset_evalStrata_2 (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    S2Model T uq sigList s O ⊆ R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set E := coAr m k
  let fire2 := @fire_rule_mem R strat O_dom { a | a ∈ s } 2
  have hM1_eq : R.evalStrata strat.stratum O_dom { a | a ∈ s } 2 = S1Model T sigList s O :=
    evalStrata_1_eq_S1Model T hwf uq freeVars sigList s hsig O_dom hO_sub
  have hM1_sub : S1Model T sigList s O ⊆ R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 := by
    rw [← hM1_eq]; exact evalStrata_mono_step R strat.stratum O_dom { a | a ∈ s } 2
  have h0O : 0 ∈ O_dom := hO_sub (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
  have h1O : 1 ∈ O_dom := hO_sub (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
  have h2O : 2 ∈ O_dom := hO_sub (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
  have hsO : s.adom ⊆ O := Finset.subset_union_left
  have hTO : T.nominals ⊆ O := fun x hx => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hσ0 : ∀ _ : ℕ, 0 ∈ O_dom := fun _ => h0O
  have hmem_cq : ∀ (qIdx : Fin uq.length) r,
      r ∈ cqFiltRules T f qIdx.val (uq.get qIdx) → r ∈ R := by
    intro qIdx r hr
    simp only [R, hornALCHOIQProg_def, List.mem_append]
    left; right; exact List.mem_flatMap.mpr ⟨qIdx, List.mem_finRange qIdx, hr⟩
  have hMatch : ∀ (qIdx : Fin uq.length) (V : Fin (uq.get qIdx).terms.length → COElem m k),
      ValidCOMatchRaw T s O (uq.get qIdx) V →
      ⟨pMatch f m k qIdx.val (uq.get qIdx).terms.length, encMatchVec V⟩ ∈
        R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 := by
    intro qIdx V ⟨θ, hfree, hact, hatoms⟩
    let cq := uq.get qIdx
    let L := cq.terms.length
    classical
    let σ_hi : ℕ → ℕ := fun x =>
      if h : ∃ i : Fin L, cq.terms.get i = .var (x - L * E) ∧ (x - L * E) ∉ cq.exVars then
        θ (x - L * E) else 0
    let σ : ℕ → ℕ := setBlock 0 (encMatchVec V) σ_hi
    have hσ_hi : ∀ x, σ_hi x ∈ O_dom := by
      intro x; dsimp only [σ_hi]; split_ifs with h
      · obtain ⟨i, hgi, hnex⟩ := h
        have hVi := hfree i
        rw [hgi] at hVi
        have hVi_eq := hVi hnex
        have hact_i := hact i
        rw [hVi_eq] at hact_i
        exact hO_sub (satFact_nodes_in_O hsO hTO hact_i _ rfl)
      · exact h0O
    have hσm : ∀ x, σ x ∈ O_dom :=
      setBlock_mem (encMatchVec_mem_dom hsO hTO hO_sub h0O h1O h2O hact) hσ_hi
    have hev_all : (matchAllVars E L).map (Term.eval σ) = encMatchVec V :=
      eval_vBlock_setBlock (encMatchVec_length V)
    have hev_slot : ∀ i : Fin L,
        (cqMatchSlot cq m k (L * E) i).map (Term.eval σ) = encCOElem (V i) := by
      intro i
      dsimp only [cqMatchSlot_def]
      have hfi := hfree i
      cases hgi : cq.terms.get i with
      | const c =>
        rw [hgi] at hfi; rw [hfi, eval_coNamedVec_indVec]; rfl
      | var v =>
        rw [hgi] at hfi
        dsimp only
        by_cases hnex : v ∉ cq.exVars
        · simp only [hnex, not_false_eq_true, ↓reduceIte]
          rw [hfi hnex, eval_coNamedVec_indVec]
          have hσv : σ (L * E + v) = θ v := by
            have hge : ¬ (L * E + v < (encMatchVec V).length) := by
              rw [encMatchVec_length]; dsimp only [L, cq, E]; omega
            have hstep : σ (L * E + v) = σ_hi (L * E + v) := by
              simp [σ, setBlock_def, hge]
            rw [hstep]
            dsimp only [σ_hi]
            rw [Nat.add_sub_cancel_left]
            split_ifs with h
            · rfl
            · exact False.elim (h ⟨i, hgi, hnex⟩)
          simp [Term.eval_eq1, hσv]
        · simp only [hnex, ↓reduceIte]; exact eval_matchSlot_of_matchAllVars hev_all i
    have hev_tup : (cqMatchTuple cq m k (L * E)).map (Term.eval σ) = encMatchVec V := by
      dsimp only [cqMatchTuple_def, encMatchVec]
      rw [List.map_flatMap]
      exact List.flatMap_congr (fun i _ => hev_slot i)
    let rMatch : DatalogRule :=
      ⟨⟨pMatch f m k qIdx.val L, cqMatchTuple cq m k (L * E)⟩,
       ((List.finRange L).map fun i => posLit (pCOActive f m k) (cqMatchSlot cq m k (L * E) i)) ++
       (cq.atoms.filterMap fun a =>
         match a with
         | .top _ => none
         | .bot _ => some (posLit (pBot f) [])
         | .concept c t =>
           match cq.terms.finIdxOf? t, T.cIdx c with
           | some idx, some ic =>
             some (posLit (pConceptCO f m k ic.val) (cqMatchSlot cq m k (L * E) idx))
           | _, _ => none
         | .role r t₁ t₂ =>
           match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
           | some i₁, some i₂, some jr =>
             some (posLit (pRoleCO f m k jr.val)
               (cqMatchSlot cq m k (L * E) i₁ ++ cqMatchSlot cq m k (L * E) i₂))
           | _, _, _ => none)⟩
    have hrmem : rMatch ∈ cqFiltRules T f qIdx.val cq := by
      simp only [cqFiltRules_def, List.mem_append, List.mem_singleton]
      left; left; left; left; left; left; left; left; left; left; left; left; left; rfl
    have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
      (by simp [strat, hornALCHOIQStrat_stratum, f, rMatch, pMatch_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
        intro l hl
        simp only [rMatch, List.mem_append, List.mem_map, List.mem_filterMap] at hl
        rcases hl with ⟨i, _, rfl⟩ | ⟨a, ha, hfa⟩
        · exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def, hev_slot]
            exact hM1_sub ((S1Model_pCOActive_iff hsig).mpr ⟨V i, rfl, hact i⟩),
            fun h => by cases h⟩
        · have ha_sat := hatoms a ha
          cases a with
          | top _ => cases hfa
          | bot _ =>
            cases hfa
            exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_nil]
              exact hM1_sub (Or.inl ((S0Model_pBot_iff hsig).mpr ⟨rfl, ha_sat⟩)),
              fun h => by cases h⟩
          | concept c t =>
            dsimp only at hfa
            split at hfa
            · rename_i idx ic hidx hic
              cases hfa
              obtain ⟨idx', ic', hget', hic', hcCO⟩ := ha_sat
              have hidx_eq : idx = idx' := by
                have h2 := (cq_finIdxOf_eq_some_iff cq).mpr hget'
                rw [hidx] at h2; cases h2; rfl
              have hic_eq : ic = ic' := by rw [hic] at hic'; cases hic'; rfl
              subst hidx_eq; subst hic_eq
              exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, hev_slot]
                exact hM1_sub ((S1Model_pConceptCO_iff hsig ic).mpr ⟨V idx, rfl, hcCO⟩),
                fun h => by cases h⟩
            · cases hfa
          | role rn t₁ t₂ =>
            dsimp only at hfa
            split at hfa
            · rename_i i₁ i₂ jr hi₁ hi₂ hjr
              cases hfa
              obtain ⟨i₁', i₂', jr', hg₁', hg₂', hjr', hrCO⟩ := ha_sat
              have h1e : i₁ = i₁' := by
                have := (cq_finIdxOf_eq_some_iff cq).mpr hg₁'; rw [hi₁] at this; cases this; rfl
              have h2e : i₂ = i₂' := by
                have := (cq_finIdxOf_eq_some_iff cq).mpr hg₂'; rw [hi₂] at this; cases this; rfl
              have hjre : jr = jr' := by rw [hjr] at hjr'; cases hjr'; rfl
              subst h1e; subst h2e; subst hjre
              exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_slot]
                exact hM1_sub ((S1Model_pRoleCO_iff hsig jr).mpr ⟨V i₁, V i₂, rfl, hrCO⟩),
                fun h => by cases h⟩
            · cases hfa)
    simp only [rMatch, Atom.instantiate_def, hev_tup] at hfire; exact hfire
  have hEdge : ∀ (qIdx : Fin uq.length) (V : Fin (uq.get qIdx).terms.length → COElem m k)
      (i j : Fin (uq.get qIdx).terms.length),
      ValidCOMatchRaw T s O (uq.get qIdx) V → FiltEdge T s O (uq.get qIdx) V i j →
      ⟨pFiltEdge f m k qIdx.val i.val j.val (uq.get qIdx).terms.length, encMatchVec V⟩ ∈
        R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 := by
    intro qIdx V i j hraw he
    let cq := uq.get qIdx
    let L := cq.terms.length
    have ⟨_, _, hact, _⟩ := hraw
    let σ := setBlock 0 (encMatchVec V) (fun _ => 0)
    have hσm : ∀ x, σ x ∈ O_dom :=
      setBlock_mem (encMatchVec_mem_dom hsO hTO hO_sub h0O h1O h2O hact) hσ0
    have hev_all : (matchAllVars E L).map (Term.eval σ) = encMatchVec V :=
      eval_vBlock_setBlock (encMatchVec_length V)
    have hev_slot : ∀ idx : Fin L, (matchSlot E idx.val).map (Term.eval σ) = encCOElem (V idx) :=
      eval_matchSlot_of_matchAllVars hev_all
    obtain ⟨rn, t₁, t₂, jr, ha, hjr, ⟨hgi, hgj, htr, hninv⟩ | ⟨hgj, hgi, htr, hnfw⟩⟩ := he
    · have hi1 : cq.terms.finIdxOf? t₁ = some i := (cq_finIdxOf_eq_some_iff cq).mpr hgi
      have hi2 : cq.terms.finIdxOf? t₂ = some j := (cq_finIdxOf_eq_some_iff cq).mpr hgj
      have hrmem : ⟨⟨pFiltEdge f m k qIdx.val i.val j.val L, matchAllVars E L⟩,
          [posLit (pMatch f m k qIdx.val L) (matchAllVars E L),
           posLit (pRoleTr f m k jr.val) (matchSlot E i.val ++ matchSlot E j.val),
           negLit (pRoleTr f m k (T.invFin jr).val) (matchSlot E j.val ++ matchSlot E i.val)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨.role rn t₁ t₂, ha, by simp [hi1, hi2, hjr, m, k, E, L]⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEdge_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hMatch qIdx V hraw,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_slot]
              exact hM1_sub ((S1Model_pRoleTr_iff hsig jr).mpr ⟨V i, V j, rfl, htr⟩),
              fun h => by cases h⟩
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, List.map_append, hev_slot]
            rw [hM1_eq]; intro hm
            obtain ⟨x, y, hxy, hinv⟩ := (S1Model_pRoleTr_iff hsig (T.invFin jr)).mp hm
            have hsp := List.append_inj hxy (by simp [encCOElem_length, m, k])
            rw [← encCOElem_injective hsp.1, ← encCOElem_injective hsp.2] at hinv
            exact hninv hinv)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    · have hi1 : cq.terms.finIdxOf? t₁ = some j := (cq_finIdxOf_eq_some_iff cq).mpr hgj
      have hi2 : cq.terms.finIdxOf? t₂ = some i := (cq_finIdxOf_eq_some_iff cq).mpr hgi
      have hrmem : ⟨⟨pFiltEdge f m k qIdx.val i.val j.val L, matchAllVars E L⟩,
          [posLit (pMatch f m k qIdx.val L) (matchAllVars E L),
           posLit (pRoleTr f m k (T.invFin jr).val) (matchSlot E i.val ++ matchSlot E j.val),
           negLit (pRoleTr f m k jr.val) (matchSlot E j.val ++ matchSlot E i.val)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨.role rn t₁ t₂, ha, by simp [hi1, hi2, hjr, m, k, E, L]⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEdge_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hMatch qIdx V hraw,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_slot]
              exact hM1_sub ((S1Model_pRoleTr_iff hsig (T.invFin jr)).mpr ⟨V i, V j, rfl, htr⟩),
              fun h => by cases h⟩
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, List.map_append, hev_slot]
            rw [hM1_eq]; intro hm
            obtain ⟨x, y, hxy, hfw⟩ := (S1Model_pRoleTr_iff hsig jr).mp hm
            have hsp := List.append_inj hxy (by simp [encCOElem_length, m, k])
            rw [← encCOElem_injective hsp.1, ← encCOElem_injective hsp.2] at hfw
            exact hnfw hfw)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
  have hEq : ∀ (qIdx : Fin uq.length) (V : Fin (uq.get qIdx).terms.length → COElem m k)
      (i j : Fin (uq.get qIdx).terms.length),
      ValidCOMatchRaw T s O (uq.get qIdx) V → FiltEqual T s O (uq.get qIdx) V i j →
      ⟨pFiltEq f m k qIdx.val i.val j.val (uq.get qIdx).terms.length, encMatchVec V⟩ ∈
        R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 := by
    intro qIdx V i j hraw heq
    let cq := uq.get qIdx
    let L := cq.terms.length
    have ⟨_, _, hact, _⟩ := hraw
    let σ := setBlock 0 (encMatchVec V) (fun _ => 0)
    have hσm : ∀ x, σ x ∈ O_dom :=
      setBlock_mem (encMatchVec_mem_dom hsO hTO hO_sub h0O h1O h2O hact) hσ0
    have hev_all : (matchAllVars E L).map (Term.eval σ) = encMatchVec V :=
      eval_vBlock_setBlock (encMatchVec_length V)
    induction heq with
    | refl a =>
      have hrmem : ⟨⟨pFiltEq f m k qIdx.val a.val a.val L, matchAllVars E L⟩,
          [posLit (pMatch f m k qIdx.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; left; left; left; left; right
        exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hMatch qIdx V hraw,
            fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @symm a b _ ih =>
      have hrmem : ⟨⟨pFiltEq f m k qIdx.val b.val a.val L, matchAllVars E L⟩,
          [posLit (pFiltEq f m k qIdx.val a.val b.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih,
            fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @trans a b c _ _ ih1 ih2 =>
      have hrmem : ⟨⟨pFiltEq f m k qIdx.val a.val c.val L, matchAllVars E L⟩,
          [posLit (pFiltEq f m k qIdx.val a.val b.val L) (matchAllVars E L),
           posLit (pFiltEq f m k qIdx.val b.val c.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih1,
              fun h => by cases h⟩
          · exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih2,
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @share_child a b c h1 h2 =>
      have hrmem : ⟨⟨pFiltEq f m k qIdx.val a.val c.val L, matchAllVars E L⟩,
          [posLit (pFiltEdge f m k qIdx.val a.val b.val L) (matchAllVars E L),
           posLit (pFiltEdge f m k qIdx.val c.val b.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEdge qIdx V a b hraw h1,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEdge qIdx V c b hraw h2,
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @eq_child a b c d h1 h2 _ ih =>
      have hrmem : ⟨⟨pFiltEq f m k qIdx.val a.val c.val L, matchAllVars E L⟩,
          [posLit (pFiltEdge f m k qIdx.val a.val b.val L) (matchAllVars E L),
           posLit (pFiltEdge f m k qIdx.val c.val d.val L) (matchAllVars E L),
           posLit (pFiltEq f m k qIdx.val b.val d.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_flatMap.mpr ⟨c, List.mem_finRange c,
              List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩⟩⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEdge qIdx V a b hraw h1,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEdge qIdx V c d hraw h2,
              fun h => by cases h⟩
          · exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih,
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
  have hReach : ∀ (qIdx : Fin uq.length) (V : Fin (uq.get qIdx).terms.length → COElem m k)
      (i j : Fin (uq.get qIdx).terms.length),
      ValidCOMatchRaw T s O (uq.get qIdx) V → FiltReach T s O (uq.get qIdx) V i j →
      ⟨pFiltReach f m k qIdx.val i.val j.val (uq.get qIdx).terms.length, encMatchVec V⟩ ∈
        R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 := by
    intro qIdx V i j hraw hrc
    let cq := uq.get qIdx
    let L := cq.terms.length
    have ⟨_, _, hact, _⟩ := hraw
    let σ := setBlock 0 (encMatchVec V) (fun _ => 0)
    have hσm : ∀ x, σ x ∈ O_dom :=
      setBlock_mem (encMatchVec_mem_dom hsO hTO hO_sub h0O h1O h2O hact) hσ0
    have hev_all : (matchAllVars E L).map (Term.eval σ) = encMatchVec V :=
      eval_vBlock_setBlock (encMatchVec_length V)
    induction hrc with
    | @base a b h1 =>
      have hrmem : ⟨⟨pFiltReach f m k qIdx.val a.val b.val L, matchAllVars E L⟩,
          [posLit (pFiltEdge f m k qIdx.val a.val b.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltReach_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEdge qIdx V a b hraw h1,
            fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @eq_r a b c _ heq ih =>
      have hrmem : ⟨⟨pFiltReach f m k qIdx.val a.val c.val L, matchAllVars E L⟩,
          [posLit (pFiltReach f m k qIdx.val a.val b.val L) (matchAllVars E L),
           posLit (pFiltEq f m k qIdx.val b.val c.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltReach_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEq qIdx V b c hraw heq,
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @eq_l a b c _ heq ih =>
      have hrmem : ⟨⟨pFiltReach f m k qIdx.val c.val b.val L, matchAllVars E L⟩,
          [posLit (pFiltReach f m k qIdx.val a.val b.val L) (matchAllVars E L),
           posLit (pFiltEq f m k qIdx.val a.val c.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltReach_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEq qIdx V a c hraw heq,
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
    | @step a b c _ he ih =>
      have hrmem : ⟨⟨pFiltReach f m k qIdx.val a.val c.val L, matchAllVars E L⟩,
          [posLit (pFiltReach f m k qIdx.val a.val b.val L) (matchAllVars E L),
           posLit (pFiltEdge f m k qIdx.val b.val c.val L) (matchAllVars E L)]⟩ ∈
          cqFiltRules T f qIdx.val cq := by
        simp only [cqFiltRules_def, List.mem_append]
        left; left; left; right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩
      have hfire := fire2 (σ := σ) (hmem_cq qIdx _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltReach_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by simp only [posLit_def, Atom.instantiate_def, hev_all]; exact ih,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]; exact hEdge qIdx V b c hraw he,
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
  intro g hg
  rcases hg with h1 | ⟨qIdx, ⟨hp, V, ha, hraw⟩ | ⟨i, j, hp, V, ha, hraw, he⟩ |
    ⟨i, j, hp, V, ha, hraw, heq⟩ | ⟨i, j, hp, V, ha, hraw, hrc⟩⟩
  · exact hM1_sub h1
  · cases g; dsimp only at hp ha; subst hp ha; exact hMatch qIdx V hraw
  · cases g; dsimp only at hp ha; subst hp ha; exact hEdge qIdx V i j hraw he
  · cases g; dsimp only at hp ha; subst hp ha; exact hEq qIdx V i j hraw heq
  · cases g; dsimp only at hp ha; subst hp ha; exact hReach qIdx V i j hraw hrc

theorem evalStrata_2_eq_S2Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (hqSig : uq.OverTBox T) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 = S2Model T uq sigList s O :=
  Set.Subset.antisymm
    (evalStrata_2_subset_S2Model T hwf uq freeVars sigList s hsig hqSig O_dom hO_sub)
    (S2Model_subset_evalStrata_2 T hwf uq freeVars sigList s hsig O_dom hO_sub)

theorem encMatchVec_def {m k L : ℕ} (V : Fin L → COElem m k) :
    encMatchVec V = (List.finRange L).flatMap (fun i => encCOElem (V i)) := rfl

end

end Papers.arxiv_2203_09361
