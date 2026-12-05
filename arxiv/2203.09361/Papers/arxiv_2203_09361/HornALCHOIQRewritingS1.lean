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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingS0

public section

namespace Papers.arxiv_2203_09361

/-! ### Encoding of `COElem` as Fixed-Length `coAr m k` Bit/Object Vectors -/

/-- Encode a canonical-model element `e : COElem m k` as a length-`coAr m k` vector of `ℕ`:
- `.named u` → `[1] ++ encNode u ++ replicate k 0 ++ [0]`
- `.anon R X c` → `[0, 0, 0] ++ encCSet X ++ encRSet R ++ [c.val]`. -/
@[expose]
def encCOElem {m k : ℕ} : COElem m k → List ℕ
  | .named u => [1] ++ encNode u ++ List.replicate k 0 ++ [0]
  | .anon R X c => [0, 0, 0] ++ encCSet X ++ encRSet R ++ [c.val]

theorem encCOElem_length {m k : ℕ} (e : COElem m k) : (encCOElem e).length = coAr m k := by
  cases e with
  | named u =>
    simp [encCOElem, encNode_length, nodeAr_def, coAr_def]; omega
  | anon R X c =>
    simp [encCOElem, encCSet_length, encRSet_length, coAr_def]; omega

theorem encCOElem_injective {m k : ℕ} : Function.Injective (encCOElem (m := m) (k := k)) := by
  intro e₁ e₂ h
  cases e₁ with
  | named u₁ =>
    cases e₂ with
    | named u₂ =>
      simp only [encCOElem, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      have h1 := List.append_inj_left' h (by simp)
      have h2 := List.append_inj_left' h1 (by simp)
      exact congrArg COElem.named (encNode_injective h2)
    | anon _ _ _ =>
      simp [encCOElem] at h
  | anon R₁ X₁ c₁ =>
    cases e₂ with
    | named _ =>
      simp [encCOElem] at h
    | anon R₂ X₂ c₂ =>
      simp only [encCOElem, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      have h12 := List.append_inj h (by simp [encCSet_length, encRSet_length])
      have hc : c₁ = c₂ := Fin.ext (by simpa using h12.2)
      have h1 := List.append_inj h12.1 (by simp [encCSet_length])
      rw [encRSet_injective h1.2, encCSet_injective h1.1, hc]
theorem eval_coAnonVec_eq_encCOElem {m k : ℕ} {xs rs : List ℕ} {cv : ℕ} {e : COElem m k}
    (hxs : xs.length = m) (hrs : rs.length = k)
    (heq : [0, 0, 0] ++ xs ++ rs ++ [cv] = encCOElem e) :
    ∃ R X c, e = .anon R X c ∧ xs = encCSet X ∧ rs = encRSet R ∧ cv = c.val := by
  cases e with
  | named u =>
    simp [encCOElem] at heq
  | anon R X c =>
    simp only [encCOElem, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
    have h12 := List.append_inj heq (by simp [hxs, hrs, encCSet_length, encRSet_length])
    have h1 := List.append_inj h12.1 (by simp [hxs, encCSet_length])
    exact ⟨R, X, c, rfl, h1.1, h1.2, by simpa using h12.2⟩
theorem eval_split_co_pair {m k : ℕ} {a b : List ℕ} {x y : COElem m k}
    (ha : a.length = coAr m k) (heq : a ++ b = encCOElem x ++ encCOElem y) :
    a = encCOElem x ∧ b = encCOElem y :=
  List.append_inj heq (by rw [ha, encCOElem_length])

/-! ### Active Elements of `C_O` and Domain Bounds -/

/-- Whether `e : COElem` is active in the 3-colored canonical model `C_O`. -/
@[expose]
def COActive (T : HornALCHOIQTBox) (s : State) (O : Finset ℕ)
    (e : COElem T.concepts.length T.roles.length) : Prop :=
  match e with
  | .named u => SatFact T s O (.named u)
  | .anon R X c => ∃ r0 y, RoleTr T s O r0 y (.anon R X c)
theorem roleTr_coActive {T : HornALCHOIQTBox} {s : State} {O : Finset ℕ} {j x y}
    (h : RoleTr T s O j x y) : COActive T s O x ∧ COActive T s O y := by
  cases h with
  | named_named hu _ hv => exact ⟨hu, hv⟩
  | named_named_inv hu _ hv => exact ⟨hv, hu⟩
  | named_to_anon hu hR hnY hj => exact ⟨hu, j, .named _, .named_to_anon hu hR hnY hj⟩
  | anon_to_anon_inc hprev hS hnZ hj hle =>
    exact ⟨⟨_, _, hprev⟩, j, _, .anon_to_anon_inc hprev hS hnZ hj hle⟩
  | anon_to_anon_same hprev hS hnZ hj hnle =>
    exact ⟨⟨_, _, hprev⟩, j, _, .anon_to_anon_same hprev hS hnZ hj hnle⟩
  | anon_to_named hprev _ hnz => exact ⟨⟨_, _, hprev⟩, hnz⟩
  | anon_to_named_inv hprev _ hnz => exact ⟨hnz, _, _, hprev⟩
theorem coActive_encCOElem_mem_O {T : HornALCHOIQTBox} {s : State} {O : Finset ℕ}
    (h0 : 0 ∈ O) (h1 : 1 ∈ O) (h2 : 2 ∈ O)
    (hsO : s.adom ⊆ O) (hTO : T.nominals ⊆ O)
    {e : COElem T.concepts.length T.roles.length} (hact : COActive T s O e) :
    ∀ a ∈ encCOElem e, a ∈ O := by
  cases e with
  | named u =>
    intro a ha
    have huO := satFact_nodes_in_O hsO hTO hact
    simp only [encCOElem, List.mem_append, List.mem_singleton, List.mem_replicate] at ha
    rcases ha with ((rfl | hu) | ⟨_, rfl⟩) | rfl
    · exact h1
    · exact encNode_mem_O h0 h1 huO a hu
    · exact h0
    · exact h0
  | anon R X c =>
    intro a ha
    simp only [encCOElem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (((rfl | rfl | rfl) | hX) | hR) | rfl
    · exact h0
    · exact h0
    · exact h0
    · rcases encCSet_bits X a hX with rfl | rfl <;> assumption
    · rcases encRSet_bits R a hR with rfl | rfl <;> assumption
    · have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
      rcases hc3 with h | h | h <;> rw [h] <;> assumption

/-! ### Exact Stratum-1 Model `S1Model` -/

/-- Exact characterization of Stratum 1 (`M₁ = R.evalStrata ... 2`) of `hornALCHOIQProg`. -/
@[expose]
def S1Model (T : HornALCHOIQTBox) (sigList : List PredSym) (s : State) (O : Finset ℕ) :
    Set GroundAtom :=
  let f := rewFreshId T sigList
  let m := T.concepts.length
  let k := T.roles.length
  { g |
    g ∈ S0Model T sigList s O ∨
    (∃ jr : Fin k, g.pred = pRoleTr f m k jr.val ∧
      ∃ x y, g.args = encCOElem x ++ encCOElem y ∧ RoleTr T s O jr x y) ∨
    (g.pred = pCOActive f m k ∧
      ∃ x, g.args = encCOElem x ∧ COActive T s O x) ∨
    (∃ ic : Fin m, g.pred = pConceptCO f m k ic.val ∧
      ∃ x, g.args = encCOElem x ∧ ConceptCO T s O ic x) ∨
    (∃ jr : Fin k, g.pred = pRoleCO f m k jr.val ∧
      ∃ x y, g.args = encCOElem x ++ encCOElem y ∧ RoleCO T s O jr x y) ∨
    (g.pred = pCOEq f m k ∧
      ∃ x y, g.args = encCOElem x ++ encCOElem y ∧
        COActive T s O x ∧ COActive T s O y ∧ COEq T s O x y) }
private theorem S0Model_ne_cat_ge11 {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {g : GroundAtom}
    (hg : g ∈ S0Model T sigList s O) {cat idx ar : ℕ} (hcat : 11 ≤ cat) :
    g.pred ≠ rewPred (rewFreshId T sigList) cat idx ar := by
  intro heq
  rcases hg with hs | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ |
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
  all_goals
    rw [hp] at heq
    have h := rewPred_cat_of_eq heq
    omega
theorem S1Model_S0_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State} {O : Finset ℕ}
    {g : GroundAtom} (h0 : hornALCHOIQStratumFun (rewFreshId T sigList) g.pred = 0) :
    g ∈ S1Model T sigList s O ↔ g ∈ S0Model T sigList s O := by
  constructor
  · rintro (h | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩)
    · exact h
    all_goals
      rw [hp] at h0
      simp [pRoleTr_def, pCOActive_def, pConceptCO_def, pRoleCO_def, pCOEq_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at h0
  · exact Or.inl
theorem S1Model_pRoleTr_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset)
    (jr : Fin T.roles.length) {args : List ℕ} :
    ⟨pRoleTr (rewFreshId T sigList) T.concepts.length T.roles.length jr.val, args⟩ ∈
      S1Model T sigList s O ↔
    ∃ x y, args = encCOElem x ++ encCOElem y ∧ RoleTr T s O jr x y := by
  constructor
  · rintro (h0 | ⟨j', hp, x, y, ha, hr⟩ | ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩)
    · exact False.elim (S0Model_ne_cat_ge11 hsig h0 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp
      have hj : j' = jr := Fin.ext h.2.1.symm
      subst hj; exact ⟨x, y, ha, hr⟩
    all_goals
      have h := rewPred_cat_of_eq hp; omega
  · rintro ⟨x, y, ha, hr⟩
    exact Or.inr (Or.inl ⟨jr, rfl, x, y, ha, hr⟩)
theorem S1Model_pCOActive_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pCOActive (rewFreshId T sigList) T.concepts.length T.roles.length, args⟩ ∈
      S1Model T sigList s O ↔
    ∃ x, args = encCOElem x ∧ COActive T s O x := by
  constructor
  · rintro (h0 | ⟨_, hp, _⟩ | ⟨_, x, ha, hx⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩)
    · exact False.elim (S0Model_ne_cat_ge11 hsig h0 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp; omega
    · exact ⟨x, ha, hx⟩
    all_goals
      have h := rewPred_cat_of_eq hp; omega
  · rintro ⟨x, ha, hx⟩
    exact Or.inr (Or.inr (Or.inl ⟨rfl, x, ha, hx⟩))
theorem S1Model_pConceptCO_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset)
    (ic : Fin T.concepts.length) {args : List ℕ} :
    ⟨pConceptCO (rewFreshId T sigList) T.concepts.length T.roles.length ic.val, args⟩ ∈
      S1Model T sigList s O ↔
    ∃ x, args = encCOElem x ∧ ConceptCO T s O ic x := by
  constructor
  · rintro (h0 | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨i', hp, x, ha, hc⟩ | ⟨_, hp, _⟩ | ⟨hp, _⟩)
    · exact False.elim (S0Model_ne_cat_ge11 hsig h0 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp
      have hi : i' = ic := Fin.ext h.2.1.symm
      subst hi; exact ⟨x, ha, hc⟩
    all_goals
      have h := rewPred_cat_of_eq hp; omega
  · rintro ⟨x, ha, hc⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ic, rfl, x, ha, hc⟩)))
theorem S1Model_pRoleCO_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset)
    (jr : Fin T.roles.length) {args : List ℕ} :
    ⟨pRoleCO (rewFreshId T sigList) T.concepts.length T.roles.length jr.val, args⟩ ∈
      S1Model T sigList s O ↔
    ∃ x y, args = encCOElem x ++ encCOElem y ∧ RoleCO T s O jr x y := by
  constructor
  · rintro (h0 | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨j', hp, x, y, ha, hr⟩ | ⟨hp, _⟩)
    · exact False.elim (S0Model_ne_cat_ge11 hsig h0 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp
      have hj : j' = jr := Fin.ext h.2.1.symm
      subst hj; exact ⟨x, y, ha, hr⟩
    · have h := rewPred_cat_of_eq hp; omega
  · rintro ⟨x, y, ha, hr⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨jr, rfl, x, y, ha, hr⟩))))
theorem S1Model_pCOEq_iff {T : HornALCHOIQTBox} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {args : List ℕ} :
    ⟨pCOEq (rewFreshId T sigList) T.concepts.length T.roles.length, args⟩ ∈
      S1Model T sigList s O ↔
    ∃ x y, args = encCOElem x ++ encCOElem y ∧
      COActive T s O x ∧ COActive T s O y ∧ COEq T s O x y := by
  constructor
  · rintro (h0 | ⟨_, hp, _⟩ | ⟨hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, hp, _⟩ | ⟨_, x, y, ha, hax, hay, heq⟩)
    · exact False.elim (S0Model_ne_cat_ge11 hsig h0 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp; omega
    · have h := rewPred_cat_of_eq hp; omega
    · exact ⟨x, y, ha, hax, hay, heq⟩
  · rintro ⟨x, y, ha, hax, hay, heq⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, x, y, ha, hax, hay, heq⟩))))

/-! ### Helper: Only `stratum1Rules` Has Stratum 1 -/
private theorem stratum_ne_one_of_part0 {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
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
private theorem stratum_ge_two_of_cqFiltRules {T : HornALCHOIQTBox} {f qIdx : ℕ} {cq : CQ}
    {r : DatalogRule} (hr : r ∈ cqFiltRules T f qIdx cq) :
    2 ≤ hornALCHOIQStratumFun f r.head.pred := by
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
  all_goals
    simp [pFiltEq_def, pFiltReach_def, pFiltBad_def, hornALCHOIQStratumFun_rewPred, catStratum_def]
private theorem stratum_eq_four_of_ansRules {T : HornALCHOIQTBox} {uq : UCQ} {freeVars : List ℕ}
    {f : ℕ} {r : DatalogRule} (hr : r ∈ ansRules T uq freeVars f) :
    hornALCHOIQStratumFun f r.head.pred = 4 := by
  simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨_, _, rfl⟩ <;>
    simp [pAns_def, hornALCHOIQStratumFun_rewPred, catStratum_def]

/-! ### Stratum-1 Soundness (`M₁ ⊆ S1Model`) -/
theorem evalStrata_1_subset_S1Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 2 ⊆ S1Model T sigList s O := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  set E := coAr m k
  have hM0 : R.evalStrata strat.stratum O_dom { a | a ∈ s } 1 = S0Model T sigList s O :=
    evalStrata_0_eq_S0Model T hwf uq freeVars sigList s hsig O_dom hO_sub
  change OrderHom.lfp
    (stratumStep R strat.stratum 1 O_dom (R.evalStrata strat.stratum O_dom { a | a ∈ s } 1)) ⊆
    S1Model T sigList s O
  rw [hM0]; apply OrderHom.lfp_le
  intro g hg; rcases hg with hbase | ⟨r, hr, hst, σ, _, hbody, rfl⟩
  · exact Or.inl hbase
  have hpos_mem : ∀ l ∈ r.body, l.pos = true → l.atom.ground σ ∈ S1Model T sigList s O := by
    intro l hl hp; have h := hbody l hl; simp only [Literal.holdsAt_def, hp,
      ↓reduceIte] at h; exact h
  have hneg_mem : ∀ l ∈ r.body, l.pos = false → l.atom.ground σ ∉ S0Model T sigList s O := by
    intro l hl hp; have h := hbody l hl; simp only [Literal.holdsAt_def, hp] at h; exact h
  have hS0 : ∀ {a : GroundAtom}, hornALCHOIQStratumFun f a.pred = 0 →
      a ∈ S1Model T sigList s O → a ∈ S0Model T sigList s O := fun h0 ha =>
    (S1Model_S0_iff h0).mp ha
  simp only [R, hornALCHOIQProg_def, List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exfalso
    have h0 := stratum_ne_one_of_part0 (T := T) (uq := uq) (sigList := sigList) (Or.inl h1)
    change hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 1 at hst; omega
  · exfalso
    have h0 := stratum_ne_one_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inl h2))
    change hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 1 at hst; omega
  · exfalso
    have h0 := stratum_ne_one_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inr (Or.inl h3)))
    change hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 1 at hst; omega
  · exfalso
    have h0 := stratum_ne_one_of_part0 (T := T) (uq := uq) (sigList := sigList)
      (Or.inr (Or.inr (Or.inr h4)))
    change hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 1 at hst; omega
  -- Only Part 5 (stratum1Rules) has stratum 1!
  · simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at h5
    rcases h5 with (((((⟨jr, _, hrt⟩ | rfl) | ⟨r0, _, rfl⟩) | ⟨ic, _, hcc⟩) |
      ⟨jr, _, hrc⟩) | (rfl | rfl))
    -- 1. roleTrRules
    · rcases hrt with (rfl | rfl | rfl) | ⟨r0, _, rfl | rfl | rfl | rfl⟩
      · -- rNamedNamed
        have hm1 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ List.mem_cons_self rfl)
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRole_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2 hm3
        obtain ⟨u, hu, hnu⟩ := (S0Model_pNamed_iff hsig).mp hm1
        obtain ⟨u', v, h2, hrel⟩ := (S0Model_pRole_iff hsig jr).mp hm2
        obtain ⟨hu', hv⟩ := eval_split_node_pair (by simp [vBlock_def]) h2
        have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
        obtain ⟨v', hv', hnv⟩ := (S0Model_pNamed_iff hsig).mp hm3
        have hvv' : v = v' := encNode_injective (hv.symm.trans hv'); subst hvv'
        rw [Atom.ground_def]; simp only [List.map_append, eval_coNamedVec, hu, hv]
        exact (S1Model_pRoleTr_iff hsig jr).mpr ⟨.named u, .named v, rfl, .named_named hnu hrel hnv⟩
      · -- rNamedNamedInv
        have hm1 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ List.mem_cons_self rfl)
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRole_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2 hm3
        obtain ⟨u, hu, hnu⟩ := (S0Model_pNamed_iff hsig).mp hm1
        obtain ⟨u', v, h2, hrel⟩ := (S0Model_pRole_iff hsig (T.invFin jr)).mp hm2
        obtain ⟨hu', hv⟩ := eval_split_node_pair (by simp [vBlock_def]) h2
        have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
        obtain ⟨v', hv', hnv⟩ := (S0Model_pNamed_iff hsig).mp hm3
        have hvv' : v = v' := encNode_injective (hv.symm.trans hv'); subst hvv'
        rw [Atom.ground_def]; simp only [List.map_append, eval_coNamedVec, hu, hv]
        have htr := RoleTr.named_named_inv hnu hrel hnv
        rw [T.invFin_invFin hwf jr] at htr
        exact (S1Model_pRoleTr_iff hsig jr).mpr ⟨.named v, .named u, rfl, htr⟩
      · -- rNamedToAnon
        have hm1 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ List.mem_cons_self rfl)
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRoles_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hneg_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        simp only [posLit_def, negLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2 hm3
        obtain ⟨u, hu, hnu⟩ := (S0Model_pNamed_iff hsig).mp hm1
        obtain ⟨Rs, u', v, h2, hR⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hrr, hu', hv⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h2
        have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
        obtain ⟨Y, rfl, hY⟩ := eval_anonVec_eq_encNode hv
        have hjr : jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        have hnY : ¬ SatFact T s O (.named (.anon Y)) := fun h =>
          hm3 ((S0Model_pNamed_iff hsig).mpr ⟨.anon Y, hv, h⟩)
        rw [Atom.ground_def]
        simp only [List.map_append, eval_coNamedVec, eval_coAnonVec, eval_list_set_const,
          Term.eval_eq2, hu, hY, hrr]
        exact (S1Model_pRoleTr_iff hsig jr).mpr
          ⟨.named u, .anon Rs Y 0, rfl, .named_to_anon hnu hR hnY hjr⟩
      · -- rInc
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRoles_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hneg_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pAnonLe_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) rfl)
        have hm5 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNextCol_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl)
        simp only [posLit_def, negLit_def, Atom.ground_def, List.map_append, eval_coAnonVec,
          eval_anonVec,
          eval_list_set_const, List.map_cons, List.map_nil, Term.eval_eq1] at hm1 hm2 hm3 hm4 hm5
        obtain ⟨z, e1, h1, hprev⟩ := (S1Model_pRoleTr_iff hsig r0).mp hm1
        obtain ⟨_, he1⟩ := eval_split_co_pair (by simp [vBlock_def]) h1
        obtain ⟨R1, X1, c1, rfl, hX1, hR1, hc1⟩ :=
          eval_coAnonVec_eq_encCOElem (by simp [vBlock_def]) (by simp [vBlock_def]) he1
        obtain ⟨Ss, u1, v1, h2, hS⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hss, hu1, hv1⟩ := eval_split_roles (by simp [
          vBlock_def]) (by simp [vBlock_def, nodeAr_def]) h2
        obtain ⟨X1', hx1eq, hX1'⟩ := eval_anonVec_eq_encNode hu1
        have hX1eq : X1 = X1' := encCSet_injective (hX1.symm.trans hX1')
        subst hX1eq; subst hx1eq; obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hv1
        have hjr : jr ∈ Ss := encCSet_set_eq_self_iff (by simp [vBlock_def]) hss
        have hnZ : ¬ SatFact T s O (.named (.anon Z)) := fun h =>
          hm3 ((S0Model_pNamed_iff hsig).mpr ⟨.anon Z, hv1, h⟩)
        obtain ⟨R1', Ss', X1'', Z', h4, hle⟩ := (S0Model_pAnonLe_iff hsig).mp hm4
        have h4s : encRSet R1 ++ encCSet X1 ++ encRSet Ss ++ encCSet Z =
            encRSet R1' ++ encCSet X1'' ++ encRSet Ss' ++ encCSet Z' := by
          rw [← hR1, ← hX1, ← hss, ← hZ]; exact h4
        have h4a := List.append_inj h4s (by simp [encRSet_length, encCSet_length])
        have h4b := List.append_inj h4a.1 (by simp [encRSet_length, encCSet_length])
        have h4c := List.append_inj h4b.1 (by simp [encRSet_length])
        have hR1eq := encRSet_injective h4c.1
        have hX1eq2 := encCSet_injective h4c.2
        have hSseq := encRSet_injective h4b.2
        have hZeq := encCSet_injective h4a.2
        subst hR1eq; subst hX1eq2; subst hSseq; subst hZeq
        obtain ⟨c1', h5⟩ := (S0Model_pNextCol_iff hsig).mp hm5
        simp only [List.cons.injEq, and_true] at h5
        have hc1eq : c1 = c1' := Fin.ext (hc1.symm.trans h5.1)
        subst hc1eq; rw [Atom.ground_def]
        simp only [List.map_append, eval_coAnonVec, eval_list_set_const, Term.eval_eq1,
          hX1, hR1, hc1, hZ, hss, h5.2]
        exact (S1Model_pRoleTr_iff hsig jr).mpr
          ⟨.anon R1 X1 c1, .anon Ss Z (nextColor c1), rfl,
           .anon_to_anon_inc hprev hS hnZ hjr hle⟩
      · -- rSame
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRoles_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hneg_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hneg_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        simp only [posLit_def, negLit_def, Atom.ground_def, List.map_append, eval_coAnonVec,
          eval_anonVec,
          eval_list_set_const, Term.eval_eq1] at hm1 hm2 hm3 hm4
        obtain ⟨z, e1, h1, hprev⟩ := (S1Model_pRoleTr_iff hsig r0).mp hm1
        obtain ⟨_, he1⟩ := eval_split_co_pair (by simp [vBlock_def]) h1
        obtain ⟨R1, X1, c1, rfl, hX1, hR1, hc1⟩ :=
          eval_coAnonVec_eq_encCOElem (by simp [vBlock_def]) (by simp [vBlock_def]) he1
        obtain ⟨Ss, u1, v1, h2, hS⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hss, hu1, hv1⟩ := eval_split_roles (by simp [
          vBlock_def]) (by simp [vBlock_def, nodeAr_def]) h2
        obtain ⟨X1', hx1eq, hX1'⟩ := eval_anonVec_eq_encNode hu1
        have hX1eq : X1 = X1' := encCSet_injective (hX1.symm.trans hX1')
        subst hX1eq; subst hx1eq; obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hv1
        have hjr : jr ∈ Ss := encCSet_set_eq_self_iff (by simp [vBlock_def]) hss
        have hnZ : ¬ SatFact T s O (.named (.anon Z)) := fun h =>
          hm3 ((S0Model_pNamed_iff hsig).mpr ⟨.anon Z, hv1, h⟩)
        have hnle : ¬ anonLe (R1, X1) (Ss, Z) := fun hle => by
          apply hm4; apply (S0Model_pAnonLe_iff hsig).mpr
          exact ⟨R1, Ss, X1, Z, by rw [hR1, hX1, hss, hZ], hle⟩
        rw [Atom.ground_def]
        simp only [List.map_append, eval_coAnonVec, eval_list_set_const, Term.eval_eq1,
          hX1, hR1, hc1, hZ, hss]
        exact (S1Model_pRoleTr_iff hsig jr).mpr
          ⟨.anon R1 X1 c1, .anon Ss Z c1, rfl,
           .anon_to_anon_same hprev hS hnZ hjr hnle⟩
      · -- rToNamed
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRole_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_coAnonVec, eval_anonVec,
          Term.eval_eq1] at hm1 hm2 hm3
        obtain ⟨z, e1, h1, hprev⟩ := (S1Model_pRoleTr_iff hsig r0).mp hm1
        obtain ⟨_, he1⟩ := eval_split_co_pair (by simp [vBlock_def]) h1
        obtain ⟨R1, X1, c1, rfl, hX1, hR1, hc1⟩ :=
          eval_coAnonVec_eq_encCOElem (by simp [vBlock_def]) (by simp [vBlock_def]) he1
        obtain ⟨u1, w, h2, hrel⟩ := (S0Model_pRole_iff hsig jr).mp hm2
        obtain ⟨hu1, hw⟩ := eval_split_node_pair (by simp [vBlock_def, nodeAr_def]) h2
        obtain ⟨X1', hx1eq, hX1'⟩ := eval_anonVec_eq_encNode hu1
        have hX1eq : X1 = X1' := encCSet_injective (hX1.symm.trans hX1')
        subst hX1eq; subst hx1eq; obtain ⟨w', hw', hnw⟩ := (S0Model_pNamed_iff hsig).mp hm3
        have hww' : w = w' := encNode_injective (hw.symm.trans hw'); subst hww'
        rw [Atom.ground_def]
        simp only [List.map_append, eval_coAnonVec, eval_coNamedVec, Term.eval_eq1,
          hX1, hR1, hc1, hw]
        exact (S1Model_pRoleTr_iff hsig jr).mpr
          ⟨.anon R1 X1 c1, .named w, rfl, .anon_to_named hprev hrel hnw⟩
      · -- rToNamedInv
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pRole_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        have hm3 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_coAnonVec, eval_anonVec,
          Term.eval_eq1] at hm1 hm2 hm3
        obtain ⟨z, e1, h1, hprev⟩ := (S1Model_pRoleTr_iff hsig r0).mp hm1
        obtain ⟨_, he1⟩ := eval_split_co_pair (by simp [vBlock_def]) h1
        obtain ⟨R1, X1, c1, rfl, hX1, hR1, hc1⟩ :=
          eval_coAnonVec_eq_encCOElem (by simp [vBlock_def]) (by simp [vBlock_def]) he1
        obtain ⟨u1, w, h2, hrel⟩ := (S0Model_pRole_iff hsig (T.invFin jr)).mp hm2
        obtain ⟨hu1, hw⟩ := eval_split_node_pair (by simp [vBlock_def, nodeAr_def]) h2
        obtain ⟨X1', hx1eq, hX1'⟩ := eval_anonVec_eq_encNode hu1
        have hX1eq : X1 = X1' := encCSet_injective (hX1.symm.trans hX1')
        subst hX1eq; subst hx1eq; obtain ⟨w', hw', hnw⟩ := (S0Model_pNamed_iff hsig).mp hm3
        have hww' : w = w' := encNode_injective (hw.symm.trans hw'); subst hww'
        rw [Atom.ground_def]
        simp only [List.map_append, eval_coAnonVec, eval_coNamedVec, Term.eval_eq1,
          hX1, hR1, hc1, hw]
        have htr := RoleTr.anon_to_named_inv hprev hrel hnw
        rw [T.invFin_invFin hwf jr] at htr
        exact (S1Model_pRoleTr_iff hsig jr).mpr ⟨.named w, .anon R1 X1 c1, rfl, htr⟩
    -- 2. coActiveNamed
    · have hm := hS0 (by simp [
        f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
      catStratum_def])
        (hpos_mem _ List.mem_cons_self rfl)
      simp only [posLit_def, Atom.ground_def] at hm
      obtain ⟨u, hu, hnu⟩ := (S0Model_pNamed_iff hsig).mp hm
      rw [Atom.ground_def]; simp only [eval_coNamedVec, hu]
      exact (S1Model_pCOActive_iff hsig).mpr ⟨.named u, rfl, hnu⟩
    -- 3. coActiveAnon
    · have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def, List.map_append, eval_coAnonVec, Term.eval_eq1] at hm
      obtain ⟨y, e1, h1, hprev⟩ := (S1Model_pRoleTr_iff hsig r0).mp hm
      obtain ⟨_, he1⟩ := eval_split_co_pair (by simp [vBlock_def]) h1
      obtain ⟨R1, X1, c1, rfl, hX1, hR1, hc1⟩ :=
        eval_coAnonVec_eq_encCOElem (by simp [vBlock_def]) (by simp [vBlock_def]) he1
      rw [Atom.ground_def]; simp only [eval_coAnonVec, Term.eval_eq1, hX1, hR1, hc1]
      exact (S1Model_pCOActive_iff hsig).mpr ⟨.anon R1 X1 c1, rfl, r0, y, hprev⟩
    -- 4. conceptCORules
    · rcases hcc with rfl | ⟨r0, _, rfl⟩
      · have hm1 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
        catStratum_def])
          (hpos_mem _ List.mem_cons_self rfl)
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pConcept_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        simp only [posLit_def, Atom.ground_def] at hm1 hm2
        obtain ⟨u, hu, hnu⟩ := (S0Model_pNamed_iff hsig).mp hm1
        obtain ⟨u', hu', hcu⟩ := (S0Model_pConcept_iff hsig ic).mp hm2
        have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
        rw [Atom.ground_def]; simp only [eval_coNamedVec, hu]
        exact (S1Model_pConceptCO_iff hsig ic).mpr ⟨.named u, rfl, hnu, hcu⟩
      · have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hS0 (by simp [
          f, posLit_def, Atom.ground_def, pConcept_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
          (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_coAnonVec, eval_anonVec,
          Term.eval_eq1] at hm1 hm2
        obtain ⟨y, e1, h1, hprev⟩ := (S1Model_pRoleTr_iff hsig r0).mp hm1
        obtain ⟨_, he1⟩ := eval_split_co_pair (by simp [vBlock_def]) h1
        obtain ⟨R1, X1, c1, rfl, hX1, hR1, hc1⟩ :=
          eval_coAnonVec_eq_encCOElem (by simp [vBlock_def]) (by simp [vBlock_def]) he1
        obtain ⟨u1, hu1, hcu⟩ := (S0Model_pConcept_iff hsig ic).mp hm2
        obtain ⟨X1', hx1eq, hX1'⟩ := eval_anonVec_eq_encNode hu1
        have hX1eq : X1 = X1' := encCSet_injective (hX1.symm.trans hX1')
        subst hX1eq; subst hx1eq
        rw [Atom.ground_def]; simp only [eval_coAnonVec, Term.eval_eq1, hX1, hR1, hc1]
        exact (S1Model_pConceptCO_iff hsig ic).mpr
          ⟨.anon R1 X1 c1, rfl, ⟨r0, y, hprev⟩, hcu⟩
    -- 5. roleCORules
    · rcases hrc with rfl | rfl
      · have hm := hpos_mem _ List.mem_cons_self rfl
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm
        obtain ⟨x, y, heq, htr⟩ := (S1Model_pRoleTr_iff hsig jr).mp hm
        obtain ⟨hx, hy⟩ := eval_split_co_pair (by simp [vBlock_def]) heq
        rw [Atom.ground_def]; simp only [List.map_append, hx, hy]
        exact (S1Model_pRoleCO_iff hsig jr).mpr ⟨x, y, rfl, Or.inl htr⟩
      · have hm := hpos_mem _ List.mem_cons_self rfl
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm
        obtain ⟨y, x, heq, htr⟩ := (S1Model_pRoleTr_iff hsig (T.invFin jr)).mp hm
        obtain ⟨hy, hx⟩ := eval_split_co_pair (by simp [vBlock_def]) heq
        rw [Atom.ground_def]; simp only [List.map_append, hx, hy]
        exact (S1Model_pRoleCO_iff hsig jr).mpr ⟨x, y, rfl, Or.inr htr⟩
    -- 6. coEqRefl
    · have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def] at hm
      obtain ⟨x, hx, hax⟩ := (S1Model_pCOActive_iff hsig).mp hm
      rw [Atom.ground_def]; simp only [List.map_append, hx]
      refine (S1Model_pCOEq_iff hsig).mpr ⟨x, x, rfl, hax, hax, ?_⟩
      cases x <;> simp [COEq_eq1, COEq_eq2]
    -- 7. coEqNamed
    · have hm1 := hS0 (by simp [
        f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
      catStratum_def])
        (hpos_mem _ List.mem_cons_self rfl)
      have hm2 := hS0 (by simp [
        f, posLit_def, Atom.ground_def, pNamed_def, hornALCHOIQStratumFun_rewPred,
        catStratum_def])
        (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
      have hm3 := hS0 (by simp [
        f, posLit_def, Atom.ground_def, pEq_def, hornALCHOIQStratumFun_rewPred,
        catStratum_def])
        (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2 hm3
      obtain ⟨u, hu, hnu⟩ := (S0Model_pNamed_iff hsig).mp hm1
      obtain ⟨v, hv, hnv⟩ := (S0Model_pNamed_iff hsig).mp hm2
      obtain ⟨u', v', h3, heq⟩ := (S0Model_pEq_iff hsig).mp hm3
      obtain ⟨hu', hv'⟩ := eval_split_node_pair (by simp [vBlock_def]) h3
      have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
      have hvv' : v = v' := encNode_injective (hv.symm.trans hv'); subst hvv'
      rw [Atom.ground_def]; simp only [List.map_append, eval_coNamedVec, hu, hv]
      exact (S1Model_pCOEq_iff hsig).mpr ⟨.named u, .named v, rfl, hnu, hnv, Or.inr heq⟩
  -- Part 6 (cqFiltRules): stratum ≥ 2
  · exfalso
    simp only [List.mem_flatMap] at h6; obtain ⟨qIdx, _, hrq⟩ := h6
    have hge := stratum_ge_two_of_cqFiltRules hrq
    change hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 1 at hst; omega
  -- Part 7 (ansRules): stratum = 4
  · exfalso
    have h4 := stratum_eq_four_of_ansRules h7
    change hornALCHOIQStratumFun (rewFreshId T sigList) r.head.pred = 1 at hst; omega

/-! ### Stratum-1 Completeness (`S1Model ⊆ M₁`) -/
theorem S1Model_subset_evalStrata_1 (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    S1Model T sigList s O ⊆ R.evalStrata strat.stratum O_dom { a | a ∈ s } 2 := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  set E := coAr m k
  set M0 := R.evalStrata strat.stratum O_dom { a | a ∈ s } 1
  set M1 := R.evalStrata strat.stratum O_dom { a | a ∈ s } 2
  let fire1 := @fire_rule_mem R strat O_dom { a | a ∈ s } 1
  have hM0_eq : R.evalStrata strat.stratum O_dom { a | a ∈ s } 1 = S0Model T sigList s O :=
    evalStrata_0_eq_S0Model T hwf uq freeVars sigList s hsig O_dom hO_sub
  have hM0_sub : S0Model T sigList s O ⊆ M1 := by
    rw [← hM0_eq]; exact evalStrata_mono_step R strat.stratum O_dom { a | a ∈ s } 1
  have h0O : 0 ∈ O := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_self 0 _)))
  have h1O : 1 ∈ O := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))))
  have h2O : 2 ∈ O := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self 2)))))
  have hsO : s.adom ⊆ O := Finset.subset_union_left
  have hTO : T.nominals ⊆ O := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hσ0 : ∀ _ : ℕ, (0 : ℕ) ∈ O_dom := fun _ => hO_sub h0O
  have hNodeLen (u : SatNode m) : (encNode u).length = N := encNode_length u
  have hRLen (Rs : Finset (Fin k)) : (encRSet Rs).length = k := encRSet_length Rs
  have hCLen (X : Finset (Fin m)) : (encCSet X).length = m := encCSet_length X
  have hCOLen (e : COElem m k) : (encCOElem e).length = E := encCOElem_length e
  have hRSet_set {Rs : Finset (Fin k)} {j : Fin k} (hj : j ∈ Rs) :
      (encRSet Rs).set j.val 1 = encRSet Rs := encCSet_set_of_mem hj
  have hnodeD : ∀ {u : SatNode m}, (∀ a, u = .ind a → a ∈ O) → ∀ x ∈ encNode u, x ∈ O_dom :=
    fun hu x hx => hO_sub (encNode_mem_O h0O h1O hu x hx)
  have hrsetD : ∀ (Rs : Finset (Fin k)), ∀ x ∈ encRSet Rs, x ∈ O_dom := fun Rs x hx => by
    rcases encRSet_bits Rs x hx with rfl | rfl
    · exact hO_sub h0O
    · exact hO_sub h1O
  have hcsetD : ∀ (X : Finset (Fin m)), ∀ x ∈ encCSet X, x ∈ O_dom := fun X x hx => by
    rcases encCSet_bits X x hx with rfl | rfl
    · exact hO_sub h0O
    · exact hO_sub h1O
  have hcoD : ∀ {e : COElem m k}, COActive T s O e → ∀ x ∈ encCOElem e, x ∈ O_dom :=
    fun he x hx => hO_sub (coActive_encCOElem_mem_O h0O h1O h2O hsO hTO he x hx)
  have hcolD : ∀ (c : Fin 3), c.val ∈ O_dom := fun c => by
    have hc3 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc3 with h | h | h <;> rw [h]
    · exact hO_sub h0O
    · exact hO_sub h1O
    · exact hO_sub h2O
  have hcol1D (c : Fin 3) : ∀ x ∈ [c.val], x ∈ O_dom := by simp [hcolD]
  have hcol2D (c : Fin 3) : ∀ x ∈ [c.val, (nextColor c).val], x ∈ O_dom := by simp [hcolD]
  have hmem_s1 : ∀ r ∈ stratum1Rules T f, r ∈ R := fun r hr => by
    simp only [R, hornALCHOIQProg_def, List.mem_append]; left; left; right; exact hr
  -- 1. RoleTr induction into M1
  have hRoleTr : ∀ {jr x y}, RoleTr T s O jr x y →
      ⟨pRoleTr f m k jr.val, encCOElem x ++ encCOElem y⟩ ∈ M1 := by
    intro jr x y htr
    induction htr with
    | @named_named jr u v hnu hrel hnv =>
      have hO := satFact_nodes_in_O hsO hTO hrel
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hev_u : (vBlock 0 N).map (Term.eval σ) = encNode u := eval_vBlock_setBlock (hNodeLen u)
      have hev_v : (vBlock N N).map (Term.eval σ) = encNode v := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen v)]
      have hrmem : ⟨⟨pRoleTr f m k jr.val, coNamedVec (vBlock 0 N) k ++ coNamedVec (vBlock N N) k⟩,
          [posLit (pNamed f m) (vBlock 0 N), posLit (pRole f m jr.val) (vBlock 0 N ++ vBlock N N),
           posLit (pNamed f m) (vBlock N N)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left; exact ⟨jr, List.mem_finRange jr, Or.inl (Or.inl rfl)⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_u]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨u, rfl, hnu⟩), fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_u, hev_v]
              exact hM0_sub ((S0Model_pRole_iff hsig jr).mpr ⟨u, v, rfl, hrel⟩),
                fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_v]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨v, rfl, hnv⟩), fun h => by cases h⟩)
      simpa [Atom.instantiate_def, List.map_append, eval_coNamedVec, hev_u, hev_v,
        encCOElem] using hfire
    | @named_named_inv jr u v hnu hrel hnv =>
      have hO := satFact_nodes_in_O hsO hTO hrel
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hev_u : (vBlock 0 N).map (Term.eval σ) = encNode u := eval_vBlock_setBlock (hNodeLen u)
      have hev_v : (vBlock N N).map (Term.eval σ) = encNode v := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen v)]
      have hrmem : ⟨⟨pRoleTr f m k (T.invFin jr).val,
          coNamedVec (vBlock N N) k ++ coNamedVec (vBlock 0 N) k⟩,
          [posLit (pNamed f m) (vBlock 0 N),
           posLit (pRole f m (T.invFin (T.invFin jr)).val) (vBlock 0 N ++ vBlock N N),
           posLit (pNamed f m) (vBlock N N)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left
        exact ⟨T.invFin jr, List.mem_finRange _, Or.inl (Or.inr (Or.inl rfl))⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_u]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨u, rfl, hnu⟩), fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_u, hev_v,
                T.invFin_invFin hwf jr]
              exact hM0_sub ((S0Model_pRole_iff hsig jr).mpr ⟨u, v, rfl, hrel⟩),
                fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_v]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨v, rfl, hnv⟩), fun h => by cases h⟩)
      simpa [Atom.instantiate_def, List.map_append, eval_coNamedVec, hev_u, hev_v,
        encCOElem] using hfire
    | @named_to_anon Rs jr u Y hnu hR hnY hjr =>
      have hO := satFact_nodes_in_O hsO hTO hnu
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u) (setBlock (k + N) (encCSet Y)
        (fun _ => 0)))
      have hev_R : (vBlock 0 k).map (Term.eval σ) = encRSet Rs := eval_vBlock_setBlock (hRLen Rs)
      have hev_u : (vBlock k N).map (Term.eval σ) = encNode u := by
        rw [eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hNodeLen u)]
      have hev_Y : (vBlock (k + N) m).map (Term.eval σ) = encCSet Y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hCLen Y)]
      have hrmem : ⟨⟨pRoleTr f m k jr.val,
          coNamedVec (vBlock k N) k ++
            coAnonVec (vBlock (k + N) m) ((vBlock 0 k).set jr.val (.const 1)) (.const 0)⟩,
          [posLit (pNamed f m) (vBlock k N),
           posLit (pRoles f m k) ((vBlock 0 k).set jr.val (.const 1) ++ vBlock k N ++
             anonVec (vBlock (k + N) m)),
           negLit (pNamed f m) (anonVec (vBlock (k + N) m))]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left
        exact ⟨jr, List.mem_finRange jr, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO) (setBlock_mem (hcsetD Y) hσ0))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_u]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨u, rfl, hnu⟩), fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
                eval_list_set_const, hev_R, hev_u, hev_Y, hRSet_set hjr]
              exact hM0_sub ((S0Model_pRoles_iff hsig).mpr ⟨Rs, u, .anon Y, rfl, hR⟩),
              fun h => by cases h⟩
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, eval_anonVec, hev_Y]; rw [hM0_eq]
            intro hm; obtain ⟨v', hv', hnv'⟩ := (S0Model_pNamed_iff hsig).mp hm
            have hv_eq : SatNode.anon Y = v' := encNode_injective hv'
            subst hv_eq; exact hnY hnv')
      simp only [Atom.instantiate_def, List.map_append, eval_coNamedVec, eval_coAnonVec,
        eval_list_set_const, Term.eval_eq2, hev_u, hev_Y, hev_R,
          hRSet_set hjr] at hfire
      exact hfire
    | @anon_to_anon_inc r0 z R1 X1 c1 Ss Z jr hprev hS hnZ hjr hle ih =>
      have hactz := (roleTr_coActive hprev).1
      let σ := setBlock 0 (encCOElem z) (setBlock E (encCSet X1) (setBlock (E + m) (encRSet R1)
        (setBlock (E + m + k) [c1.val, (nextColor c1).val]
          (setBlock (E + m + k + 2) (encRSet Ss)
            (setBlock (E + m + 2 * k + 2) (encCSet Z) (fun _ => 0))))))
      have hσm : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (hcoD hactz) (setBlock_mem (hcsetD X1) (setBlock_mem (hrsetD R1)
          (setBlock_mem (hcol2D c1)
            (setBlock_mem (hrsetD Ss) (setBlock_mem (hcsetD Z) hσ0)))))
      have hev_z : (vBlock 0 E).map (Term.eval σ) = encCOElem z := eval_vBlock_setBlock (hCOLen z)
      have hev_X1 : (vBlock E m).map (Term.eval σ) = encCSet X1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCLen X1)]
      have hev_R1 : (vBlock (E + m) k).map (Term.eval σ) = encRSet R1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen R1)]
      have hev_c1 : σ (E + m + k) = c1.val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      have hev_c2 : σ (E + m + k + 1) = (nextColor c1).val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      have hev_S : (vBlock (E + m + k + 2) k).map (Term.eval σ) = encRSet Ss := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [List.length_cons, List.length_nil]; omega),
          eval_vBlock_setBlock (hRLen Ss)]
      have hev_Z : (vBlock (E + m + 2 * k + 2) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [List.length_cons, List.length_nil]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hCLen Z)]
      let srcCO := coAnonVec (vBlock E m) (vBlock (E + m) k) (.var (E + m + k))
      let sVars := (vBlock (E + m + k + 2) k).set jr.val (.const 1)
      have hrmem : ⟨⟨pRoleTr f m k jr.val,
          srcCO ++ coAnonVec (vBlock (E + m + 2 * k + 2) m) sVars (.var (E + m + k + 1))⟩,
          [posLit (pRoleTr f m k r0.val) (vBlock 0 E ++ srcCO),
           posLit (pRoles f m k) (sVars ++ anonVec (vBlock E m) ++
             anonVec (vBlock (E + m + 2 * k + 2) m)),
           negLit (pNamed f m) (anonVec (vBlock (E + m + 2 * k + 2) m)),
           posLit (pAnonLe f m k) (vBlock (E + m) k ++ vBlock E m ++ sVars ++
             vBlock (E + m + 2 * k + 2) m),
           posLit (pNextCol f) [.var (E + m + k), .var (E + m + k + 1)]]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left
        exact ⟨jr, List.mem_finRange jr, Or.inr ⟨r0, List.mem_finRange r0, Or.inl rfl⟩⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, srcCO, eval_coAnonVec,
                Term.eval_eq1, hev_z, hev_X1, hev_R1, hev_c1]
              exact ih, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, sVars, eval_anonVec,
                eval_list_set_const, hev_S, hev_X1, hev_Z, hRSet_set hjr]
              exact hM0_sub ((S0Model_pRoles_iff hsig).mpr ⟨Ss, .anon X1, .anon Z, rfl, hS⟩),
              fun h => by cases h⟩
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, eval_anonVec, hev_Z]; rw [hM0_eq]; intro hm
            obtain ⟨v', hv', hnv'⟩ := (S0Model_pNamed_iff hsig).mp hm
            have hv_eq : SatNode.anon Z = v' := encNode_injective hv'
            subst hv_eq; exact hnZ hnv'
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, sVars,
                eval_list_set_const,
                hev_R1, hev_X1, hev_S, hev_Z, hRSet_set hjr]
              exact hM0_sub ((S0Model_pAnonLe_iff hsig).mpr ⟨R1, Ss, X1, Z, rfl, hle⟩),
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil,
                Term.eval_eq1,
                hev_c1, hev_c2]
              exact hM0_sub ((S0Model_pNextCol_iff hsig).mpr ⟨c1, rfl⟩),
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, List.map_append, srcCO, sVars, eval_coAnonVec,
        eval_list_set_const, Term.eval_eq1, hev_X1, hev_R1, hev_c1, hev_c2, hev_Z,
          hev_S,
        hRSet_set hjr] at hfire
      exact hfire
    | @anon_to_anon_same r0 z R1 X1 c1 Ss Z jr hprev hS hnZ hjr hnle ih =>
      have hactz := (roleTr_coActive hprev).1
      let σ := setBlock 0 (encCOElem z) (setBlock E (encCSet X1) (setBlock (E + m) (encRSet R1)
        (setBlock (E + m + k) [c1.val]
          (setBlock (E + m + k + 2) (encRSet Ss)
            (setBlock (E + m + 2 * k + 2) (encCSet Z) (fun _ => 0))))))
      have hσm : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (hcoD hactz) (setBlock_mem (hcsetD X1) (setBlock_mem (hrsetD R1)
          (setBlock_mem (hcol1D c1)
            (setBlock_mem (hrsetD Ss) (setBlock_mem (hcsetD Z) hσ0)))))
      have hev_z : (vBlock 0 E).map (Term.eval σ) = encCOElem z := eval_vBlock_setBlock (hCOLen z)
      have hev_X1 : (vBlock E m).map (Term.eval σ) = encCSet X1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCLen X1)]
      have hev_R1 : (vBlock (E + m) k).map (Term.eval σ) = encRSet R1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen R1)]
      have hev_c1 : σ (E + m + k) = c1.val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      have hev_S : (vBlock (E + m + k + 2) k).map (Term.eval σ) = encRSet Ss := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [List.length_cons, List.length_nil]; omega),
          eval_vBlock_setBlock (hRLen Ss)]
      have hev_Z : (vBlock (E + m + 2 * k + 2) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [List.length_cons, List.length_nil]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hCLen Z)]
      let srcCO := coAnonVec (vBlock E m) (vBlock (E + m) k) (.var (E + m + k))
      let sVars := (vBlock (E + m + k + 2) k).set jr.val (.const 1)
      have hrmem : ⟨⟨pRoleTr f m k jr.val,
          srcCO ++ coAnonVec (vBlock (E + m + 2 * k + 2) m) sVars (.var (E + m + k))⟩,
          [posLit (pRoleTr f m k r0.val) (vBlock 0 E ++ srcCO),
           posLit (pRoles f m k) (sVars ++ anonVec (vBlock E m) ++
             anonVec (vBlock (E + m + 2 * k + 2) m)),
           negLit (pNamed f m) (anonVec (vBlock (E + m + 2 * k + 2) m)),
           negLit (pAnonLe f m k) (vBlock (E + m) k ++ vBlock E m ++ sVars ++
             vBlock (E + m + 2 * k + 2) m)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left
        exact ⟨jr, List.mem_finRange jr, Or.inr ⟨r0, List.mem_finRange r0, Or.inr (Or.inl rfl)⟩⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, srcCO, eval_coAnonVec,
                Term.eval_eq1, hev_z, hev_X1, hev_R1, hev_c1]
              exact ih, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, sVars, eval_anonVec,
                eval_list_set_const, hev_S, hev_X1, hev_Z, hRSet_set hjr]
              exact hM0_sub ((S0Model_pRoles_iff hsig).mpr ⟨Ss, .anon X1, .anon Z, rfl, hS⟩),
              fun h => by cases h⟩
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, eval_anonVec, hev_Z]; rw [hM0_eq]; intro hm
            obtain ⟨v', hv', hnv'⟩ := (S0Model_pNamed_iff hsig).mp hm
            have hv_eq : SatNode.anon Z = v' := encNode_injective hv'
            subst hv_eq; exact hnZ hnv'
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, List.map_append, sVars,
              eval_list_set_const,
              hev_R1, hev_X1, hev_S, hev_Z, hRSet_set hjr]
            rw [hM0_eq]; intro hm
            obtain ⟨R1', Ss', X1', Z', h4, hle⟩ := (S0Model_pAnonLe_iff hsig).mp hm
            have h4a := List.append_inj h4 (by simp [encRSet_length, encCSet_length, k])
            have h4b := List.append_inj h4a.1 (by simp [encRSet_length, encCSet_length])
            have h4c := List.append_inj h4b.1 (by simp [encRSet_length])
            rw [encRSet_injective h4c.1, encCSet_injective h4c.2, encRSet_injective h4b.2,
              encCSet_injective h4a.2] at hnle
            exact hnle hle)
      simp only [Atom.instantiate_def, List.map_append, srcCO, sVars, eval_coAnonVec,
        eval_list_set_const, Term.eval_eq1, hev_X1, hev_R1, hev_c1, hev_Z, hev_S,
        hRSet_set hjr] at hfire
      exact hfire
    | @anon_to_named r0 z R1 X1 c1 jr w hprev hrel hnw ih =>
      have hactz := (roleTr_coActive hprev).1
      have hOw := satFact_nodes_in_O hsO hTO hnw
      let σ := setBlock 0 (encCOElem z) (setBlock E (encCSet X1) (setBlock (E + m) (encRSet R1)
        (setBlock (E + m + k) [c1.val] (setBlock (E + m + k + 2) (encNode w) (fun _ => 0)))))
      have hσm : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (hcoD hactz) (setBlock_mem (hcsetD X1) (setBlock_mem (hrsetD R1)
          (setBlock_mem (hcol1D c1)
            (setBlock_mem (hnodeD hOw) hσ0))))
      have hev_z : (vBlock 0 E).map (Term.eval σ) = encCOElem z := eval_vBlock_setBlock (hCOLen z)
      have hev_X1 : (vBlock E m).map (Term.eval σ) = encCSet X1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCLen X1)]
      have hev_R1 : (vBlock (E + m) k).map (Term.eval σ) = encRSet R1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen R1)]
      have hev_c1 : σ (E + m + k) = c1.val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      have hev_w : (vBlock (E + m + k + 2) N).map (Term.eval σ) = encNode w := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [List.length_cons, List.length_nil]; omega),
          eval_vBlock_setBlock (hNodeLen w)]
      let srcCO := coAnonVec (vBlock E m) (vBlock (E + m) k) (.var (E + m + k))
      have hrmem : ⟨⟨pRoleTr f m k jr.val, srcCO ++ coNamedVec (vBlock (E + m + k + 2) N) k⟩,
          [posLit (pRoleTr f m k r0.val) (vBlock 0 E ++ srcCO),
           posLit (pRole f m jr.val) (anonVec (vBlock E m) ++ vBlock (E + m + k + 2) N),
           posLit (pNamed f m) (vBlock (E + m + k + 2) N)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left
        exact ⟨jr, List.mem_finRange jr, Or.inr ⟨r0, List.mem_finRange r0,
          Or.inr (Or.inr (Or.inl rfl))⟩⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, srcCO, eval_coAnonVec,
                Term.eval_eq1, hev_z, hev_X1, hev_R1, hev_c1]
              exact ih, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec, hev_X1,
                hev_w]
              exact hM0_sub ((S0Model_pRole_iff hsig jr).mpr ⟨.anon X1, w, rfl, hrel⟩),
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_w]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨w, rfl, hnw⟩),
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, List.map_append, srcCO, eval_coAnonVec, eval_coNamedVec,
        Term.eval_eq1, hev_X1, hev_R1, hev_c1, hev_w] at hfire
      exact hfire
    | @anon_to_named_inv r0 z R1 X1 c1 jr w hprev hrel hnw ih =>
      have hactz := (roleTr_coActive hprev).1
      have hOw := satFact_nodes_in_O hsO hTO hnw
      let σ := setBlock 0 (encCOElem z) (setBlock E (encCSet X1) (setBlock (E + m) (encRSet R1)
        (setBlock (E + m + k) [c1.val] (setBlock (E + m + k + 2) (encNode w) (fun _ => 0)))))
      have hσm : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (hcoD hactz) (setBlock_mem (hcsetD X1) (setBlock_mem (hrsetD R1)
          (setBlock_mem (hcol1D c1)
            (setBlock_mem (hnodeD hOw) hσ0))))
      have hev_z : (vBlock 0 E).map (Term.eval σ) = encCOElem z := eval_vBlock_setBlock (hCOLen z)
      have hev_X1 : (vBlock E m).map (Term.eval σ) = encCSet X1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCLen X1)]
      have hev_R1 : (vBlock (E + m) k).map (Term.eval σ) = encRSet R1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen R1)]
      have hev_c1 : σ (E + m + k) = c1.val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      have hev_w : (vBlock (E + m + k + 2) N).map (Term.eval σ) = encNode w := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [List.length_cons, List.length_nil]; omega),
          eval_vBlock_setBlock (hNodeLen w)]
      let srcCO := coAnonVec (vBlock E m) (vBlock (E + m) k) (.var (E + m + k))
      have hrmem : ⟨⟨pRoleTr f m k (T.invFin jr).val,
          coNamedVec (vBlock (E + m + k + 2) N) k ++ srcCO⟩,
          [posLit (pRoleTr f m k r0.val) (vBlock 0 E ++ srcCO),
           posLit (pRole f m (T.invFin (T.invFin jr)).val)
             (anonVec (vBlock E m) ++ vBlock (E + m + k + 2) N),
           posLit (pNamed f m) (vBlock (E + m + k + 2) N)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; left; left; left
        exact ⟨T.invFin jr, List.mem_finRange _, Or.inr ⟨r0, List.mem_finRange r0,
          Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleTr_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, srcCO, eval_coAnonVec,
                Term.eval_eq1, hev_z, hev_X1, hev_R1, hev_c1]
              exact ih, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec, hev_X1,
                hev_w,
                T.invFin_invFin hwf jr]
              exact hM0_sub ((S0Model_pRole_iff hsig jr).mpr ⟨.anon X1, w, rfl, hrel⟩),
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_w]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨w, rfl, hnw⟩),
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, List.map_append, srcCO, eval_coAnonVec, eval_coNamedVec,
        Term.eval_eq1, hev_X1, hev_R1, hev_c1, hev_w] at hfire
      exact hfire
  -- 2. COActive into M1
  have hCOActive : ∀ {x}, COActive T s O x → ⟨pCOActive f m k, encCOElem x⟩ ∈ M1 := by
    intro x hx
    cases x with
    | named u =>
      have hOu := satFact_nodes_in_O hsO hTO hx
      let σ := setBlock 0 (encNode u) (fun _ => 0)
      have hev_u : (vBlock 0 N).map (Term.eval σ) = encNode u := eval_vBlock_setBlock (hNodeLen u)
      have hrmem : ⟨⟨pCOActive f m k, coNamedVec (vBlock 0 N) k⟩,
          [posLit (pNamed f m) (vBlock 0 N)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_cons]
        left; left; left; left; right; exact Or.inl rfl
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pCOActive_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOu) hσ0) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def, hev_u]
            exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨u, rfl, hx⟩), fun h => by cases h⟩)
      simpa [Atom.instantiate_def, eval_coNamedVec, hev_u, encCOElem] using hfire
    | anon R1 X1 c1 =>
      obtain ⟨r0, y, hprev⟩ := hx
      have hacty := (roleTr_coActive hprev).1
      let σ := setBlock 0 (encCOElem y) (setBlock E (encCSet X1) (setBlock (E + m) (encRSet R1)
        (setBlock (E + m + k) [c1.val] (fun _ => 0))))
      have hev_y : (vBlock 0 E).map (Term.eval σ) = encCOElem y := eval_vBlock_setBlock (hCOLen y)
      have hev_X1 : (vBlock E m).map (Term.eval σ) = encCSet X1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCLen X1)]
      have hev_R1 : (vBlock (E + m) k).map (Term.eval σ) = encRSet R1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen R1)]
      have hev_c1 : σ (E + m + k) = c1.val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      let xCO := coAnonVec (vBlock E m) (vBlock (E + m) k) (.var (E + m + k))
      have hrmem : ⟨⟨pCOActive f m k, xCO⟩,
          [posLit (pRoleTr f m k r0.val) (vBlock 0 E ++ xCO)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_map]
        left; left; left; right; exact ⟨r0, List.mem_finRange r0, rfl⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pCOActive_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hcoD hacty) (setBlock_mem (hcsetD X1) (setBlock_mem (hrsetD R1)
          (setBlock_mem (hcol1D c1)
            hσ0)))) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def, List.map_append, xCO, eval_coAnonVec,
              Term.eval_eq1, hev_y, hev_X1, hev_R1, hev_c1]
            exact hRoleTr hprev, fun h => by cases h⟩)
      simp only [Atom.instantiate_def, xCO, eval_coAnonVec, Term.eval_eq1, hev_X1,
        hev_R1, hev_c1] at hfire
      exact hfire
  -- Combine all 6 disjuncts of S1Model!
  intro g hg
  rcases hg with h0 | ⟨jr, hp, x, y, ha, htr⟩ | ⟨hp, x, ha, hx⟩ | ⟨ic, hp, x, ha, hcc⟩ |
    ⟨jr, hp, x, y, ha, hrc⟩ | ⟨hp, x, y, ha, hax, hay, heq⟩
  · exact hM0_sub h0
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hRoleTr htr
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hCOActive hx
  · cases g; dsimp only at hp ha; subst hp; subst ha
    cases x with
    | named u =>
      obtain ⟨hnu, hcu⟩ := hcc
      have hOu := satFact_nodes_in_O hsO hTO hnu
      let σ := setBlock 0 (encNode u) (fun _ => 0)
      have hev_u : (vBlock 0 N).map (Term.eval σ) = encNode u := eval_vBlock_setBlock (hNodeLen u)
      have hrmem : ⟨⟨pConceptCO f m k ic.val, coNamedVec (vBlock 0 N) k⟩,
          [posLit (pNamed f m) (vBlock 0 N),
           posLit (pConcept f m ic.val) (vBlock 0 N)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; left; right; exact ⟨ic, List.mem_finRange ic, Or.inl rfl⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConceptCO_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
        (setBlock_mem (hnodeD hOu) hσ0) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_u]
              exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨u, rfl, hnu⟩), fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_u]
              exact hM0_sub ((S0Model_pConcept_iff hsig ic).mpr ⟨u, rfl, hcu⟩),
              fun h => by cases h⟩)
      simpa [Atom.instantiate_def, eval_coNamedVec, hev_u, encCOElem] using hfire
    | anon R1 X1 c1 =>
      obtain ⟨⟨r0, y, hprev⟩, hcu⟩ := hcc
      have hacty := (roleTr_coActive hprev).1
      let σ := setBlock 0 (encCOElem y) (setBlock E (encCSet X1) (setBlock (E + m) (encRSet R1)
        (setBlock (E + m + k) [c1.val] (fun _ => 0))))
      have hev_y : (vBlock 0 E).map (Term.eval σ) = encCOElem y := eval_vBlock_setBlock (hCOLen y)
      have hev_X1 : (vBlock E m).map (Term.eval σ) = encCSet X1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCLen X1)]
      have hev_R1 : (vBlock (E + m) k).map (Term.eval σ) = encRSet R1 := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen R1)]
      have hev_c1 : σ (E + m + k) = c1.val := by
        dsimp only [σ]
        rw [eval_var_setBlock_of_not_mem (by simp only [hCOLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hCLen]; omega),
          eval_var_setBlock_of_not_mem (by simp only [hRLen]; omega)]
        simp [setBlock_def]
      let xCO := coAnonVec (vBlock E m) (vBlock (E + m) k) (.var (E + m + k))
      have hrmem : ⟨⟨pConceptCO f m k ic.val, xCO⟩,
          [posLit (pRoleTr f m k r0.val) (vBlock 0 E ++ xCO),
           posLit (pConcept f m ic.val) (anonVec (vBlock E m))]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
          List.mem_map]
        left; left; right; exact ⟨ic, List.mem_finRange ic, Or.inr ⟨r0, List.mem_finRange r0, rfl⟩⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConceptCO_def, hornALCHOIQStratumFun_rewPred,
          catStratum_def])
        (setBlock_mem (hcoD hacty) (setBlock_mem (hcsetD X1) (setBlock_mem (hrsetD R1)
          (setBlock_mem (hcol1D c1)
            hσ0)))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_append, xCO, eval_coAnonVec,
                Term.eval_eq1, hev_y, hev_X1, hev_R1, hev_c1]
              exact hRoleTr hprev, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, eval_anonVec, hev_X1]
              exact hM0_sub ((S0Model_pConcept_iff hsig ic).mpr ⟨.anon X1, rfl, hcu⟩),
              fun h => by cases h⟩)
      simp only [Atom.instantiate_def, xCO, eval_coAnonVec, Term.eval_eq1, hev_X1,
        hev_R1, hev_c1] at hfire
      exact hfire
  · cases g; dsimp only at hp ha; subst hp; subst ha
    rcases hrc with htr | htr
    · have hact := roleTr_coActive htr
      let σ := setBlock 0 (encCOElem x) (setBlock E (encCOElem y) (fun _ => 0))
      have hev_x : (vBlock 0 E).map (Term.eval σ) = encCOElem x := eval_vBlock_setBlock (hCOLen x)
      have hev_y : (vBlock E E).map (Term.eval σ) = encCOElem y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCOLen y)]
      have hrmem : ⟨⟨pRoleCO f m k jr.val, vBlock 0 E ++ vBlock E E⟩,
          [posLit (pRoleTr f m k jr.val) (vBlock 0 E ++ vBlock E E)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; right; exact ⟨jr, List.mem_finRange jr, Or.inl rfl⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleCO_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hcoD hact.1) (setBlock_mem (hcoD hact.2) hσ0)) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_x, hev_y]
            exact hRoleTr htr, fun h => by cases h⟩)
      simp only [Atom.instantiate_def, List.map_append, hev_x, hev_y] at hfire; exact hfire
    · have hact := roleTr_coActive htr
      let σ := setBlock 0 (encCOElem x) (setBlock E (encCOElem y) (fun _ => 0))
      have hev_x : (vBlock 0 E).map (Term.eval σ) = encCOElem x := eval_vBlock_setBlock (hCOLen x)
      have hev_y : (vBlock E E).map (Term.eval σ) = encCOElem y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hCOLen]; omega),
          eval_vBlock_setBlock (hCOLen y)]
      have hrmem : ⟨⟨pRoleCO f m k jr.val, vBlock 0 E ++ vBlock E E⟩,
          [posLit (pRoleTr f m k (T.invFin jr).val) (vBlock E E ++ vBlock 0 E)]⟩ ∈
            stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons]
        left; right; exact ⟨jr, List.mem_finRange jr, Or.inr (Or.inl rfl)⟩
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoleCO_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hcoD hact.2) (setBlock_mem (hcoD hact.1) hσ0)) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_x, hev_y]
            exact hRoleTr htr, fun h => by cases h⟩)
      simp only [Atom.instantiate_def, List.map_append, hev_x, hev_y] at hfire; exact hfire
  · cases g; dsimp only at hp ha; subst hp; subst ha
    have hrefl : ∀ z, COActive T s O z → ⟨pCOEq f m k, encCOElem z ++ encCOElem z⟩ ∈ M1 := by
      intro z haz
      let σ := setBlock 0 (encCOElem z) (fun _ => 0)
      have hev_z : (vBlock 0 E).map (Term.eval σ) = encCOElem z := eval_vBlock_setBlock (hCOLen z)
      have hrmem : ⟨⟨pCOEq f m k, vBlock 0 E ++ vBlock 0 E⟩,
          [posLit (pCOActive f m k) (vBlock 0 E)]⟩ ∈ stratum1Rules T f := by
        simp only [stratum1Rules_def, List.mem_append, List.mem_cons]; right; exact Or.inl rfl
      have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pCOEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hcoD haz) hσ0) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact ⟨fun _ => by
            simp only [posLit_def, Atom.instantiate_def,
              hev_z]; exact hCOActive haz, fun h => by cases h⟩)
      simp only [Atom.instantiate_def, List.map_append, hev_z] at hfire; exact hfire
    cases x with
    | named u =>
      cases y with
      | named v =>
        rcases heq with rfl | hsat_eq
        · exact hrefl (.named u) hax
        · have hOu := satFact_nodes_in_O hsO hTO hax
          have hOv := satFact_nodes_in_O hsO hTO hay
          let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
          have hev_u : (vBlock 0 N).map (Term.eval σ) = encNode u :=
            eval_vBlock_setBlock (hNodeLen u)
          have hev_v : (vBlock N N).map (Term.eval σ) = encNode v := by
            rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
              eval_vBlock_setBlock (hNodeLen v)]
          have hrmem : ⟨⟨pCOEq f m k, coNamedVec (vBlock 0 N) k ++ coNamedVec (vBlock N N) k⟩,
              [posLit (pNamed f m) (vBlock 0 N), posLit (pNamed f m) (vBlock N N),
               posLit (pEq f m) (vBlock 0 N ++ vBlock N N)]⟩ ∈ stratum1Rules T f := by
            simp only [stratum1Rules_def, List.mem_append, List.mem_cons]
            right; exact Or.inr (Or.inl rfl)
          have hfire := fire1 (σ := σ) (hmem_s1 _ hrmem)
            (by simp [strat, hornALCHOIQStrat_stratum, f, pCOEq_def,
              hornALCHOIQStratumFun_rewPred, catStratum_def])
            (setBlock_mem (hnodeD hOu) (setBlock_mem (hnodeD hOv) hσ0)) (by
              intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl
              · exact ⟨fun _ => by
                  simp only [posLit_def, Atom.instantiate_def, hev_u]
                  exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨u, rfl, hax⟩), fun h => by cases h⟩
              · exact ⟨fun _ => by
                  simp only [posLit_def, Atom.instantiate_def, hev_v]
                  exact hM0_sub ((S0Model_pNamed_iff hsig).mpr ⟨v, rfl, hay⟩), fun h => by cases h⟩
              · exact ⟨fun _ => by
                  simp only [posLit_def, Atom.instantiate_def, List.map_append, hev_u, hev_v]
                  exact hM0_sub ((S0Model_pEq_iff hsig).mpr ⟨u, v, rfl, hsat_eq⟩),
                  fun h => by cases h⟩)
          simpa [Atom.instantiate_def, List.map_append, eval_coNamedVec, hev_u, hev_v, encCOElem]
            using hfire
      | anon _ _ _ => cases heq
    | anon R1 X1 c1 =>
      cases y with
      | named _ => cases heq
      | anon R2 X2 c2 =>
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact hrefl (.anon R1 X1 c1) hax

/-- Exact equality between Stratum 1 of `hornALCHOIQProg` and `S1Model`. -/
theorem evalStrata_1_eq_S1Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 2 = S1Model T sigList s O :=
  Set.Subset.antisymm
    (evalStrata_1_subset_S1Model T hwf uq freeVars sigList s hsig O_dom hO_sub)
    (S1Model_subset_evalStrata_1 T hwf uq freeVars sigList s hsig O_dom hO_sub)
theorem encCOElem_eq1 {m k : ℕ} (u : SatNode m) :
    encCOElem (COElem.named (n := k) u) = [1] ++ encNode u ++ List.replicate k 0 ++ [0] := rfl
theorem encCOElem_eq2 {m k : ℕ} (R : Finset (Fin k)) (X : Finset (Fin m)) (c : Fin 3) :
    encCOElem (COElem.anon R X c) = [0, 0, 0] ++ encCSet X ++ encRSet R ++ [c.val] := rfl

end Papers.arxiv_2203_09361
