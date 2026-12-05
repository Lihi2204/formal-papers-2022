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


public import Papers.arxiv_2203_09361.HornALCHOIQRewritingS0Sound

public section

namespace Papers.arxiv_2203_09361

/-! ### Stratum-0 Completeness (`S0Model ⊆ M₀`) -/
/-- Helper: firing a Stratum-`st` rule `r ∈ R` with substitution `σ : ℕ → ℕ` into `O_dom`. -/
theorem fire_rule_mem {R : DatalogProgram} {S : Stratification R} {O_dom : Finset ℕ}
    {base : Set GroundAtom} {st : ℕ} {r : DatalogRule} (hr : r ∈ R)
    (hst : S.stratum r.head.pred = st) {σ : ℕ → ℕ} (hσ : ∀ v, σ v ∈ O_dom)
    (hbody : ∀ l ∈ r.body,
      (l.pos = true → l.atom.instantiate σ ∈ R.evalStrata S.stratum O_dom base (st + 1)) ∧
      (l.pos = false → l.atom.instantiate σ ∉ R.evalStrata S.stratum O_dom base st)) :
    r.head.instantiate σ ∈ R.evalStrata S.stratum O_dom base (st + 1) := by
  have hfix : stratumStep R S.stratum st O_dom (R.evalStrata S.stratum O_dom base st)
      (R.evalStrata S.stratum O_dom base (st + 1)) =
      R.evalStrata S.stratum O_dom base (st + 1) :=
    OrderHom.map_lfp _
  rw [← hfix]; refine Or.inr ⟨r, hr, hst, σ, fun v _ => hσ v, fun l hl => ?_, rfl⟩
  dsimp only [Literal.holdsAt_def]
  cases hp : l.pos
  · exact (hbody l hl).2 hp
  · exact (hbody l hl).1 hp
/-- Completeness of Stratum 0: every atom in `S0Model T sigList s O` is derived in
`R.evalStrata strat.stratum O_dom { a | a ∈ s } 1` whenever `O ⊆ O_dom`. -/
theorem S0Model_subset_evalStrata_0 (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    S0Model T sigList s O ⊆ R.evalStrata strat.stratum O_dom { a | a ∈ s } 1 := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  set M0 := R.evalStrata strat.stratum O_dom { a | a ∈ s } 1
  let fire0 := @fire_rule_mem R strat O_dom { a | a ∈ s } 0
  have hNodeLen (u : SatNode m) : (encNode u).length = N := encNode_length u
  have hRLen (Rs : Finset (Fin k)) : (encRSet Rs).length = k := encRSet_length Rs
  have hCLen (X : Finset (Fin m)) : (encCSet X).length = m := encCSet_length X
  have hRSet_set {Rs : Finset (Fin k)} {j : Fin k} (hj : j ∈ Rs) :
      (encRSet Rs).set j.val 1 = encRSet Rs := encCSet_set_of_mem hj
  have hRSet_max (Rs Ss : Finset (Fin k)) (i : Fin k) :
      max ((encRSet Rs)[i.val]'(by rw [hRLen]; exact i.isLt))
        ((encRSet Ss)[i.val]'(by rw [hRLen]; exact i.isLt)) =
      (encRSet (Rs ∪ Ss))[i.val]'(by rw [hRLen]; exact i.isLt) :=
    encCSet_union_max Rs Ss i
  have hNodeAnon (X : Finset (Fin m)) : encNode (.anon X) = [0, 0] ++ encCSet X := rfl
  have mem_adom_exists : ∀ {a : ℕ}, a ∈ s.adom → ∃ g ∈ s, a ∈ g.args := by
    have hgen : ∀ (st : State) (a : ℕ), a ∈ st.adom → ∃ g ∈ st, a ∈ g.args := by
      intro st; induction st with
      | nil => intro a ha; simp [State.adom_def] at ha
      | cons hd tl ih =>
        intro a ha
        simp only [State.adom_def, List.foldr_cons, Finset.mem_union, List.mem_toFinset] at ha
        rcases ha with h1 | h2
        · exact ⟨hd, List.mem_cons_self, h1⟩
        · obtain ⟨g, hgt, hga⟩ := ih a h2
          exact ⟨g, List.mem_cons_of_mem _ hgt, hga⟩
    intro a ha; exact hgen s a ha
  have h0O : 0 ∈ O := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_self 0 _)))
  have h1O : 1 ∈ O := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))))
  have h2O : 2 ∈ O := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self 2)))))
  have h0D : 0 ∈ O_dom := hO_sub h0O
  have h1D : 1 ∈ O_dom := hO_sub h1O
  have h2D : 2 ∈ O_dom := hO_sub h2O
  have hσ0 : ∀ _ : ℕ, (0 : ℕ) ∈ O_dom := fun _ => h0D
  have hmem_part1 : ∀ r ∈ primHelperRules f m k, r ∈ R := fun r hr => by
    simp only [R, hornALCHOIQProg_def,
      List.mem_append]; left; left; left; left; left; left; exact hr
  have hmem_part2 : ∀ r ∈ indSeedRules T uq sigList f, r ∈ R := fun r hr => by
    simp only [R, hornALCHOIQProg_def,
      List.mem_append]; left; left; left; left; left; right; exact hr
  have hmem_part3 : ∀ r ∈ satCoreRules T f, r ∈ R := fun r hr => by
    simp only [R, hornALCHOIQProg_def, List.mem_append]; left; left; left; left; right; exact hr
  have hmem_part4 : ∀ r ∈ satAxiomRules T f, r ∈ R := fun r hr => by
    simp only [R, hornALCHOIQProg_def, List.mem_append]; left; left; left; right; exact hr
  -- Primitive helpers in M0
  have hpBit : ∀ b, b = 0 ∨ b = 1 → ⟨pBit f, [b]⟩ ∈ M0 := by
    rintro b (rfl | rfl)
    · exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pBit f, [.const 0]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pBit_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
    · exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pBit f, [.const 1]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pBit_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
  have hpMax : ∀ a b, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → ⟨pMax f, [a, b, max a b]⟩ ∈ M0 := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pMax f, [.const 0, .const 0, .const 0]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pMax_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
    · exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pMax f, [.const 0, .const 1, .const 1]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pMax_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
    · exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pMax f, [.const 1, .const 0, .const 1]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pMax_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
    · exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pMax f, [.const 1, .const 1, .const 1]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pMax_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
  have hpNextCol : ∀ c : Fin 3, ⟨pNextCol f, [c.val, (nextColor c).val]⟩ ∈ M0 := by
    rintro ⟨v, hv⟩
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl
    · dsimp [nextColor_def]; exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pNextCol f, [.const 0, .const 1]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pNextCol_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
    · dsimp [nextColor_def]
      exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pNextCol f, [.const 1, .const 2]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pNextCol_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
    · have h2 : (nextColor ⟨2, hv⟩).val = 0 := by simp [nextColor_def]
      rw [h2]; exact fire0 (σ := fun _ => 0)
        (r := ⟨⟨pNextCol f, [.const 2, .const 0]⟩, []⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pNextCol_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
  have hpAnonLe : ∀ (R₁ R₂ : Finset (Fin k)) (X₁ X₂ : Finset (Fin m)), anonLe (R₁, X₁) (R₂, X₂) →
      ⟨pAnonLe f m k, encRSet R₁ ++ encCSet X₁ ++ encRSet R₂ ++ encCSet X₂⟩ ∈ M0 := by
    intro R₁ R₂ X₁ X₂ hle
    have hbit := (anonLe_iff_bitVec R₁ R₂ X₁ X₂).mp hle
    dsimp only at hbit
    set v₁ := encRSet R₁ ++ encCSet X₁
    set v₂ := encRSet R₂ ++ encCSet X₂
    have hv1_len : v₁.length = k + m := by simp [v₁, hRLen, hCLen]
    have hv2_len : v₂.length = k + m := by simp [v₂, hRLen, hCLen]
    have hv_bits : ∀ (v : List ℕ), (v = v₁ ∨ v = v₂) → ∀ b ∈ v, b = 0 ∨ b = 1 := by
      rintro v (rfl | rfl) b hb <;>
      · rcases List.mem_append.mp hb with h | h
        · exact encRSet_bits _ b h
        · exact encCSet_bits _ b h
    have hv1_O : ∀ b ∈ v₁, b ∈ O_dom := fun b hb => by
      rcases hv_bits v₁ (Or.inl rfl) b hb with rfl | rfl <;> assumption
    have hv2_O : ∀ b ∈ v₂, b ∈ O_dom := fun b hb => by
      rcases hv_bits v₂ (Or.inr rfl) b hb with rfl | rfl <;> assumption
    rcases hbit with heq | ⟨pos, hpos, hpref, hp0, hp1⟩
    · let σ := setBlock 0 v₁ (fun _ => 0)
      have hfire := fire0 (σ := σ)
        (r := ⟨⟨pAnonLe f m k, vBlock 0 (k + m) ++ vBlock 0 (k + m)⟩,
          bitGuards f (vBlock 0 (k + m))⟩)
        (hmem_part1 _ (by simp [primHelperRules_def]))
        (by simp [strat, hornALCHOIQStrat_stratum, f, pAnonLe_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem hv1_O hσ0) (by
          intro l hl; simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨t, ht, rfl⟩ := hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil]
          have hm : t.eval σ ∈ v₁ := by
            rw [← eval_vBlock_setBlock (base := 0) (len := k + m) (σ := fun _ => 0) hv1_len]
            exact List.mem_map.mpr ⟨t, ht, rfl⟩
          exact hpBit _ (hv_bits v₁ (Or.inl rfl) _ hm))
      simp only [Atom.instantiate_def, List.map_append, σ,
        eval_vBlock_setBlock (base := 0) (len := k + m) hv1_len] at hfire
      have : encRSet R₁ ++ encCSet X₁ ++ encRSet R₂ ++ encCSet X₂ = v₁ ++ v₁ := by
        rw [List.append_assoc (encRSet R₁ ++ encCSet X₁)]; exact congrArg (v₁ ++ ·) heq.symm
      rwa [this]
    · let pV := v₁.take pos
      let s1V := v₁.drop (pos + 1)
      let s2V := v₂.drop (pos + 1)
      have hpV_len : pV.length = pos := by simp [pV, hv1_len]; omega
      have hs1_len : s1V.length = k + m - pos - 1 := by simp [s1V, hv1_len]; omega
      have hs2_len : s2V.length = k + m - pos - 1 := by simp [s2V, hv2_len]; omega
      have hv1_decomp : pV ++ [0] ++ s1V = v₁ := by
        apply List.ext_getElem (by simp [hpV_len, hs1_len, hv1_len]; omega); intro i h1 h2
        by_cases hlt : i < pos
        · simp only [List.append_assoc, List.getElem_append_left (by rw [hpV_len]; omega),
            pV, List.getElem_take]
        · by_cases heqi : i = pos
          · subst heqi
            simp only [List.append_assoc, List.getElem_append_right hpV_len.le, hpV_len,
              Nat.sub_self, List.cons_append, List.getElem_cons_zero]
            exact hp0.symm
          · have hgt : pos + 1 ≤ i := by omega
            have hge : pV.length ≤ i := by omega
            simp only [List.append_assoc, List.getElem_append_right hge, hpV_len, List.cons_append]
            have hsub : i - pos = (i - (pos + 1)) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.nil_append]; dsimp only [s1V]
            have hi_eq : pos + 1 + (i - (pos + 1)) = i := by omega
            have h1lt : pos + 1 + (i - (pos + 1)) < v₁.length := by omega
            rw [List.getElem_drop]
            have hq := congrArg (fun idx => v₁[idx]?) hi_eq
            rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2] at hq
            exact Option.some.inj hq
      have hv2_decomp : pV ++ [1] ++ s2V = v₂ := by
        apply List.ext_getElem (by simp [hpV_len, hs2_len, hv2_len]; omega); intro i h1 h2
        by_cases hlt : i < pos
        · simp only [List.append_assoc, List.getElem_append_left (by rw [hpV_len]; omega),
            pV, List.getElem_take]
          exact hpref i hlt
        · by_cases heqi : i = pos
          · subst heqi
            simp only [List.append_assoc, List.getElem_append_right hpV_len.le, hpV_len,
              Nat.sub_self, List.cons_append, List.getElem_cons_zero]
            exact hp1.symm
          · have hgt : pos + 1 ≤ i := by omega
            have hge : pV.length ≤ i := by omega
            simp only [List.append_assoc, List.getElem_append_right hge, hpV_len, List.cons_append]
            have hsub : i - pos = (i - (pos + 1)) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.nil_append]; dsimp only [s2V]
            have hi_eq : pos + 1 + (i - (pos + 1)) = i := by omega
            have h1lt : pos + 1 + (i - (pos + 1)) < v₂.length := by omega
            rw [List.getElem_drop]
            have hq := congrArg (fun idx => v₂[idx]?) hi_eq
            rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2] at hq
            exact Option.some.inj hq
      let σ := setBlock 0 pV (setBlock pos s1V (setBlock (pos + (k + m)) s2V (fun _ => 0)))
      have hσ_mem : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (fun b hb => hv1_O b (List.mem_of_mem_take hb))
          (setBlock_mem (fun b hb => hv1_O b (List.mem_of_mem_drop hb))
            (setBlock_mem (fun b hb => hv2_O b (List.mem_of_mem_drop hb)) hσ0))
      have hev_p : (vBlock 0 pos).map (Term.eval σ) = pV := eval_vBlock_setBlock hpV_len
      have hev_s1 : (vBlock pos (k + m - pos - 1)).map (Term.eval σ) = s1V := by
        rw [eval_vBlock_setBlock_disj (by omega), eval_vBlock_setBlock hs1_len]
      have hev_s2 : (vBlock (pos + (k + m)) (k + m - pos - 1)).map (Term.eval σ) = s2V := by
        rw [eval_vBlock_setBlock_disj (by omega), eval_vBlock_setBlock_disj (by omega),
          eval_vBlock_setBlock hs2_len]
      have hrmem : ⟨⟨pAnonLe f m k, (vBlock 0 pos ++ [.const 0] ++ vBlock pos (k + m - pos - 1)) ++
          (vBlock 0 pos ++ [.const 1] ++ vBlock (pos + (k + m)) (k + m - pos - 1))⟩,
          bitGuards f (vBlock 0 pos) ++ bitGuards f (vBlock pos (k + m - pos - 1)) ++
            bitGuards f (vBlock (pos + (k + m)) (k + m - pos - 1))⟩ ∈ primHelperRules f m k := by
        simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map]
        right; right; exact ⟨pos, List.mem_range.mpr hpos, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part1 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pAnonLe_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ_mem (by
          intro l hl; simp only [List.mem_append, bitGuards_def, List.mem_map] at hl
          rcases hl with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil]
            first
            | (have hm : t.eval σ ∈ pV := hev_p ▸ List.mem_map.mpr ⟨t, ht, rfl⟩
               exact hpBit _ (hv_bits v₁ (Or.inl rfl) _ (List.mem_of_mem_take hm)))
            | (have hm : t.eval σ ∈ s1V := hev_s1 ▸ List.mem_map.mpr ⟨t, ht, rfl⟩
               exact hpBit _ (hv_bits v₁ (Or.inl rfl) _ (List.mem_of_mem_drop hm)))
            | (have hm : t.eval σ ∈ s2V := hev_s2 ▸ List.mem_map.mpr ⟨t, ht, rfl⟩
               exact hpBit _ (hv_bits v₂ (Or.inr rfl) _ (List.mem_of_mem_drop hm))))
      simp only [Atom.instantiate_def, List.map_append, List.map_cons, List.map_nil, Term.eval_eq2,
        hev_p, hev_s1, hev_s2, hv1_decomp, hv2_decomp] at hfire
      have : encRSet R₁ ++ encCSet X₁ ++ encRSet R₂ ++ encCSet X₂ = v₁ ++ v₂ := by
        simp [v₁, v₂, List.append_assoc]
      rwa [this]
  -- SatFact induction into M0
  have hSat : ∀ {q : SatQuery m k}, SatFact T s O q → match q with
      | .active u => ⟨pActive f m, encNode u⟩ ∈ M0
      | .named u => ⟨pNamed f m, encNode u⟩ ∈ M0
      | .eq u v => ⟨pEq f m, encNode u ++ encNode v⟩ ∈ M0
      | .concept ic u => ⟨pConcept f m ic.val, encNode u⟩ ∈ M0
      | .role jr u v => ⟨pRole f m jr.val, encNode u ++ encNode v⟩ ∈ M0
      | .roles Rs u v => ⟨pRoles f m k, encRSet Rs ++ encNode u ++ encNode v⟩ ∈ M0
      | .bot => ⟨pBot f, []⟩ ∈ M0 := by
    have hsO : s.adom ⊆ O := Finset.subset_union_left
    have hTO : T.nominals ⊆ O := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hnodeD : ∀ {u : SatNode m}, (∀ a, u = .ind a → a ∈ O) → ∀ x ∈ encNode u, x ∈ O_dom :=
      fun hu x hx => hO_sub (encNode_mem_O h0O h1O hu x hx)
    have hrsetD : ∀ (Rs : Finset (Fin k)), ∀ x ∈ encRSet Rs, x ∈ O_dom := fun Rs x hx => by
      rcases encRSet_bits Rs x hx with rfl | rfl <;> assumption
    have hcsetD : ∀ (X : Finset (Fin m)), ∀ x ∈ encCSet X, x ∈ O_dom := fun X x hx => by
      rcases encCSet_bits X x hx with rfl | rfl <;> assumption
    intro q hsat
    induction hsat with
    | @active_ind a ha =>
      simp only [O, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hadom | hconst
      · obtain ⟨g, hgs, hag⟩ := mem_adom_exists hadom
        obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp hag
        have hwt := hsig g hgs
        have hpos_ar : pos < g.pred.arity := by rw [← hwt.2]; exact hpos_lt
        let σ := setBlock 0 g.args (fun _ => 0)
        have hg_O : ∀ x ∈ g.args, x ∈ O_dom := fun x hx =>
          hO_sub (hsO (mem_adom_of_mem_state hgs hx))
        have hrmem : ⟨⟨pActive f m, indVec (.var pos) m⟩,
            [posLit g.pred (vBlock 0 g.pred.arity)]⟩ ∈ indSeedRules T uq sigList f := by
          simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons]
          right; exact ⟨g.pred, List.mem_toFinset.mp hwt.1, pos, hpos_ar, Or.inl rfl⟩
        have hfire := fire0 (σ := σ) (hmem_part2 _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pActive_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
          (setBlock_mem hg_O hσ0) (by
            intro l hl; simp only [List.mem_singleton] at hl; subst hl
            refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, σ, eval_vBlock_setBlock hwt.2]
            exact base_subset_evalStrata R strat.stratum O_dom { a | a ∈ s } 1 hgs)
        have hσp : σ pos = g.args[pos] := by simp [σ, setBlock_def, hpos_lt]
        simpa [Atom.instantiate_def, eval_indVec, Term.eval_eq1, Term.eval_eq2, hσp,
          hpos_eq] using hfire
      · have hc : a ∈ [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_toList]
          rcases hconst with ((rfl | rfl | rfl) | hT) | hq
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inl (Or.inr hT)
          · exact Or.inr hq
        have hrmem : ⟨⟨pActive f m, indVec (.const a) m⟩, []⟩ ∈ indSeedRules T uq sigList f := by
          dsimp only [indSeedRules_def]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, hc, List.mem_cons_self⟩)
        have hfire := fire0 (σ := fun _ => 0) (hmem_part2 _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pActive_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
          hσ0 (fun _ hl => by cases hl)
        simpa [Atom.instantiate_def, eval_indVec, Term.eval_eq1, Term.eval_eq2] using hfire
    | @named_ind a ha =>
      simp only [O, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hadom | hconst
      · obtain ⟨g, hgs, hag⟩ := mem_adom_exists hadom
        obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.mem_iff_getElem.mp hag
        have hwt := hsig g hgs
        have hpos_ar : pos < g.pred.arity := by rw [← hwt.2]; exact hpos_lt
        let σ := setBlock 0 g.args (fun _ => 0)
        have hg_O : ∀ x ∈ g.args, x ∈ O_dom := fun x hx =>
          hO_sub (hsO (mem_adom_of_mem_state hgs hx))
        have hrmem : ⟨⟨pNamed f m, indVec (.var pos) m⟩,
            [posLit g.pred (vBlock 0 g.pred.arity)]⟩ ∈ indSeedRules T uq sigList f := by
          simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons]
          right; exact ⟨g.pred, List.mem_toFinset.mp hwt.1, pos, hpos_ar, Or.inr (Or.inl rfl)⟩
        have hfire := fire0 (σ := σ) (hmem_part2 _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pNamed_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
          (setBlock_mem hg_O hσ0) (by
            intro l hl; simp only [List.mem_singleton] at hl; subst hl
            refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, σ, eval_vBlock_setBlock hwt.2]
            exact base_subset_evalStrata R strat.stratum O_dom { a | a ∈ s } 1 hgs)
        have hσp : σ pos = g.args[pos] := by simp [σ, setBlock_def, hpos_lt]
        simpa [Atom.instantiate_def, eval_indVec, Term.eval_eq1, Term.eval_eq2, hσp,
          hpos_eq] using hfire
      · have hc : a ∈ [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_toList]
          rcases hconst with ((rfl | rfl | rfl) | hT) | hq
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inl (Or.inr hT)
          · exact Or.inr hq
        have hrmem : ⟨⟨pNamed f m, indVec (.const a) m⟩, []⟩ ∈ indSeedRules T uq sigList f := by
          dsimp only [indSeedRules_def]
          exact List.mem_append_left _
            (List.mem_flatMap.mpr ⟨a, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩)
        have hfire := fire0 (σ := fun _ => 0) (hmem_part2 _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pNamed_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
          hσ0 (fun _ hl => by cases hl)
        simpa [Atom.instantiate_def, eval_indVec, Term.eval_eq1, Term.eval_eq2] using hfire
    | @abox_concept c a i hm hi =>
      have hget := T.get_cIdx hi
      have haD : a ∈ O_dom := hO_sub (hsO (mem_adom_of_mem_state hm List.mem_cons_self))
      let σ := setBlock 0 [a] (fun _ => 0)
      have hrmem : ⟨⟨pConcept f m i.val, indVec (.var 0) m⟩,
          [posLit (conceptPred (T.concepts.get i)) [.var 0]]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; left; left; left
        exact ⟨i, List.mem_finRange i, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (by simp [haD]) hσ0) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil, Term.eval_eq1,
            hget, σ, setBlock_def]
          exact base_subset_evalStrata R strat.stratum O_dom { a | a ∈ s } 1 hm)
      simpa [Atom.instantiate_def, eval_indVec, Term.eval_eq1, Term.eval_eq2, σ,
        setBlock_def] using hfire
    | @abox_role r' a b j hm hj =>
      have hget := T.get_rIdx hj
      have haD : a ∈ O_dom := hO_sub (hsO (mem_adom_of_mem_state hm List.mem_cons_self))
      have hbD : b ∈ O_dom := hO_sub (hsO (mem_adom_of_mem_state hm
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      let σ := setBlock 0 [a, b] (fun _ => 0)
      have hrmem : ⟨⟨pRole f m j.val, indVec (.var 0) m ++ indVec (.var 1) m⟩,
          [posLit (rolePred (T.roles.get j)) [.var 0, .var 1]]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; left; left; right
        exact ⟨j, List.mem_finRange j, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRole_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (by simp [haD, hbD]) hσ0) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil, Term.eval_eq1,
            hget, σ, setBlock_def]
          exact base_subset_evalStrata R strat.stratum O_dom { a | a ∈ s } 1 hm)
      simpa [Atom.instantiate_def, List.map_append, eval_indVec, Term.eval_eq1, Term.eval_eq2, σ,
        setBlock_def] using hfire
    | @role_of_roles Rs u v j h hj ih =>
      have hO := satFact_nodes_in_O hsO hTO h
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u) (setBlock (k + N) (encNode v)
        (fun _ => 0)))
      have hrmem : ⟨⟨pRole f m j.val, vBlock k N ++ vBlock (k + N) N⟩,
          [posLit (pRoles f m k) ((vBlock 0 k).set j.val (.const 1) ++ vBlock k N ++
            vBlock (k + N) N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; left; right; exact ⟨j, List.mem_finRange j, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRole_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0))) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, eval_list_set_const, σ,
                eval_vBlock_setBlock (hRLen Rs), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock (hNodeLen v), hRSet_set hj]
          exact ih)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @roles_of_role j u v h ih =>
      have hO := satFact_nodes_in_O hsO hTO h
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hrmem : ⟨⟨pRoles f m k, cList (encRSet (T.supClosure j)) ++ vBlock 0 N ++ vBlock N N⟩,
          [posLit (pRole f m j.val) (vBlock 0 N ++ vBlock N N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; right; exact ⟨j, List.mem_finRange j, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)]
          exact ih)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, eval_cList, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @roles_inv_named Rs u v h hn ih1 ih2 =>
      have hO := satFact_nodes_in_O hsO hTO h
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u) (setBlock (k + N) (encNode v)
        (fun _ => 0)))
      have hrmem : ⟨⟨pRoles f m k, invRoleVars T 0 ++ vBlock (k + N) N ++ vBlock k N⟩,
          [posLit (pRoles f m k) (vBlock 0 k ++ vBlock k N ++ vBlock (k + N) N),
           posLit (pNamed f m) (vBlock (k + N) N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; exact Or.inl rfl
      have hR_ev : (vBlock 0 k).map (Term.eval σ) = encRSet Rs :=
        eval_vBlock_setBlock (hRLen Rs)
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hRLen Rs),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen v)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, eval_invRoleVars_eq hwf hR_ev, σ,
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @roles_active_r Rs u v h ih =>
      have hO := satFact_nodes_in_O hsO hTO h
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u) (setBlock (k + N) (encNode v)
        (fun _ => 0)))
      have hrmem : ⟨⟨pActive f m, vBlock (k + N) N⟩,
          [posLit (pRoles f m k) (vBlock 0 k ++ vBlock k N ++ vBlock (k + N) N)]⟩ ∈
            satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]
        left; left; left; left; left; left; right; exact Or.inr (Or.inl rfl)
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pActive_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0))) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hRLen Rs),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen v)]
          exact ih)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, σ, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @anon_mem_concept j u X i h hi ih =>
      have hO := satFact_nodes_in_O hsO hTO h
      let σ := setBlock 0 (encNode u) (setBlock N (encCSet X) (fun _ => 0))
      have hrmem : ⟨⟨pConcept f m i.val, anonVec ((vBlock N m).set i.val (.const 1))⟩,
          [posLit (pRole f m j.val)
            (vBlock 0 N ++ anonVec ((vBlock N m).set i.val (.const 1)))]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_flatMap, List.mem_map]
        left; left; left; left; left; right
        exact ⟨j, List.mem_finRange j, i, List.mem_finRange i, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hcsetD X) hσ0)) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
                eval_list_set_const,
                σ, eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hCLen X), encCSet_set_of_mem hi]
          exact ih)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, eval_anonVec, eval_list_set_const, σ,
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hCLen X),
                encCSet_set_of_mem hi] at hfire
      exact hfire
    | @eq_symm u v h ih =>
      have hO := satFact_nodes_in_O hsO hTO h
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hrmem : ⟨⟨pEq f m, vBlock N N ++ vBlock 0 N⟩,
          [posLit (pEq f m) (vBlock 0 N ++ vBlock N N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]
        left; left; left; left; right; exact Or.inr (Or.inl rfl)
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)]
          exact ih)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @eq_trans u v w h1 h2 ih1 ih2 =>
      have hO1 := satFact_nodes_in_O hsO hTO h1
      have hO2 := satFact_nodes_in_O hsO hTO h2
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (setBlock (2 * N) (encNode w)
        (fun _ => 0)))
      have hrmem : ⟨⟨pEq f m, vBlock 0 N ++ vBlock (2 * N) N⟩,
          [posLit (pEq f m) (vBlock 0 N ++ vBlock N N),
           posLit (pEq f m) (vBlock N N ++ vBlock (2 * N) N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]
        left; left; left; left; right; exact Or.inr (Or.inr (Or.inl rfl))
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO1.1) (setBlock_mem (hnodeD hO1.2) (setBlock_mem (hnodeD hO2.2)
          hσ0)))
        (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v), eval_vBlock_setBlock (hNodeLen w)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen w)] at hfire
      exact hfire
    | @concept_eq i u v hc heq ih1 ih2 =>
      have hO := satFact_nodes_in_O hsO hTO heq
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hrmem : ⟨⟨pConcept f m i.val, vBlock N N⟩, [posLit (pConcept f m i.val) (vBlock 0 N),
           posLit (pEq f m) (vBlock 0 N ++ vBlock N N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_map]
        left; left; left; right; exact ⟨i, List.mem_finRange i, rfl⟩
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, σ, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @named_eq u v hn heq ih1 ih2 =>
      have hO := satFact_nodes_in_O hsO hTO heq
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hrmem : ⟨⟨pNamed f m, vBlock N N⟩, [posLit (pNamed f m) (vBlock 0 N),
           posLit (pEq f m) (vBlock 0 N ++ vBlock N N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]
        left; left; left; left; right; exact Or.inl rfl
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pNamed_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, σ, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @roles_eq_l Rs u v w hr heq ih1 ih2 =>
      have hO1 := satFact_nodes_in_O hsO hTO hr
      have hO2 := satFact_nodes_in_O hsO hTO heq
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u)
        (setBlock (k + N) (encNode w) (setBlock (k + 2 * N) (encNode v) (fun _ => 0))))
      have hrmem : ⟨⟨pRoles f m k, vBlock 0 k ++ vBlock (k + N) N ++ vBlock (k + 2 * N) N⟩,
          [posLit (pRoles f m k) (vBlock 0 k ++ vBlock k N ++ vBlock (k + 2 * N) N),
           posLit (pEq f m) (vBlock k N ++ vBlock (k + N) N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]; right; exact Or.inl rfl
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO1.1)
          (setBlock_mem (hnodeD hO2.2) (setBlock_mem (hnodeD hO1.2) hσ0)))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hRLen Rs),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen w), eval_vBlock_setBlock (hNodeLen v)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ, eval_vBlock_setBlock (hRLen Rs),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen w),
                eval_vBlock_setBlock (hNodeLen v)] at hfire
      exact hfire
    | @roles_eq_r Rs u v w hr heq ih1 ih2 =>
      have hO1 := satFact_nodes_in_O hsO hTO hr
      have hO2 := satFact_nodes_in_O hsO hTO heq
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u)
        (setBlock (k + N) (encNode v) (setBlock (k + 2 * N) (encNode w) (fun _ => 0))))
      have hrmem : ⟨⟨pRoles f m k, vBlock 0 k ++ vBlock k N ++ vBlock (k + 2 * N) N⟩,
          [posLit (pRoles f m k) (vBlock 0 k ++ vBlock k N ++ vBlock (k + N) N),
           posLit (pEq f m) (vBlock (k + N) N ++ vBlock (k + 2 * N) N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append,
          List.mem_cons]; right; exact Or.inr (Or.inl rfl)
      have hfire := fire0 (σ := σ) (hmem_part3 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO1.1)
          (setBlock_mem (hnodeD hO1.2) (setBlock_mem (hnodeD hO2.2) hσ0)))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hRLen Rs),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen v), eval_vBlock_setBlock (hNodeLen w)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ, eval_vBlock_setBlock (hRLen Rs),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen w)] at hfire
      exact hfire
    | @ax_conj_pos lhs d id u hax hd hact hlhs ih_act ih_lhs =>
      have hO := satFact_nodes_in_O hsO hTO hact
      let σ := setBlock 0 (encNode u) (fun _ => 0)
      let lhsLits := lhs.filterMap fun c => (T.cIdx c).map fun ic =>
        posLit (pConcept f m ic.val) (vBlock 0 N)
      have hrmem : ⟨⟨pConcept f m id.val, vBlock 0 N⟩,
          posLit (pActive f m) (vBlock 0 N) :: lhsLits⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.conj lhs (some d), hax, by simp [hd, lhsLits, m, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO) hσ0) (by
          intro l hl
          simp only [List.mem_cons, lhsLits, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨c, hc, ic, hic, rfl⟩
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simpa [posLit_def, Atom.instantiate_def, σ,
              eval_vBlock_setBlock (hNodeLen u)] using ih_act
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simpa [posLit_def, Atom.instantiate_def, σ, eval_vBlock_setBlock (hNodeLen u)]
              using ih_lhs c hc ic hic)
      simpa [Atom.instantiate_def, σ, eval_vBlock_setBlock (hNodeLen u)] using hfire
    | @ax_conj_bot lhs u hax hact hlhs ih_act ih_lhs =>
      have hO := satFact_nodes_in_O hsO hTO hact
      let σ := setBlock 0 (encNode u) (fun _ => 0)
      let lhsLits := lhs.filterMap fun c => (T.cIdx c).map fun ic =>
        posLit (pConcept f m ic.val) (vBlock 0 N)
      have hrmem : ⟨⟨pBot f, []⟩,
          posLit (pActive f m) (vBlock 0 N) :: lhsLits⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.conj lhs none, hax, by simp [lhsLits, m, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pBot_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO) hσ0) (by
          intro l hl
          simp only [List.mem_cons, lhsLits, List.mem_filterMap, Option.map_eq_some_iff] at hl
          rcases hl with rfl | ⟨c, hc, ic, hic, rfl⟩
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simpa [posLit_def, Atom.instantiate_def, σ,
              eval_vBlock_setBlock (hNodeLen u)] using ih_act
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simpa [posLit_def, Atom.instantiate_def, σ, eval_vBlock_setBlock (hNodeLen u)]
              using ih_lhs c hc ic hic)
      simpa [Atom.instantiate_def] using hfire
    | @ax_exR c r' d ic id jr u hax hc hr hd hu ih =>
      have hO := satFact_nodes_in_O hsO hTO hu
      let σ := setBlock 0 (encNode u) (fun _ => 0)
      have hrmem : ⟨⟨pRoles f m k, cList (encRSet (T.supClosure jr)) ++ vBlock 0 N ++
          anonVec (cList (encCSet ({id} : Finset (Fin m))))⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.exR c r' d, hax, by simp [hc, hr, hd, m, k, N]⟩
      have hroles_mem : ⟨pRoles f m k,
          encRSet (T.supClosure jr) ++ encNode u ++ encNode (.anon {id})⟩ ∈ M0 := by
        have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
          (setBlock_mem (hnodeD hO) hσ0) (by
            intro l hl; simp only [List.mem_singleton] at hl; subst hl
            refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simpa [posLit_def, Atom.instantiate_def, σ, eval_vBlock_setBlock (hNodeLen u)] using ih)
        simpa [Atom.instantiate_def, List.map_append, eval_cList, eval_anonVec, hNodeAnon, σ,
          eval_vBlock_setBlock (hNodeLen u)] using hfire
      -- Derive pRole jr u (.anon {id}) via roleOfRoles
      let σ2 := setBlock 0 (encRSet (T.supClosure jr)) (setBlock k (encNode u)
        (setBlock (k + N) (encNode (.anon {id})) (fun _ => 0)))
      have hrmem2 : ⟨⟨pRole f m jr.val, vBlock k N ++ vBlock (k + N) N⟩,
          [posLit (pRoles f m k) ((vBlock 0 k).set jr.val (.const 1) ++ vBlock k N ++
            vBlock (k + N) N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_map]
        left; left; left; left; left; left; left; left; right; exact ⟨jr, List.mem_finRange jr, rfl⟩
      have hfire2 := fire0 (σ := σ2) (hmem_part3 _ hrmem2)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRole_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD _) (setBlock_mem (hnodeD hO)
          (setBlock_mem (hnodeD (fun _ h => by cases h)) hσ0))) (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, eval_list_set_const, σ2,
                eval_vBlock_setBlock (hRLen _), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock (hNodeLen (.anon {id})),
                hRSet_set (T.mem_supClosure_self jr)]
          exact hroles_mem)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ2, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock (hNodeLen (.anon {id}))] at hfire2
      exact hfire2
    | @ax_exL_fwd r' c d jr ic id u v hax hr hc hd hrel hv ih1 ih2 =>
      have hO := satFact_nodes_in_O hsO hTO hrel
      let σ := setBlock 0 (encNode u) (setBlock N (encNode v) (fun _ => 0))
      have hrmem : ⟨⟨pConcept f m id.val, vBlock 0 N⟩,
          [posLit (pRole f m jr.val) (vBlock 0 N ++ vBlock N N),
           posLit (pConcept f m ic.val) (vBlock N N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.exL r' c d, hax, by simp [hr, hc, hd, m, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hO.1) (setBlock_mem (hnodeD hO.2) hσ0)) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen v)]
            assumption)
      simpa [Atom.instantiate_def, σ, eval_vBlock_setBlock (hNodeLen u)] using hfire
    | @ax_exL_anon r' c d jr ic id Rs u Y hax hr hc hd hu hrel hmem ih1 ih2 =>
      have hO := satFact_nodes_in_O hsO hTO hu
      let σ := setBlock 0 (encRSet Rs) (setBlock k (encNode u) (setBlock (k + N) (encCSet Y)
        (fun _ => 0)))
      have hrmem : ⟨⟨pRoles f m k, (vBlock 0 k).set (T.invFin jr).val (.const 1) ++
          vBlock k N ++ anonVec ((vBlock (k + N) m).set id.val (.const 1))⟩,
          [posLit (pConcept f m ic.val) (vBlock k N),
           posLit (pRoles f m k) ((vBlock 0 k).set (T.invFin jr).val (.const 1) ++
             vBlock k N ++ anonVec (vBlock (k + N) m))]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.exL r' c d, hax, by simp [hr, hc, hd, m, k, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hrsetD Rs) (setBlock_mem (hnodeD hO) (setBlock_mem (hcsetD Y) hσ0))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
                eval_list_set_const, σ, eval_vBlock_setBlock (hRLen Rs), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock (hCLen Y), hRSet_set hmem]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, eval_anonVec, eval_list_set_const, σ,
                eval_vBlock_setBlock (hRLen Rs), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock (hCLen Y), hRSet_set hmem,
                encCSet_set_eq_insert] at hfire
      exact hfire
    | @ax_func_eq c r' d ic id jr x y z hax hc hr hd hdy hyx hcx hxz hdz hnz
        ih1 ih2 ih3 ih4 ih5 ih6 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOy := satFact_nodes_in_O hsO hTO hdy
      have hOz := satFact_nodes_in_O hsO hTO hdz
      let σ := setBlock 0 (encNode x) (setBlock N (encNode y) (setBlock (2 * N) (encNode z)
        (fun _ => 0)))
      have hrmem : ⟨⟨pEq f m, vBlock N N ++ vBlock (2 * N) N⟩,
          [posLit (pConcept f m id.val) (vBlock N N),
           posLit (pRole f m (T.invFin jr).val) (vBlock N N ++ vBlock 0 N),
           posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pRole f m jr.val) (vBlock 0 N ++ vBlock (2 * N) N),
           posLit (pConcept f m id.val) (vBlock (2 * N) N),
           posLit (pNamed f m) (vBlock (2 * N) N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.func c r' d, hax, by simp [hc, hr, hd, m, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOy) (setBlock_mem (hnodeD hOz) hσ0))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen x), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen y), eval_vBlock_setBlock (hNodeLen z)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen y), eval_vBlock_setBlock (hNodeLen z)] at hfire
      exact hfire
    | @ax_func_merge c r' d ic id jr x Rs Ss Y Z hax hc hr hd hcx hrR hR hdY hrS hS hdZ
        ih1 ih2 ih3 ih4 ih5 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      let σ := setBlock 0 (encNode x)
        (setBlock N (encRSet Rs)
          (setBlock (N + k) (encCSet Y)
            (setBlock (N + k + m) (encRSet Ss)
              (setBlock (N + 2 * k + m) (encCSet Z)
                (setBlock (N + 2 * k + 2 * m) (encRSet (Rs ∪ Ss))
                  (setBlock (N + 3 * k + 2 * m) (encCSet (Y ∪ Z)) (fun _ => 0)))))))
      have hσm : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (hnodeD hOx) (setBlock_mem (hrsetD Rs) (setBlock_mem (hcsetD Y)
          (setBlock_mem (hrsetD Ss) (setBlock_mem (hcsetD Z) (setBlock_mem (hrsetD _)
            (setBlock_mem (hcsetD _) hσ0))))))
      have hev_x : (vBlock 0 N).map (Term.eval σ) = encNode x :=
        eval_vBlock_setBlock (hNodeLen x)
      have hev_R : (vBlock N k).map (Term.eval σ) = encRSet Rs := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hRLen Rs)]
      have hev_Y : (vBlock (N + k) m).map (Term.eval σ) = encCSet Y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega), eval_vBlock_setBlock (hCLen Y)]
      have hev_S : (vBlock (N + k + m) k).map (Term.eval σ) = encRSet Ss := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega), eval_vBlock_setBlock (hRLen Ss)]
      have hev_Z : (vBlock (N + 2 * k + m) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp [hCLen, m, k, N]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega), eval_vBlock_setBlock (hCLen Z)]
      have hev_T : (vBlock (N + 2 * k + 2 * m) k).map (Term.eval σ) = encRSet (Rs ∪ Ss) := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp [hCLen, m, k, N]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp [hCLen, m, k, N]; omega),
          eval_vBlock_setBlock (hRLen _)]
      have hev_W : (vBlock (N + 3 * k + 2 * m) m).map (Term.eval σ) = encCSet (Y ∪ Z) := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp [hCLen, m, k, N]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp [hCLen, m, k, N]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega), eval_vBlock_setBlock (hCLen _)]
      have hrmem : ⟨⟨pRoles f m k, vBlock (N + 2 * k + 2 * m) k ++ vBlock 0 N ++
          anonVec (vBlock (N + 3 * k + 2 * m) m)⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pRoles f m k) ((vBlock N k).set jr.val (.const 1) ++ vBlock 0 N ++
             anonVec (vBlock (N + k) m)),
           posLit (pConcept f m id.val) (anonVec (vBlock (N + k) m)),
           posLit (pRoles f m k) ((vBlock (N + k + m) k).set jr.val (.const 1) ++ vBlock 0 N ++
             anonVec (vBlock (N + 2 * k + m) m)),
           posLit (pConcept f m id.val) (anonVec (vBlock (N + 2 * k + m) m))] ++
          maxLits f ((vBlock N k).set jr.val (.const 1))
            ((vBlock (N + k + m) k).set jr.val (.const 1)) (vBlock (N + 2 * k + 2 * m) k) ++
          maxLits f (vBlock (N + k) m) (vBlock (N + 2 * k + m) m)
            (vBlock (N + 3 * k + 2 * m) m)⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.func c r' d, hax, by simp [hc, hr, hd, m, k, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with ((rfl | rfl | rfl | rfl | rfl) | ⟨⟨⟨a, b⟩, c'⟩, hzip, rfl⟩) |
            ⟨⟨⟨a, b⟩, c'⟩, hzip, rfl⟩
          · exact ⟨fun _ => by simpa [posLit_def, Atom.instantiate_def, hev_x] using ih1,
            fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
                eval_list_set_const,
                Term.eval_eq1, Term.eval_eq2, hNodeAnon,
                hev_R, hev_x, hev_Y, hRSet_set hrR] using ih2, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, eval_anonVec, hNodeAnon, hev_Y] using ih3,
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
                eval_list_set_const,
                Term.eval_eq1, Term.eval_eq2, hNodeAnon,
                hev_S, hev_x, hev_Z, hRSet_set hrS] using ih4, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, eval_anonVec, hNodeAnon, hev_Z] using ih5,
              fun h => by cases h⟩
          · refine ⟨fun _ => ?_, fun h => by cases h⟩
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hzip
            simp only [List.getElem_zip, Prod.mk.injEq] at hidx_eq
            have hi : idx < k := by simp [vBlock_def] at hidx_lt; omega
            have ha_ev : a.eval σ = (encRSet Rs)[idx]'(by rw [hRLen]; exact hi) := by
              rw [← hidx_eq.1.1]
              have := congrArg (fun l => l[idx]?) (by
                rw [eval_list_set_const, hev_R, hRSet_set hrR] :
                  ((vBlock N k).set jr.val (.const 1)).map (Term.eval σ) = encRSet Rs)
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hRLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            have hb_ev : b.eval σ = (encRSet Ss)[idx]'(by rw [hRLen]; exact hi) := by
              rw [← hidx_eq.1.2]
              have := congrArg (fun l => l[idx]?) (by
                rw [eval_list_set_const, hev_S, hRSet_set hrS] :
                  ((vBlock (N + k + m) k).set jr.val (.const 1)).map (Term.eval σ) = encRSet Ss)
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hRLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            have hc_ev : c'.eval σ = (encRSet (Rs ∪ Ss))[idx]'(by rw [hRLen]; exact hi) := by
              rw [← hidx_eq.2]
              have := congrArg (fun l => l[idx]?) hev_T
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hRLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil, ha_ev, hb_ev,
              hc_ev,
              ← hRSet_max Rs Ss ⟨idx, hi⟩]
            exact hpMax _ _ (encRSet_bits Rs _ (List.getElem_mem _))
              (encRSet_bits Ss _ (List.getElem_mem _))
          · refine ⟨fun _ => ?_, fun h => by cases h⟩
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hzip
            simp only [List.getElem_zip, Prod.mk.injEq] at hidx_eq
            have hi : idx < m := by simp [vBlock_def] at hidx_lt; omega
            have ha_ev : a.eval σ = (encCSet Y)[idx]'(by rw [hCLen]; exact hi) := by
              rw [← hidx_eq.1.1]
              have := congrArg (fun l => l[idx]?) hev_Y
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hCLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            have hb_ev : b.eval σ = (encCSet Z)[idx]'(by rw [hCLen]; exact hi) := by
              rw [← hidx_eq.1.2]
              have := congrArg (fun l => l[idx]?) hev_Z
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hCLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            have hc_ev : c'.eval σ = (encCSet (Y ∪ Z))[idx]'(by rw [hCLen]; exact hi) := by
              rw [← hidx_eq.2]
              have := congrArg (fun l => l[idx]?) hev_W
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hCLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil, ha_ev, hb_ev,
              hc_ev,
              ← encCSet_union_max Y Z ⟨idx, hi⟩]
            exact hpMax _ _ (encCSet_bits Y _ (List.getElem_mem _))
              (encCSet_bits Z _ (List.getElem_mem _)))
      simpa [Atom.instantiate_def, List.map_append, eval_anonVec, hNodeAnon, hev_T, hev_x, hev_W]
        using hfire
    | @ax_func_pull_concept c r' d ic id ie jr x y Rs Ss Z hax hc hr hd hcx hrR hR hdy hrS hS
        hdZ heZ ih1 ih2 ih3 ih4 ih5 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOy := satFact_nodes_in_O hsO hTO hdy
      let σ := setBlock 0 (encNode x) (setBlock N (encNode y) (setBlock (2 * N) (encRSet Rs)
        (setBlock (2 * N + k) (encRSet Ss) (setBlock (2 * N + 2 * k) (encCSet Z) (fun _ => 0)))))
      have hrmem : ⟨⟨pConcept f m ie.val, vBlock N N⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pRoles f m k) ((vBlock (2 * N) k).set (T.invFin jr).val (.const 1) ++
             vBlock N N ++ vBlock 0 N),
           posLit (pConcept f m id.val) (vBlock N N),
           posLit (pRoles f m k) ((vBlock (2 * N + k) k).set jr.val (.const 1) ++
             vBlock 0 N ++ anonVec ((vBlock (2 * N + 2 * k) m).set ie.val (.const 1))),
           posLit (pConcept f m id.val)
             (anonVec ((vBlock (2 * N + 2 * k) m).set ie.val (.const 1)))]⟩ ∈
            satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]; refine ⟨.func c r' d, hax, ?_⟩
        simp only [hc, hr, hd, List.mem_append, List.mem_map]
        left; left; right; exact ⟨ie, List.mem_finRange ie, rfl⟩
      have hev_x : (vBlock 0 N).map (Term.eval σ) = encNode x :=
        eval_vBlock_setBlock (hNodeLen x)
      have hev_y : (vBlock N N).map (Term.eval σ) = encNode y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen y)]
      have hev_R : (vBlock (2 * N) k).map (Term.eval σ) = encRSet Rs := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hRLen Rs)]
      have hev_S : (vBlock (2 * N + k) k).map (Term.eval σ) = encRSet Ss := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hRLen Ss)]
      have hev_Z : (vBlock (2 * N + 2 * k) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hCLen Z)]
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOy) (setBlock_mem (hrsetD Rs)
          (setBlock_mem (hrsetD Ss) (setBlock_mem (hcsetD Z) hσ0))))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
              eval_list_set_const,
              hev_x, hev_y, hev_R, hev_S, hev_Z, hRSet_set hrR, hRSet_set hrS,
              encCSet_set_of_mem heZ]
            assumption)
      simpa [Atom.instantiate_def, hev_y] using hfire
    | @ax_func_pull_roles c r' d ic id jr x y Rs Ss Z hax hc hr hd hcx hrR hR hdy hrS hS hdZ
        ih1 ih2 ih3 ih4 ih5 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOy := satFact_nodes_in_O hsO hTO hdy
      let σ := setBlock 0 (encNode x) (setBlock N (encNode y) (setBlock (2 * N) (encRSet Rs)
        (setBlock (2 * N + k) (encRSet Ss) (setBlock (2 * N + k + k) (encCSet Z)
          (setBlock (2 * N + k + k + m) (encRSet (Rs ∪ T.invFinset Ss)) (fun _ => 0))))))
      have hσm : ∀ v, σ v ∈ O_dom :=
        setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOy) (setBlock_mem (hrsetD Rs)
          (setBlock_mem (hrsetD Ss) (setBlock_mem (hcsetD Z) (setBlock_mem (hrsetD _) hσ0)))))
      have hev_x : (vBlock 0 N).map (Term.eval σ) = encNode x :=
        eval_vBlock_setBlock (hNodeLen x)
      have hev_y : (vBlock N N).map (Term.eval σ) = encNode y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen y)]
      have hev_R : (vBlock (2 * N) k).map (Term.eval σ) = encRSet Rs := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hRLen Rs)]
      have hev_S : (vBlock (2 * N + k) k).map (Term.eval σ) = encRSet Ss := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hRLen Ss)]
      have hev_Z : (vBlock (2 * N + k + k) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hCLen Z)]
      have hev_T : (vBlock (2 * N + k + k + m) k).map (Term.eval σ) =
          encRSet (Rs ∪ T.invFinset Ss) := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hCLen]; omega),
          eval_vBlock_setBlock (hRLen _)]
      have hev_spInv : (((List.finRange k).map fun j =>
          if T.invFin j = jr then .const 1 else Term.var (2 * N + k + (T.invFin j).val)).map
          (Term.eval σ)) = encRSet (T.invFinset Ss) := by
        apply List.ext_getElem (by simp [hRLen]); intro i h1 h2
        have hi : i < k := by rw [hRLen] at h2; exact h2
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        rw [encRSet_invFinset_getElem hwf Ss ⟨i, hi⟩]
        by_cases heq : T.invFin ⟨i, hi⟩ = jr
        · simp only [heq, ↓reduceIte, Term.eval_eq2]
          exact ((encCSet_getElem Ss jr).trans (by simp [hrS])).symm
        · simp only [heq, ↓reduceIte, Term.eval_eq1]
          have := congrArg (fun l => l[(T.invFin ⟨i, hi⟩).val]?) hev_S
          rw [List.getElem?_eq_getElem (by
                simp only [vBlock_def, List.length_map, List.length_range]
                exact (T.invFin ⟨i, hi⟩).isLt),
            List.getElem?_eq_getElem (by rw [hRLen]; exact (T.invFin ⟨i, hi⟩).isLt)] at this
          simpa [vBlock_def, List.getElem_map, Term.eval_eq1, Term.eval_eq2] using this
      have hrmem : ⟨⟨pRoles f m k, vBlock (2 * N + k + k + m) k ++ vBlock N N ++ vBlock 0 N⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pRoles f m k) ((vBlock (2 * N) k).set (T.invFin jr).val (.const 1) ++
             vBlock N N ++ vBlock 0 N),
           posLit (pConcept f m id.val) (vBlock N N),
           posLit (pRoles f m k) ((vBlock (2 * N + k) k).set jr.val (.const 1) ++
             vBlock 0 N ++ anonVec (vBlock (2 * N + k + k) m)),
           posLit (pConcept f m id.val) (anonVec (vBlock (2 * N + k + k) m))] ++
          maxLits f ((vBlock (2 * N) k).set (T.invFin jr).val (.const 1))
            ((List.finRange k).map fun j =>
              if T.invFin j = jr then .const 1 else Term.var (2 * N + k + (T.invFin j).val))
            (vBlock (2 * N + k + k + m) k)⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.func c r' d, hax, by simp [hc, hr, hd, m, k, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRoles_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            maxLits_def, List.mem_map] at hl
          rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨⟨⟨a, b⟩, c'⟩, hzip, rfl⟩
          · exact ⟨fun _ => by simpa [posLit_def, Atom.instantiate_def, hev_x] using ih1,
            fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, List.map_append, eval_list_set_const,
                Term.eval_eq1, Term.eval_eq2,
                hev_R, hev_y, hev_x, hRSet_set hrR] using ih2, fun h => by cases h⟩
          · exact ⟨fun _ => by simpa [posLit_def, Atom.instantiate_def, hev_y] using ih3,
            fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
                eval_list_set_const,
                Term.eval_eq1, Term.eval_eq2, hNodeAnon,
                hev_S, hev_x, hev_Z, hRSet_set hrS] using ih4, fun h => by cases h⟩
          · exact ⟨fun _ => by
              simpa [posLit_def, Atom.instantiate_def, eval_anonVec, hNodeAnon, hev_Z] using ih5,
              fun h => by cases h⟩
          · refine ⟨fun _ => ?_, fun h => by cases h⟩
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hzip
            simp only [List.getElem_zip, Prod.mk.injEq] at hidx_eq
            have hi : idx < k := by simp [vBlock_def] at hidx_lt; omega
            have ha_ev : a.eval σ = (encRSet Rs)[idx]'(by rw [hRLen]; exact hi) := by
              rw [← hidx_eq.1.1]
              have := congrArg (fun l => l[idx]?) (by
                rw [eval_list_set_const, hev_R, hRSet_set hrR] :
                  ((vBlock (2 * N) k).set (T.invFin jr).val (.const 1)).map (Term.eval σ) =
                    encRSet Rs)
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hRLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            have hb_ev : b.eval σ =
                (encRSet (T.invFinset Ss))[idx]'(by rw [hRLen]; exact hi) := by
              rw [← hidx_eq.1.2]
              have := congrArg (fun l => l[idx]?) hev_spInv
              rw [List.getElem?_eq_getElem (by simp [hi]),
                List.getElem?_eq_getElem (by rw [hRLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this ⊢; exact this
            have hc_ev : c'.eval σ =
                (encRSet (Rs ∪ T.invFinset Ss))[idx]'(by rw [hRLen]; exact hi) := by
              rw [← hidx_eq.2]
              have := congrArg (fun l => l[idx]?) hev_T
              rw [List.getElem?_eq_getElem (by simp [vBlock_def, hi]),
                List.getElem?_eq_getElem (by rw [hRLen]; exact hi)] at this
              simp only [List.getElem_map, Option.some.injEq] at this; exact this
            simp only [posLit_def, Atom.instantiate_def, List.map_cons, List.map_nil, ha_ev, hb_ev,
              hc_ev,
              ← hRSet_max Rs (T.invFinset Ss) ⟨idx, hi⟩]
            exact hpMax _ _ (encRSet_bits Rs _ (List.getElem_mem _))
              (encRSet_bits (T.invFinset Ss) _ (List.getElem_mem _)))
      simpa [Atom.instantiate_def, List.map_append, hev_T, hev_y, hev_x] using hfire
    | @ax_func_named c r' d ic id jr x y hax hc hr hd hdy hyx hcx hnx ih1 ih2 ih3 ih4 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOy := satFact_nodes_in_O hsO hTO hdy
      let σ := setBlock 0 (encNode x) (setBlock N (encNode y) (fun _ => 0))
      have hrmem : ⟨⟨pNamed f m, vBlock N N⟩,
          [posLit (pConcept f m id.val) (vBlock N N),
           posLit (pRole f m (T.invFin jr).val) (vBlock N N ++ vBlock 0 N),
           posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pNamed f m) (vBlock 0 N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.func c r' d, hax, by simp [hc, hr, hd, m, N]⟩
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pNamed_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOy) hσ0)) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ,
                eval_vBlock_setBlock (hNodeLen x), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen y)]
            assumption)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, σ, eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen y)] at hfire
      exact hfire
    | @ax_func_named_role c r' d ic id jr js x y Rs Z hax hc hr hd hcx hrR hR hdZ hxy hdy hny hjs
        ih1 ih2 ih3 ih4 ih5 ih6 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOy := satFact_nodes_in_O hsO hTO hdy
      let σ := setBlock 0 (encNode x) (setBlock N (encNode y) (setBlock (2 * N) (encRSet Rs)
        (setBlock (2 * N + k) (encCSet Z) (fun _ => 0))))
      have hrmem : ⟨⟨pRole f m js.val, vBlock 0 N ++ vBlock N N⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pRoles f m k) (((vBlock (2 * N) k).set jr.val (.const 1)).set js.val (.const 1)
             ++
             vBlock 0 N ++ anonVec (vBlock (2 * N + k) m)),
           posLit (pConcept f m id.val) (anonVec (vBlock (2 * N + k) m)),
           posLit (pRole f m jr.val) (vBlock 0 N ++ vBlock N N),
           posLit (pConcept f m id.val) (vBlock N N),
           posLit (pNamed f m) (vBlock N N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]; refine ⟨.func c r' d, hax, ?_⟩
        simp only [hc, hr, hd, List.mem_append, List.mem_map]
        left; right; exact ⟨js, List.mem_finRange js, rfl⟩
      have hev_x : (vBlock 0 N).map (Term.eval σ) = encNode x :=
        eval_vBlock_setBlock (hNodeLen x)
      have hev_y : (vBlock N N).map (Term.eval σ) = encNode y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen y)]
      have hev_R : (vBlock (2 * N) k).map (Term.eval σ) = encRSet Rs := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hRLen Rs)]
      have hev_Z : (vBlock (2 * N + k) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hCLen Z)]
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pRole_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOy) (setBlock_mem (hrsetD Rs)
          (setBlock_mem (hcsetD Z) hσ0)))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
              eval_list_set_const,
              hev_x, hev_y, hev_R, hev_Z, hRSet_set hrR, hRSet_set hjs]
            assumption)
      simpa [Atom.instantiate_def, List.map_append, hev_x, hev_y] using hfire
    | @ax_func_named_concept c r' d ic id ie jr x y Rs Z hax hc hr hd hcx hrR hR hdZ hxy hdy hny
        heZ ih1 ih2 ih3 ih4 ih5 ih6 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOy := satFact_nodes_in_O hsO hTO hdy
      let σ := setBlock 0 (encNode x) (setBlock N (encNode y) (setBlock (2 * N) (encRSet Rs)
        (setBlock (2 * N + k) (encCSet Z) (fun _ => 0))))
      have hrmem : ⟨⟨pConcept f m ie.val, vBlock N N⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pRoles f m k) ((vBlock (2 * N) k).set jr.val (.const 1) ++
             vBlock 0 N ++ anonVec ((vBlock (2 * N + k) m).set ie.val (.const 1))),
           posLit (pConcept f m id.val) (anonVec ((vBlock (2 * N + k) m).set ie.val (.const 1))),
           posLit (pRole f m jr.val) (vBlock 0 N ++ vBlock N N),
           posLit (pConcept f m id.val) (vBlock N N),
           posLit (pNamed f m) (vBlock N N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]; refine ⟨.func c r' d, hax, ?_⟩
        simp only [hc, hr, hd, List.mem_append, List.mem_map]
        right; exact ⟨ie, List.mem_finRange ie, rfl⟩
      have hev_x : (vBlock 0 N).map (Term.eval σ) = encNode x :=
        eval_vBlock_setBlock (hNodeLen x)
      have hev_y : (vBlock N N).map (Term.eval σ) = encNode y := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen y)]
      have hev_R : (vBlock (2 * N) k).map (Term.eval σ) = encRSet Rs := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hRLen Rs)]
      have hev_Z : (vBlock (2 * N + k) m).map (Term.eval σ) = encCSet Z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hRLen]; omega),
          eval_vBlock_setBlock (hCLen Z)]
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOy) (setBlock_mem (hrsetD Rs)
          (setBlock_mem (hcsetD Z) hσ0)))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_anonVec,
              eval_list_set_const,
              hev_x, hev_y, hev_R, hev_Z, hRSet_set hrR, encCSet_set_of_mem heZ]
            assumption)
      simpa [Atom.instantiate_def, hev_y] using hfire
    | @ax_func_parent_eq c r' d ic id jr Rs q x z hax hc hr hd hR hrR hcx hdq hxz hdz hnz
        ih1 ih2 ih3 ih4 ih5 ih6 =>
      have hOx := satFact_nodes_in_O hsO hTO hcx
      have hOq := satFact_nodes_in_O hsO hTO hdq
      have hOz := satFact_nodes_in_O hsO hTO hdz
      let σ := setBlock 0 (encNode x) (setBlock N (encNode q) (setBlock (2 * N) (encNode z)
        (setBlock (3 * N) (encRSet Rs) (fun _ => 0))))
      have hrmem : ⟨⟨pEq f m, vBlock N N ++ vBlock (2 * N) N⟩,
          [posLit (pRoles f m k) ((vBlock (3 * N) k).set (T.invFin jr).val (.const 1) ++
             vBlock N N ++ vBlock 0 N),
           posLit (pConcept f m ic.val) (vBlock 0 N),
           posLit (pConcept f m id.val) (vBlock N N),
           posLit (pRole f m jr.val) (vBlock 0 N ++ vBlock (2 * N) N),
           posLit (pConcept f m id.val) (vBlock (2 * N) N),
           posLit (pNamed f m) (vBlock (2 * N) N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]
        exact ⟨.func c r' d, hax, by simp [hc, hr, hd, m, k, N]⟩
      have hev_x : (vBlock 0 N).map (Term.eval σ) = encNode x :=
        eval_vBlock_setBlock (hNodeLen x)
      have hev_q : (vBlock N N).map (Term.eval σ) = encNode q := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen q)]
      have hev_z : (vBlock (2 * N) N).map (Term.eval σ) = encNode z := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hNodeLen z)]
      have hev_R : (vBlock (3 * N) k).map (Term.eval σ) = encRSet Rs := by
        rw [eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock_disj (by simp only [hNodeLen]; omega),
          eval_vBlock_setBlock (hRLen Rs)]
      have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOx) (setBlock_mem (hnodeD hOq) (setBlock_mem (hnodeD hOz)
          (setBlock_mem (hrsetD Rs) hσ0)))) (by
          intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simp only [posLit_def, Atom.instantiate_def, List.map_append, eval_list_set_const,
              hev_x, hev_q, hev_z, hev_R, hRSet_set hrR]
            assumption)
      simpa [Atom.instantiate_def, List.map_append, hev_q, hev_z] using hfire
    | @ax_nomR c a ic u hax hc hu ih =>
      have hOu := satFact_nodes_in_O hsO hTO hu
      have hOa : a ∈ O := (satFact_nodes_in_O hsO hTO (.ax_nomR hax hc hu)).1 a rfl
      let σ := setBlock 0 (encNode u) (fun _ => 0)
      have hrmem : ⟨⟨pEq f m, vBlock 0 N ++ indVec (.const a) m⟩,
          [posLit (pConcept f m ic.val) (vBlock 0 N)]⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]; exact ⟨.nomR c a, hax, by simp [hc, m, N]⟩
      have heq_ua : ⟨pEq f m, encNode u ++ encNode (@SatNode.ind m a)⟩ ∈ M0 := by
        have hfire := fire0 (σ := σ) (hmem_part4 _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pEq_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])
          (setBlock_mem (hnodeD hOu) hσ0) (by
            intro l hl; simp only [List.mem_singleton] at hl; subst hl
            refine ⟨fun _ => ?_, fun hn => by cases hn⟩
            simpa [posLit_def, Atom.instantiate_def, σ, eval_vBlock_setBlock (hNodeLen u)] using ih)
        simpa [Atom.instantiate_def, List.map_append, eval_indVec, Term.eval_eq1, Term.eval_eq2, σ,
          eval_vBlock_setBlock (hNodeLen u)] using hfire
      -- Flip via eqSymm
      let σ2 := setBlock 0 (encNode u) (setBlock N (encNode (@SatNode.ind m a)) (fun _ => 0))
      have hrmem2 : ⟨⟨pEq f m, vBlock N N ++ vBlock 0 N⟩,
          [posLit (pEq f m) (vBlock 0 N ++ vBlock N N)]⟩ ∈ satCoreRules T f := by
        simp only [satCoreRules_def, List.mem_append, List.mem_cons]
        left; left; left; left; right; exact Or.inr (Or.inl rfl)
      have hfire2 := fire0 (σ := σ2) (hmem_part3 _ hrmem2)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pEq_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        (setBlock_mem (hnodeD hOu) (setBlock_mem (hnodeD (fun _ h => by cases h; exact hOa)) hσ0))
        (by
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨fun _ => ?_, fun hn => by cases hn⟩
          simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [posLit_def, Atom.instantiate_def, List.map_append, σ2,
                eval_vBlock_setBlock (hNodeLen u), eval_vBlock_setBlock_disj,
                eval_vBlock_setBlock (hNodeLen (.ind a))]
          exact heq_ua)
      simp (discharger :=
              simp only [hRLen, hNodeLen, hCLen, m, k, N]; omega)
              only [Atom.instantiate_def, List.map_append, σ2, eval_vBlock_setBlock (hNodeLen u),
                eval_vBlock_setBlock_disj, eval_vBlock_setBlock (hNodeLen (.ind a))] at hfire2
      exact hfire2
    | @ax_nomL a c ic hax hc =>
      have hrmem : ⟨⟨pConcept f m ic.val, indVec (.const a) m⟩, []⟩ ∈ satAxiomRules T f := by
        simp only [satAxiomRules_def, List.mem_flatMap]; exact ⟨.nomL a c, hax, by simp [hc, m]⟩
      have hfire := fire0 (σ := fun _ => 0) (hmem_part4 _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pConcept_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσ0 (fun _ hl => by cases hl)
      simpa [Atom.instantiate_def, eval_indVec, Term.eval_eq1, Term.eval_eq2] using hfire
  -- Put all 12 disjuncts of S0Model together!
  intro g hg
  rcases hg with hs | ⟨hp, b, ha, hb⟩ | ⟨hp, a, b, c, ha, ha01, hb01, rfl⟩ |
    ⟨hp, c, ha⟩ | ⟨hp, R1, R2, X1, X2, ha, hle⟩ | ⟨hp, u, ha, hsat⟩ |
    ⟨hp, u, ha, hsat⟩ | ⟨hp, u, v, ha, hsat⟩ | ⟨ic, hp, u, ha, hsat⟩ |
    ⟨jr, hp, u, v, ha, hsat⟩ | ⟨hp, Rs, u, v, ha, hsat⟩ | ⟨hp, ha, hsat⟩
  · exact base_subset_evalStrata R strat.stratum O_dom { a | a ∈ s } 1 hs
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hpBit b hb
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hpMax a b ha01 hb01
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hpNextCol c
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hpAnonLe R1 R2 X1 X2 hle
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
  · cases g; dsimp only at hp ha; subst hp; subst ha; exact hSat hsat
/-- Exact equality between Stratum 0 of `hornALCHOIQProg` and `S0Model`. -/
theorem evalStrata_0_eq_S0Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 1 = S0Model T sigList s O :=
  Set.Subset.antisymm
    (evalStrata_0_subset_S0Model T hwf uq freeVars sigList s hsig O_dom)
    (S0Model_subset_evalStrata_0 T hwf uq freeVars sigList s hsig O_dom hO_sub)
end Papers.arxiv_2203_09361
