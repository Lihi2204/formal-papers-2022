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


public import Papers.arxiv_2203_09361.HornALCHOIQRewritingS0Def

public section

namespace Papers.arxiv_2203_09361

/-! ### Stratum-0 Soundness (`M₀ ⊆ S0Model`) -/

/-- Helper: rule firing in `S0Model` preserves `S0Model` for every Stratum-0 rule in
`hornALCHOIQProg`. -/
theorem evalStrata_0_subset_S0Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (O_dom : Finset ℕ) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 1 ⊆ S0Model T sigList s O := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  have hO_012 : ∀ c ∈ [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList, c ∈ O := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_toList] at hc
    simp only [O, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hc with ((rfl | rfl | rfl) | hT) | hq
    · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inl (Or.inr hT))
    · exact Or.inr (Or.inr hq)
  change OrderHom.lfp (stratumStep R strat.stratum 0 O_dom { a | a ∈ s }) ⊆ S0Model T sigList s O
  apply OrderHom.lfp_le
  intro g hg
  rcases hg with hbase | ⟨r, hr, hst, σ, _, hbody, rfl⟩
  · exact Or.inl hbase
  have hpos_mem : ∀ l ∈ r.body, l.pos = true → l.atom.ground σ ∈ S0Model T sigList s O := by
    intro l hl hp
    have h := hbody l hl
    simp only [Literal.holdsAt_def, hp, ↓reduceIte] at h
    exact h
  simp only [R, hornALCHOIQProg_def, List.mem_append] at hr
  rcases hr with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  -- Part 1: primHelperRules
  · simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h1
    rcases h1 with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨pos, hpos, rfl⟩))
    · exact (S0Model_pBit_iff hsig).mpr ⟨0, rfl, Or.inl rfl⟩
    · exact (S0Model_pBit_iff hsig).mpr ⟨1, rfl, Or.inr rfl⟩
    · exact (S0Model_pMax_iff hsig).mpr ⟨0, 0, 0, rfl, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact (S0Model_pMax_iff hsig).mpr ⟨0, 1, 1, rfl, Or.inl rfl, Or.inr rfl, rfl⟩
    · exact (S0Model_pMax_iff hsig).mpr ⟨1, 0, 1, rfl, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact (S0Model_pMax_iff hsig).mpr ⟨1, 1, 1, rfl, Or.inr rfl, Or.inr rfl, rfl⟩
    · exact (S0Model_pNextCol_iff hsig).mpr ⟨0, rfl⟩
    · exact (S0Model_pNextCol_iff hsig).mpr ⟨1, rfl⟩
    · exact (S0Model_pNextCol_iff hsig).mpr ⟨2, rfl⟩
    · -- eqRule for pAnonLe
      have hbits := eval_bitGuards_S0 hsig (fun l hl => hpos_mem l hl (by
        simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
      set vs := (vBlock 0 (k + m)).map (Term.eval σ)
      have hvlen : vs.length = k + m := by simp [vs, vBlock_def]
      let rBits := vs.take k
      let xBits := vs.drop k
      have hrlen : rBits.length = k := by simp [rBits, hvlen]
      have hxlen : xBits.length = m := by simp [xBits, hvlen]
      let R1 := decFinset (m := k) rBits
      let X1 := decFinset (m := m) xBits
      have hR1 : encRSet R1 = rBits :=
        encCSet_decFinset hrlen (fun b hb => hbits b (List.mem_of_mem_take hb))
      have hX1 : encCSet X1 = xBits :=
        encCSet_decFinset hxlen (fun b hb => hbits b (List.mem_of_mem_drop hb))
      have hvs : encRSet R1 ++ encCSet X1 = vs := by rw [hR1, hX1]; exact List.take_append_drop k vs
      rw [Atom.ground_def]; apply (S0Model_pAnonLe_iff hsig).mpr
      refine ⟨R1, R1, X1, X1, ?_, anonLe_refl _⟩
      simp only [List.map_append]
      rw [List.append_assoc (encRSet R1 ++ encCSet X1), hvs]
    · -- ltRules for pAnonLe
      have hpos_lt : pos < k + m := List.mem_range.mp hpos
      have hbp := eval_bitGuards_S0 hsig (fun l hl => hpos_mem l
        (List.mem_append_left _ (List.mem_append_left _ hl))
        (by simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
      have hbs1 := eval_bitGuards_S0 hsig (fun l hl => hpos_mem l
        (List.mem_append_left _ (List.mem_append_right _ hl))
        (by simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
      have hbs2 := eval_bitGuards_S0 hsig (fun l hl => hpos_mem l
        (List.mem_append_right _ hl)
        (by simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
      set pV := (vBlock 0 pos).map (Term.eval σ)
      set s1V := (vBlock pos (k + m - pos - 1)).map (Term.eval σ)
      set s2V := (vBlock (pos + (k + m)) (k + m - pos - 1)).map (Term.eval σ)
      let v1 := pV ++ [0] ++ s1V
      let v2 := pV ++ [1] ++ s2V
      have hv1_len : v1.length = k + m := by simp [v1, pV, s1V, vBlock_def]; omega
      have hv2_len : v2.length = k + m := by simp [v2, pV, s2V, vBlock_def]; omega
      have hv1_bits : ∀ b ∈ v1, b = 0 ∨ b = 1 := by
        intro b hb; simp only [v1, List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact hbp b hb
        · exact Or.inl rfl
        · exact hbs1 b hb
      have hv2_bits : ∀ b ∈ v2, b = 0 ∨ b = 1 := by
        intro b hb; simp only [v2, List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact hbp b hb
        · exact Or.inr rfl
        · exact hbs2 b hb
      let R1 := decFinset (m := k) (v1.take k)
      let X1 := decFinset (m := m) (v1.drop k)
      let R2 := decFinset (m := k) (v2.take k)
      let X2 := decFinset (m := m) (v2.drop k)
      have hv1_eq : encRSet R1 ++ encCSet X1 = v1 := by
        have hR1 : encRSet R1 = v1.take k :=
          encCSet_decFinset (by simp [hv1_len]) (fun b hb => hv1_bits b (List.mem_of_mem_take hb))
        have hX1 : encCSet X1 = v1.drop k :=
          encCSet_decFinset (by simp [hv1_len]) (fun b hb => hv1_bits b (List.mem_of_mem_drop hb))
        rw [hR1, hX1]; exact List.take_append_drop k v1
      have hv2_eq : encRSet R2 ++ encCSet X2 = v2 := by
        have hR2 : encRSet R2 = v2.take k :=
          encCSet_decFinset (by simp [hv2_len]) (fun b hb => hv2_bits b (List.mem_of_mem_take hb))
        have hX2 : encCSet X2 = v2.drop k :=
          encCSet_decFinset (by simp [hv2_len]) (fun b hb => hv2_bits b (List.mem_of_mem_drop hb))
        rw [hR2, hX2]; exact List.take_append_drop k v2
      rw [Atom.ground_def]; apply (S0Model_pAnonLe_iff hsig).mpr
      refine ⟨R1, R2, X1, X2, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, Term.eval_eq2]
        rw [List.append_assoc (encRSet R1 ++ encCSet X1), hv1_eq, hv2_eq]
      · rw [anonLe_iff_bitVec]; right
        refine ⟨pos, hpos_lt, fun i hi => ?_, ?_, ?_⟩
        · have hpv_len : pV.length = pos := by simp [pV, vBlock_def]
          have h1 : (encRSet R1 ++ encCSet X1)[i]'(by
              simp [encRSet_length, encCSet_length]; omega) = pV[i]'(by omega) := by
            simp only [hv1_eq, v1, List.append_assoc,
              List.getElem_append_left (by rw [hpv_len]; omega)]
          have h2 : (encRSet R2 ++ encCSet X2)[i]'(by
              simp [encRSet_length, encCSet_length]; omega) = pV[i]'(by omega) := by
            simp only [hv2_eq, v2, List.append_assoc,
              List.getElem_append_left (by rw [hpv_len]; omega)]
          rw [h1, h2]
        · have hpv_len : pV.length = pos := by simp [pV, vBlock_def]
          simp only [hv1_eq, v1, List.append_assoc, List.getElem_append_right hpv_len.le, hpv_len,
            Nat.sub_self, List.cons_append, List.getElem_cons_zero]
        · have hpv_len : pV.length = pos := by simp [pV, vBlock_def]
          simp only [hv2_eq, v2, List.append_assoc, List.getElem_append_right hpv_len.le, hpv_len,
            Nat.sub_self, List.cons_append, List.getElem_cons_zero]
  -- Part 2: indSeedRules
  · simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨c, hc, rfl | rfl⟩ | ⟨p, hp, pos, hpos, rfl | rfl⟩
    · rw [Atom.ground_def, eval_indVec]
      have hc' : c ∈ [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; exact hc
      exact (S0Model_pActive_iff hsig).mpr ⟨.ind c, rfl, .active_ind (hO_012 c hc')⟩
    · rw [Atom.ground_def, eval_indVec]
      have hc' : c ∈ [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; exact hc
      exact (S0Model_pNamed_iff hsig).mpr ⟨.ind c, rfl, .named_ind (hO_012 c hc')⟩
    · have hm := hpos_mem _ List.mem_cons_self rfl
      have hplt : p.id < f := by
        have hle : ∀ ps : List PredSym, p ∈ ps →
            p.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
          intro ps hps; induction ps with
          | nil => cases hps
          | cons hd tl ih =>
            rcases List.mem_cons.mp hps with rfl | htl
            · exact le_max_left _ _
            · exact (ih htl).trans (le_max_right _ _)
        have := hle sigList hp; dsimp only [f, rewFreshId_def]; omega
      have hgs : ⟨p, (vBlock 0 p.arity).map (Term.eval σ)⟩ ∈ s :=
        (S0Model_edb_iff hplt).mp hm
      have haO : σ pos ∈ O := Finset.mem_union_left _ (mem_adom_of_mem_state hgs
        (List.mem_map.mpr ⟨.var pos, by
          rw [vBlock_def]; exact List.mem_map.mpr ⟨pos, hpos, by simp⟩, rfl⟩))
      rw [Atom.ground_def, eval_indVec]
      exact (S0Model_pActive_iff hsig).mpr ⟨.ind (σ pos), rfl, .active_ind haO⟩
    · have hm := hpos_mem _ List.mem_cons_self rfl
      have hplt : p.id < f := by
        have hle : ∀ ps : List PredSym, p ∈ ps →
            p.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
          intro ps hps; induction ps with
          | nil => cases hps
          | cons hd tl ih =>
            rcases List.mem_cons.mp hps with rfl | htl
            · exact le_max_left _ _
            · exact (ih htl).trans (le_max_right _ _)
        have := hle sigList hp; dsimp only [f, rewFreshId_def]; omega
      have hgs : ⟨p, (vBlock 0 p.arity).map (Term.eval σ)⟩ ∈ s :=
        (S0Model_edb_iff hplt).mp hm
      have haO : σ pos ∈ O := Finset.mem_union_left _ (mem_adom_of_mem_state hgs
        (List.mem_map.mpr ⟨.var pos, by
          rw [vBlock_def]; exact List.mem_map.mpr ⟨pos, hpos, by simp⟩, rfl⟩))
      rw [Atom.ground_def, eval_indVec]
      exact (S0Model_pNamed_iff hsig).mpr ⟨.ind (σ pos), rfl, .named_ind haO⟩
  -- Part 3: satCoreRules
  · simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h3
    rcases h3 with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) |
      (rfl | rfl)) | ⟨jr, _, ic, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨ic, _, rfl⟩) | ⟨jr, _, rfl⟩) |
      ⟨jr, _, rfl⟩) | (rfl | rfl))
    · -- aboxConcept
      have hm := hpos_mem _ List.mem_cons_self rfl
      have hlt : (conceptPred (T.concepts.get ic)).id < f := by
        have hle : ∀ (c : ℕ) (cs : List ℕ), c ∈ cs → c ≤ cs.foldr max 0 := by
          intro c cs hc; induction cs with
          | nil => cases hc
          | cons hd tl ih =>
            rcases List.mem_cons.mp hc with rfl | htl
            · exact le_max_left _ _
            · exact (ih htl).trans (le_max_right _ _)
        have := hle _ _ (List.get_mem T.concepts ic)
        simp only [conceptPred_def, f, rewFreshId_def]; omega
      have hgs := (S0Model_edb_iff hlt).mp hm
      simp only [posLit_def, Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1] at hgs
      rw [Atom.ground_def, eval_indVec]
      exact (S0Model_pConcept_iff hsig ic).mpr
        ⟨.ind (σ 0), rfl, .abox_concept hgs (T.cIdx_get hwf ic)⟩
    · -- aboxRole
      have hm := hpos_mem _ List.mem_cons_self rfl
      have hlt : (rolePred (T.roles.get jr)).id < f := by
        have hle : ∀ (r' : ℕ) (rs : List ℕ), r' ∈ rs → r' ≤ rs.foldr max 0 := by
          intro r' rs hr'; induction rs with
          | nil => cases hr'
          | cons hd tl ih =>
            rcases List.mem_cons.mp hr' with rfl | htl
            · exact le_max_left _ _
            · exact (ih htl).trans (le_max_right _ _)
        have := hle _ _ (List.get_mem T.roles jr)
        simp only [rolePred_def, f, rewFreshId_def]; omega
      have hgs := (S0Model_edb_iff hlt).mp hm
      simp only [posLit_def, Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq1] at hgs
      rw [Atom.ground_def]; simp only [List.map_append, eval_indVec]
      exact (S0Model_pRole_iff hsig jr).mpr
        ⟨.ind (σ 0), .ind (σ 1), rfl, .abox_role hgs (T.rIdx_get hwf jr)⟩
    · -- roleOfRoles
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def, List.map_append, eval_list_set_const] at hm
      obtain ⟨Rs, u, v, heq, hsat⟩ := (S0Model_pRoles_iff hsig).mp hm
      obtain ⟨hr, hu, hv⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) heq
      have hjr : jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hr
      rw [Atom.ground_def]; simp only [List.map_append, hu, hv]
      exact (S0Model_pRole_iff hsig jr).mpr ⟨u, v, rfl, .role_of_roles hsat hjr⟩
    · -- rolesOfRole
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm
      obtain ⟨u, v, heq, hsat⟩ := (S0Model_pRole_iff hsig jr).mp hm
      obtain ⟨hu, hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq
      rw [Atom.ground_def]; simp only [List.map_append, eval_cList, hu, hv]
      exact (S0Model_pRoles_iff hsig).mpr ⟨T.supClosure jr, u, v, rfl, .roles_of_role hsat⟩
    · -- rolesInvNamed
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨Rs, u, v, heq, hsat⟩ := (S0Model_pRoles_iff hsig).mp hm1
      obtain ⟨hr, hu, hv⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) heq
      obtain ⟨v', hv', hn⟩ := (S0Model_pNamed_iff hsig).mp hm2
      have hvv' : v = v' := encNode_injective (hv.symm.trans hv')
      subst hvv'
      rw [Atom.ground_def]; simp only [List.map_append, hu, hv]
      rw [eval_invRoleVars_eq hwf hr]
      exact (S0Model_pRoles_iff hsig).mpr ⟨T.invFinset Rs, v, u, rfl, .roles_inv_named hsat hn⟩
    · -- rolesActiveR
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm
      obtain ⟨Rs, u, v, heq, hsat⟩ := (S0Model_pRoles_iff hsig).mp hm
      obtain ⟨_, _, hv⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) heq
      rw [Atom.ground_def, hv]
      exact (S0Model_pActive_iff hsig).mpr ⟨v, rfl, .roles_active_r hsat⟩
    · -- anonMemConcept
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
        eval_list_set_const] at hm
      obtain ⟨u, v, heq, hsat⟩ := (S0Model_pRole_iff hsig jr).mp hm
      obtain ⟨_, hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq
      obtain ⟨X, rfl, hX⟩ := eval_anonVec_eq_encNode hv
      have hic : ic ∈ X := encCSet_set_eq_self_iff (by simp [vBlock_def]) hX
      rw [Atom.ground_def, eval_anonVec, eval_list_set_const, hX]
      exact (S0Model_pConcept_iff hsig ic).mpr ⟨.anon X, rfl, .anon_mem_concept hsat hic⟩
    · -- namedEq
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨u, hu, hn⟩ := (S0Model_pNamed_iff hsig).mp hm1
      obtain ⟨u', v, heq, hsat⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hu', hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq
      have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
      rw [Atom.ground_def, hv]
      exact (S0Model_pNamed_iff hsig).mpr ⟨v, rfl, .named_eq hn hsat⟩
    · -- eqSymm
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm
      obtain ⟨u, v, heq, hsat⟩ := (S0Model_pEq_iff hsig).mp hm
      obtain ⟨hu, hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq
      rw [Atom.ground_def]; simp only [List.map_append, hu, hv]
      exact (S0Model_pEq_iff hsig).mpr ⟨v, u, rfl, .eq_symm hsat⟩
    · -- eqTrans
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨u, v, heq1, h1⟩ := (S0Model_pEq_iff hsig).mp hm1
      obtain ⟨v', w, heq2, h2⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hu, hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq1
      obtain ⟨hv', hw⟩ := eval_split_node_pair (by simp [vBlock_def]) heq2
      have hvv' : v = v' := encNode_injective (hv.symm.trans hv'); subst hvv'
      rw [Atom.ground_def]; simp only [List.map_append, hu, hw]
      exact (S0Model_pEq_iff hsig).mpr ⟨u, w, rfl, .eq_trans h1 h2⟩
    · -- conceptEq
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨u, hu, hc⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
      obtain ⟨u', v, heq, hsat⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hu', hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq
      have huu' : u = u' := encNode_injective (hu.symm.trans hu'); subst huu'
      rw [Atom.ground_def, hv]
      exact (S0Model_pConcept_iff hsig ic).mpr ⟨v, rfl, .concept_eq hc hsat⟩
    · -- roleEqL
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨u1, v, heq1, h1⟩ := (S0Model_pRole_iff hsig jr).mp hm1
      obtain ⟨u1', u2, heq2, h2⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hu1, hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq1
      obtain ⟨hu1', hu2⟩ := eval_split_node_pair (by simp [vBlock_def]) heq2
      have heq : u1 = u1' := encNode_injective (hu1.symm.trans hu1'); subst heq
      rw [Atom.ground_def]; simp only [List.map_append, hu2, hv]
      exact (S0Model_pRole_iff hsig jr).mpr ⟨u2, v, rfl,
        .role_of_roles (.roles_eq_l (.roles_of_role h1) h2) (T.mem_supClosure_self jr)⟩
    · -- roleEqR
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨u, v1, heq1, h1⟩ := (S0Model_pRole_iff hsig jr).mp hm1
      obtain ⟨v1', v2, heq2, h2⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hu, hv1⟩ := eval_split_node_pair (by simp [vBlock_def]) heq1
      obtain ⟨hv1', hv2⟩ := eval_split_node_pair (by simp [vBlock_def]) heq2
      have heq : v1 = v1' := encNode_injective (hv1.symm.trans hv1'); subst heq
      rw [Atom.ground_def]; simp only [List.map_append, hu, hv2]
      exact (S0Model_pRole_iff hsig jr).mpr ⟨u, v2, rfl,
        .role_of_roles (.roles_eq_r (.roles_of_role h1) h2) (T.mem_supClosure_self jr)⟩
    · -- rolesEqL
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨Rs, u1, v, heq1, h1⟩ := (S0Model_pRoles_iff hsig).mp hm1
      obtain ⟨u1', u2, heq2, h2⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hr, hu1, hv⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) heq1
      obtain ⟨hu1', hu2⟩ := eval_split_node_pair (by simp [vBlock_def]) heq2
      have heq : u1 = u1' := encNode_injective (hu1.symm.trans hu1'); subst heq
      rw [Atom.ground_def]; simp only [List.map_append, hr, hu2, hv]
      exact (S0Model_pRoles_iff hsig).mpr ⟨Rs, u2, v, rfl, .roles_eq_l h1 h2⟩
    · -- rolesEqR
      have hm1 := hpos_mem _ List.mem_cons_self rfl
      have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
      obtain ⟨Rs, u, v1, heq1, h1⟩ := (S0Model_pRoles_iff hsig).mp hm1
      obtain ⟨v1', v2, heq2, h2⟩ := (S0Model_pEq_iff hsig).mp hm2
      obtain ⟨hr, hu, hv1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) heq1
      obtain ⟨hv1', hv2⟩ := eval_split_node_pair (by simp [vBlock_def]) heq2
      have heq : v1 = v1' := encNode_injective (hv1.symm.trans hv1'); subst heq
      rw [Atom.ground_def]; simp only [List.map_append, hr, hu, hv2]
      exact (S0Model_pRoles_iff hsig).mpr ⟨Rs, u, v2, rfl, .roles_eq_r h1 h2⟩
  -- Part 4: satAxiomRules
  · simp only [satAxiomRules_def, List.mem_flatMap] at h4
    obtain ⟨ax, hax_mem, hax⟩ := h4
    cases ax with
    | conj lhs hd =>
      cases hd with
      | none =>
        simp only [List.mem_singleton] at hax; subst hax
        have hact := hpos_mem _ List.mem_cons_self rfl
        simp only [posLit_def, Atom.ground_def] at hact
        obtain ⟨u, hu, hact_s⟩ := (S0Model_pActive_iff hsig).mp hact
        have hlhs : ∀ c ∈ lhs, ∀ ic, T.cIdx c = some ic → SatFact T s O (.concept ic u) := by
          intro c hc ic hic
          have hmem_l : posLit (pConcept f m ic.val) (vBlock 0 N) ∈
              lhs.filterMap fun c => (T.cIdx c).map fun ic =>
                posLit (pConcept f m ic.val) (vBlock 0 N) :=
            List.mem_filterMap.mpr ⟨c, hc, by simp [hic]⟩
          have hcm := hpos_mem _ (List.mem_cons_of_mem _ hmem_l) rfl
          simp only [posLit_def, Atom.ground_def] at hcm
          obtain ⟨u', hu', hcs⟩ := (S0Model_pConcept_iff hsig ic).mp hcm
          have heq : u = u' := encNode_injective (hu.symm.trans hu'); subst heq; exact hcs
        rw [Atom.ground_def]
        exact (S0Model_pBot_iff hsig).mpr ⟨rfl, .ax_conj_bot hax_mem hact_s hlhs⟩
      | some d =>
        cases hid : T.cIdx d with
        | none => simp [hid] at hax
        | some id =>
          simp only [hid, List.mem_singleton] at hax; subst hax
          have hact := hpos_mem _ List.mem_cons_self rfl
          simp only [posLit_def, Atom.ground_def] at hact
          obtain ⟨u, hu, hact_s⟩ := (S0Model_pActive_iff hsig).mp hact
          have hlhs : ∀ c ∈ lhs, ∀ ic, T.cIdx c = some ic → SatFact T s O (.concept ic u) := by
            intro c hc ic hic
            have hmem_l : posLit (pConcept f m ic.val) (vBlock 0 N) ∈
                lhs.filterMap fun c => (T.cIdx c).map fun ic =>
                  posLit (pConcept f m ic.val) (vBlock 0 N) :=
              List.mem_filterMap.mpr ⟨c, hc, by simp [hic]⟩
            have hcm := hpos_mem _ (List.mem_cons_of_mem _ hmem_l) rfl
            simp only [posLit_def, Atom.ground_def] at hcm
            obtain ⟨u', hu', hcs⟩ := (S0Model_pConcept_iff hsig ic).mp hcm
            have heq : u = u' := encNode_injective (hu.symm.trans hu'); subst heq; exact hcs
          rw [Atom.ground_def, hu]
          exact (S0Model_pConcept_iff hsig id).mpr
            ⟨u, rfl, .ax_conj_pos hax_mem hid hact_s hlhs⟩
    | exR c r' d =>
      cases hic : T.cIdx c <;> cases hjr : T.rIdx r' <;> cases hid : T.cIdx d <;>
        simp only [hic, hjr, hid, List.not_mem_nil, List.mem_singleton] at hax
      rename_i ic jr id
      subst hax
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def] at hm
      obtain ⟨u, hu, hcu⟩ := (S0Model_pConcept_iff hsig ic).mp hm
      rw [Atom.ground_def]; simp only [List.map_append, eval_cList, eval_anonVec, hu]
      exact (S0Model_pRoles_iff hsig).mpr
        ⟨T.supClosure jr, u, .anon {id}, rfl,
         .roles_of_role (.ax_exR hax_mem hic hjr hid hcu)⟩
    | exL r' c d =>
      cases hjr : T.rIdx r' <;> cases hic : T.cIdx c <;> cases hid : T.cIdx d <;>
        simp only [hjr, hic, hid, List.not_mem_nil, List.mem_cons, or_false] at hax
      rename_i jr ic id
      rcases hax with rfl | rfl
      · have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2
        obtain ⟨u, v, heq, hrel⟩ := (S0Model_pRole_iff hsig jr).mp hm1
        obtain ⟨hu, hv⟩ := eval_split_node_pair (by simp [vBlock_def]) heq
        obtain ⟨v', hv', hcv⟩ := (S0Model_pConcept_iff hsig ic).mp hm2
        have heqv : v = v' := encNode_injective (hv.symm.trans hv'); subst heqv
        rw [Atom.ground_def, hu]
        exact (S0Model_pConcept_iff hsig id).mpr ⟨u, rfl, .ax_exL_fwd hax_mem hjr hic hid hrel hcv⟩
      · have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2
        obtain ⟨u, hu, hcu⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
        obtain ⟨Rs, u', v, heq, hrel⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hr, hu', hv⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) heq
        have hequ : u = u' := encNode_injective (hu.symm.trans hu'); subst hequ
        obtain ⟨Y, rfl, hY⟩ := eval_anonVec_eq_encNode hv
        have hmem_inv : T.invFin jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hr
        rw [Atom.ground_def]
        simp only [List.map_append, eval_anonVec, eval_list_set_const, hr, hu', hY]
        rw [encCSet_set_eq_insert]
        exact (S0Model_pRoles_iff hsig).mpr
          ⟨Rs, u, .anon (insert id Y), rfl, .ax_exL_anon hax_mem hjr hic hid hcu hrel hmem_inv⟩
    | func c r' d =>
      cases hic : T.cIdx c <;> cases hjr : T.rIdx r' <;> cases hid : T.cIdx d <;>
        simp only [hic, hjr, hid, List.not_mem_nil, List.mem_append, List.mem_cons, List.mem_map,
          or_false] at hax
      rename_i ic jr id
      rcases hax with (((rfl | rfl | rfl | rfl | rfl) | ⟨ie, _, rfl⟩) | ⟨js, _, rfl⟩) |
        ⟨ie, _, rfl⟩
      · -- ruleFuncEq
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm3 := hpos_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm5 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        have hm6 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2 hm3 hm4 hm5 hm6
        obtain ⟨y, hy, hdy⟩ := (S0Model_pConcept_iff hsig id).mp hm1
        obtain ⟨y', x, h2, hyx⟩ := (S0Model_pRole_iff hsig (T.invFin jr)).mp hm2
        obtain ⟨hy', hx⟩ := eval_split_node_pair (by simp [vBlock_def]) h2
        have hyeq : y = y' := encNode_injective (hy.symm.trans hy'); subst hyeq
        obtain ⟨x', hx', hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm3
        have hxeq : x = x' := encNode_injective (hx.symm.trans hx'); subst hxeq
        obtain ⟨x2, z, h4, hxz⟩ := (S0Model_pRole_iff hsig jr).mp hm4
        obtain ⟨hx2, hz⟩ := eval_split_node_pair (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨z', hz', hdz⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hzeq : z = z' := encNode_injective (hz.symm.trans hz'); subst hzeq
        obtain ⟨z2, hz2, hnz⟩ := (S0Model_pNamed_iff hsig).mp hm6
        have hz2eq : z = z2 := encNode_injective (hz.symm.trans hz2); subst hz2eq
        rw [Atom.ground_def]; simp only [List.map_append, hy, hz]
        exact (S0Model_pEq_iff hsig).mpr
          ⟨y, z, rfl, .ax_func_eq hax_mem hic hjr hid hdy hyx hcx hxz hdz hnz⟩
      · -- ruleMerge
        have hm1 := hpos_mem _
          (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)) rfl
        have hm2 := hpos_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm3 := hpos_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        have hm4 := hpos_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))) rfl
        have hm5 := hpos_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2 hm3 hm4 hm5
        obtain ⟨x, hx, hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
        obtain ⟨Rs, x1, y1, h2, hR⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hrr, hx1, hy1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h2
        have hx1eq : x = x1 := encNode_injective (hx.symm.trans hx1); subst hx1eq
        obtain ⟨Y, rfl, hY⟩ := eval_anonVec_eq_encNode hy1
        have hrR : jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        obtain ⟨y2, hy2, hdY⟩ := (S0Model_pConcept_iff hsig id).mp hm3
        have hy2eq : SatNode.anon Y = y2 := encNode_injective (hy1.symm.trans hy2); subst hy2eq
        obtain ⟨Ss, x2, z1, h4, hS⟩ := (S0Model_pRoles_iff hsig).mp hm4
        obtain ⟨hss, hx2, hz1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hz1
        have hrS : jr ∈ Ss := encCSet_set_eq_self_iff (by simp [vBlock_def]) hss
        obtain ⟨z2, hz2, hdZ⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hz2eq : SatNode.anon Z = z2 := encNode_injective (hz1.symm.trans hz2); subst hz2eq
        have hmaxR := eval_maxLits_S0 hsig
          (a := (vBlock N k).set jr.val (.const 1))
          (b := (vBlock (N + k + m) k).set jr.val (.const 1))
          (c := vBlock (N + 2 * k + 2 * m) k) (by simp [vBlock_def]) (by simp [vBlock_def])
          (fun l hl => hpos_mem l (List.mem_append_left _ (List.mem_append_right _ hl))
            (by simp only [maxLits_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
        have hmaxY := eval_maxLits_S0 hsig
          (a := vBlock (N + k) m) (b := vBlock (N + 2 * k + m) m)
          (c := vBlock (N + 3 * k + 2 * m) m) (by simp [vBlock_def]) (by simp [vBlock_def])
          (fun l hl => hpos_mem l (List.mem_append_right _ hl)
            (by simp only [maxLits_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
        have ht_eq : (vBlock (N + 2 * k + 2 * m) k).map (Term.eval σ) = encRSet (Rs ∪ Ss) := by
          apply List.ext_getElem (by simp [vBlock_def, encRSet_length, k])
          intro i h1 h2
          have hi : i < k := by rw [encRSet_length] at h2; exact h2
          rw [hmaxR i (by simp [vBlock_def, hi])]
          have h1e : (((vBlock N k).set jr.val (.const 1)).map (Term.eval σ)) = encRSet Rs := by
            rw [eval_list_set_const]; exact hrr
          have h2e : (((vBlock (N + k + m) k).set jr.val (.const 1)).map (Term.eval σ)) =
              encRSet Ss := by
            rw [eval_list_set_const]; exact hss
          simp only [h1e, h2e]
          exact encCSet_union_max Rs Ss ⟨i, hi⟩
        have hw_eq : (vBlock (N + 3 * k + 2 * m) m).map (Term.eval σ) = encCSet (Y ∪ Z) := by
          apply List.ext_getElem (by simp [vBlock_def, encCSet_length, m])
          intro i h1 h2
          have hi : i < m := by rw [encCSet_length] at h2; exact h2
          rw [hmaxY i (by simp [vBlock_def, hi])]
          have h1e : (vBlock (N + k) m).map (Term.eval σ) = encCSet Y := hY
          have h2e : (vBlock (N + 2 * k + m) m).map (Term.eval σ) = encCSet Z := hZ
          simp only [h1e, h2e]
          exact encCSet_union_max Y Z ⟨i, hi⟩
        rw [Atom.ground_def]; simp only [List.map_append, eval_anonVec, hx]
        rw [ht_eq, hw_eq]
        exact (S0Model_pRoles_iff hsig).mpr
          ⟨Rs ∪ Ss, x, .anon (Y ∪ Z), rfl,
           .ax_func_merge hax_mem hic hjr hid hcx hrR hR hdY hrS hS hdZ⟩
      · -- rulePullRoles
        have hm1 := hpos_mem _ (List.mem_append_left _ List.mem_cons_self) rfl
        have hm2 := hpos_mem _
          (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm3 := hpos_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm4 := hpos_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        have hm5 := hpos_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2 hm3 hm4 hm5
        obtain ⟨x, hx, hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
        obtain ⟨Rs, y, x1, h2, hR⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hrr, hy, hx1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h2
        have hx1eq : x = x1 := encNode_injective (hx.symm.trans hx1); subst hx1eq
        have hrR : T.invFin jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        obtain ⟨y1, hy1, hdy⟩ := (S0Model_pConcept_iff hsig id).mp hm3
        have hy1eq : y = y1 := encNode_injective (hy.symm.trans hy1); subst hy1eq
        obtain ⟨Ss, x2, z1, h4, hS⟩ := (S0Model_pRoles_iff hsig).mp hm4
        obtain ⟨hss, hx2, hz1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hz1
        have hrS : jr ∈ Ss := encCSet_set_eq_self_iff (by simp [vBlock_def]) hss
        obtain ⟨z2, hz2, hdZ⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hz2eq : SatNode.anon Z = z2 := encNode_injective (hz1.symm.trans hz2); subst hz2eq
        have hspInv : (((List.finRange k).map fun j =>
            if T.invFin j = jr then .const 1 else Term.var (2 * N + k + (T.invFin j).val)).map
            (Term.eval σ)) = encRSet (T.invFinset Ss) := by
          apply List.ext_getElem (by simp [encRSet_length, k])
          intro i h1 h2
          have hi : i < k := by rw [encRSet_length] at h2; exact h2
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [encRSet_invFinset_getElem hwf Ss ⟨i, hi⟩]
          have hget := congrArg (fun l => l[(T.invFin ⟨i, hi⟩).val]?) hss
          have hlt1 : (T.invFin ⟨i, hi⟩).val <
              (((vBlock (2 * N + k) k).map (Term.eval σ)).set jr.val 1).length := by
            simp only [List.length_set, List.length_map, vBlock_def, List.length_range]
            exact (T.invFin ⟨i, hi⟩).isLt
          have hlt2 : (T.invFin ⟨i, hi⟩).val < (encRSet Ss).length := by
            rw [encRSet_length]; exact (T.invFin ⟨i, hi⟩).isLt
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
          simp only [Option.some.injEq] at hget
          rw [← hget, List.getElem_set]
          by_cases heq : T.invFin ⟨i, hi⟩ = jr
          · have hveq : jr.val = (T.invFin ⟨i, hi⟩).val := congrArg Fin.val heq.symm
            simp [heq, hveq, Term.eval_eq2]
          · have hvne : jr.val ≠ (T.invFin ⟨i, hi⟩).val := fun h => heq (Fin.ext h.symm)
            simp [heq, hvne, vBlock_def, Term.eval_eq1]
        have hmaxT := eval_maxLits_S0 hsig
          (a := (vBlock (2 * N) k).set (T.invFin jr).val (.const 1))
          (b := (List.finRange k).map fun j =>
            if T.invFin j = jr then .const 1 else Term.var (2 * N + k + (T.invFin j).val))
          (c := vBlock (2 * N + k + k + m) k) (by simp [vBlock_def]) (by simp [vBlock_def])
          (fun l hl => hpos_mem l (List.mem_append_right _ hl)
            (by simp only [maxLits_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl))
        have ht_eq : (vBlock (2 * N + k + k + m) k).map (Term.eval σ) =
            encRSet (Rs ∪ T.invFinset Ss) := by
          apply List.ext_getElem (by simp [vBlock_def, encRSet_length, k])
          intro i h1 h2
          have hi : i < k := by rw [encRSet_length] at h2; exact h2
          rw [hmaxT i (by simp [vBlock_def, hi])]
          have h1e : (((vBlock (2 * N) k).set (T.invFin jr).val (.const 1)).map (Term.eval σ)) =
              encRSet Rs := by
            rw [eval_list_set_const]; exact hrr
          simp only [h1e, hspInv]
          exact encCSet_union_max Rs (T.invFinset Ss) ⟨i, hi⟩
        rw [Atom.ground_def]; simp only [List.map_append, hy, hx]
        rw [ht_eq]
        exact (S0Model_pRoles_iff hsig).mpr
          ⟨Rs ∪ T.invFinset Ss, y, x, rfl,
           .ax_func_pull_roles hax_mem hic hjr hid hcx hrR hR hdy hrS hS hdZ⟩
      · -- ruleFuncNamed
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm3 := hpos_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append] at hm1 hm2 hm3 hm4
        obtain ⟨y, hy, hdy⟩ := (S0Model_pConcept_iff hsig id).mp hm1
        obtain ⟨y', x, h2, hyx⟩ := (S0Model_pRole_iff hsig (T.invFin jr)).mp hm2
        obtain ⟨hy', hx⟩ := eval_split_node_pair (by simp [vBlock_def]) h2
        have hyeq : y = y' := encNode_injective (hy.symm.trans hy'); subst hyeq
        obtain ⟨x', hx', hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm3
        have hxeq : x = x' := encNode_injective (hx.symm.trans hx'); subst hxeq
        obtain ⟨x2, hx2, hnx⟩ := (S0Model_pNamed_iff hsig).mp hm4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        rw [Atom.ground_def, hy]
        exact (S0Model_pNamed_iff hsig).mpr
          ⟨y, rfl, .ax_func_named hax_mem hic hjr hid hdy hyx hcx hnx⟩
      · -- ruleFuncParentEq
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm3 := hpos_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm5 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        have hm6 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_list_set_const]
          at hm1 hm2 hm3 hm4 hm5 hm6
        obtain ⟨Rs, q, x, h1, hR⟩ := (S0Model_pRoles_iff hsig).mp hm1
        obtain ⟨hrr, hq, hx⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h1
        have hrR : T.invFin jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        obtain ⟨x', hx', hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm2
        have hxeq : x = x' := encNode_injective (hx.symm.trans hx'); subst hxeq
        obtain ⟨q', hq', hdq⟩ := (S0Model_pConcept_iff hsig id).mp hm3
        have hqeq : q = q' := encNode_injective (hq.symm.trans hq'); subst hqeq
        obtain ⟨x2, z, h4, hxz⟩ := (S0Model_pRole_iff hsig jr).mp hm4
        obtain ⟨hx2, hz⟩ := eval_split_node_pair (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨z', hz', hdz⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hzeq : z = z' := encNode_injective (hz.symm.trans hz'); subst hzeq
        obtain ⟨z2, hz2, hnz⟩ := (S0Model_pNamed_iff hsig).mp hm6
        have hz2eq : z = z2 := encNode_injective (hz.symm.trans hz2); subst hz2eq
        rw [Atom.ground_def]; simp only [List.map_append, hq, hz]
        exact (S0Model_pEq_iff hsig).mpr
          ⟨q, z, rfl, .ax_func_parent_eq hax_mem hic hjr hid hR hrR hcx hdq hxz hdz hnz⟩
      · -- pullConceptRules
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm3 := hpos_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm5 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2 hm3 hm4 hm5
        obtain ⟨x, hx, hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
        obtain ⟨Rs, y, x1, h2, hR⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hrr, hy, hx1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h2
        have hx1eq : x = x1 := encNode_injective (hx.symm.trans hx1); subst hx1eq
        have hrR : T.invFin jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        obtain ⟨y1, hy1, hdy⟩ := (S0Model_pConcept_iff hsig id).mp hm3
        have hy1eq : y = y1 := encNode_injective (hy.symm.trans hy1); subst hy1eq
        obtain ⟨Ss, x2, z1, h4, hS⟩ := (S0Model_pRoles_iff hsig).mp hm4
        obtain ⟨hss, hx2, hz1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hz1
        have hrS : jr ∈ Ss := encCSet_set_eq_self_iff (by simp [vBlock_def]) hss
        have heZ : ie ∈ Z := encCSet_set_eq_self_iff (by simp [vBlock_def]) hZ
        obtain ⟨z2, hz2, hdZ⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hz2eq : SatNode.anon Z = z2 := encNode_injective (hz1.symm.trans hz2); subst hz2eq
        rw [Atom.ground_def, hy]
        exact (S0Model_pConcept_iff hsig ie).mpr
          ⟨y, rfl, .ax_func_pull_concept hax_mem hic hjr hid hcx hrR hR hdy hrS hS hdZ heZ⟩
      · -- funcNamedRoleRules
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm3 := hpos_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm5 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        have hm6 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2 hm3 hm4 hm5 hm6
        obtain ⟨x, hx, hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
        obtain ⟨Rs, x1, z1, h2, hR⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hrr, hx1, hz1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h2
        have hx1eq : x = x1 := encNode_injective (hx.symm.trans hx1); subst hx1eq
        obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hz1
        have hjs : js ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        have hrR : jr ∈ Rs := by
          have hget := congrArg (fun l => l[jr.val]?) hrr
          have hlt1 : jr.val <
              ((((vBlock (2 * N) k).map (Term.eval σ)).set jr.val 1).set js.val 1).length := by
            simp only [List.length_set, List.length_map, vBlock_def,
              List.length_range]; exact jr.isLt
          have hlt2 : jr.val < (encRSet Rs).length := by
            rw [encRSet_length]; exact jr.isLt
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
          have h1 := Option.some.inj hget
          rw [List.getElem_set] at h1
          by_cases heq : js.val = jr.val
          · simp only [heq, ↓reduceIte] at h1; exact encCSet_mem_of_getElem_one h1.symm
          · simp only [heq, ↓reduceIte, List.getElem_set_self] at h1
            exact encCSet_mem_of_getElem_one h1.symm
        obtain ⟨z2, hz2, hdZ⟩ := (S0Model_pConcept_iff hsig id).mp hm3
        have hz2eq : SatNode.anon Z = z2 := encNode_injective (hz1.symm.trans hz2); subst hz2eq
        obtain ⟨x2, y, h4, hxy⟩ := (S0Model_pRole_iff hsig jr).mp hm4
        obtain ⟨hx2, hy⟩ := eval_split_node_pair (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨y1, hy1, hdy⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hy1eq : y = y1 := encNode_injective (hy.symm.trans hy1); subst hy1eq
        obtain ⟨y2, hy2, hny⟩ := (S0Model_pNamed_iff hsig).mp hm6
        have hy2eq : y = y2 := encNode_injective (hy.symm.trans hy2); subst hy2eq
        rw [Atom.ground_def]; simp only [List.map_append, hx, hy]
        exact (S0Model_pRole_iff hsig js).mpr
          ⟨x, y, rfl, .ax_func_named_role hax_mem hic hjr hid hcx hrR hR hdZ hxy hdy hny hjs⟩
      · -- funcNamedConceptRules
        have hm1 := hpos_mem _ List.mem_cons_self rfl
        have hm2 := hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm3 := hpos_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
        have hm4 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
        have hm5 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl
        have hm6 := hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))) rfl
        simp only [posLit_def, Atom.ground_def, List.map_append, eval_anonVec,
          eval_list_set_const] at hm1 hm2 hm3 hm4 hm5 hm6
        obtain ⟨x, hx, hcx⟩ := (S0Model_pConcept_iff hsig ic).mp hm1
        obtain ⟨Rs, x1, z1, h2, hR⟩ := (S0Model_pRoles_iff hsig).mp hm2
        obtain ⟨hrr, hx1, hz1⟩ := eval_split_roles (by simp [vBlock_def]) (by simp [vBlock_def]) h2
        have hx1eq : x = x1 := encNode_injective (hx.symm.trans hx1); subst hx1eq
        obtain ⟨Z, rfl, hZ⟩ := eval_anonVec_eq_encNode hz1
        have hrR : jr ∈ Rs := encCSet_set_eq_self_iff (by simp [vBlock_def]) hrr
        have heZ : ie ∈ Z := encCSet_set_eq_self_iff (by simp [vBlock_def]) hZ
        obtain ⟨z2, hz2, hdZ⟩ := (S0Model_pConcept_iff hsig id).mp hm3
        have hz2eq : SatNode.anon Z = z2 := encNode_injective (hz1.symm.trans hz2); subst hz2eq
        obtain ⟨x2, y, h4, hxy⟩ := (S0Model_pRole_iff hsig jr).mp hm4
        obtain ⟨hx2, hy⟩ := eval_split_node_pair (by simp [vBlock_def]) h4
        have hx2eq : x = x2 := encNode_injective (hx.symm.trans hx2); subst hx2eq
        obtain ⟨y1, hy1, hdy⟩ := (S0Model_pConcept_iff hsig id).mp hm5
        have hy1eq : y = y1 := encNode_injective (hy.symm.trans hy1); subst hy1eq
        obtain ⟨y2, hy2, hny⟩ := (S0Model_pNamed_iff hsig).mp hm6
        have hy2eq : y = y2 := encNode_injective (hy.symm.trans hy2); subst hy2eq
        rw [Atom.ground_def, hy]
        exact (S0Model_pConcept_iff hsig ie).mpr
          ⟨y, rfl, .ax_func_named_concept hax_mem hic hjr hid hcx hrR hR hdZ hxy hdy hny heZ⟩
    | nomR c a =>
      cases hic : T.cIdx c <;> simp only [hic, List.not_mem_nil, List.mem_singleton] at hax
      rename_i ic
      subst hax
      have hm := hpos_mem _ List.mem_cons_self rfl
      simp only [posLit_def, Atom.ground_def] at hm
      obtain ⟨u, hu, hcu⟩ := (S0Model_pConcept_iff hsig ic).mp hm
      rw [Atom.ground_def]; simp only [List.map_append, hu, eval_indVec]
      exact (S0Model_pEq_iff hsig).mpr
        ⟨u, .ind a, rfl, .eq_symm (.ax_nomR hax_mem hic hcu)⟩
    | roleSub _ _ => cases hax
    | nomL a c =>
      cases hic : T.cIdx c <;> simp only [hic, List.not_mem_nil, List.mem_singleton] at hax
      rename_i ic
      subst hax
      rw [Atom.ground_def, eval_indVec]
      exact (S0Model_pConcept_iff hsig ic).mpr ⟨.ind a, rfl, .ax_nomL hax_mem hic⟩
  -- Parts 5, 6, 7: stratum > 0, impossible since hst : strat.stratum r.head.pred = 0
  · exfalso
    simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at h5
    rcases h5 with (((((⟨_, _, (rfl | rfl | rfl) | ⟨_, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
      ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl)) <;>
      simp [strat, hornALCHOIQStrat_stratum, pRoleTr_def, pCOActive_def,
        pConceptCO_def, pRoleCO_def, pCOEq_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at hst
  · exfalso
    simp only [List.mem_flatMap] at h6
    obtain ⟨qIdx, _, hcq⟩ := h6
    simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hcq
    rcases hcq with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩
    · simp [strat, hornALCHOIQStrat_stratum, pMatch_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at hst
    · cases a with
      | top _ | bot _ | concept _ _ => cases ha
      | role r' t₁ t₂ =>
        cases hi1 : (uq.get qIdx).terms.finIdxOf? t₁ <;>
        cases hi2 : (uq.get qIdx).terms.finIdxOf? t₂ <;>
        cases hjr : T.rIdx r' <;>
          simp only [hi1, hi2, hjr, List.not_mem_nil, List.mem_cons, or_false] at ha
        rcases ha with rfl | rfl <;>
          simp [strat, hornALCHOIQStrat_stratum, pFiltEdge_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]
            at hst
    all_goals
      simp [strat, hornALCHOIQStrat_stratum, pFiltEq_def, pFiltReach_def, pFiltBad_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at hst
  · exfalso
    simp only [ansRules_def, List.mem_cons, List.mem_map] at h7
    rcases h7 with rfl | ⟨_, _, rfl⟩ <;>
      simp [strat, hornALCHOIQStrat_stratum, pAns_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at hst


end Papers.arxiv_2203_09361
