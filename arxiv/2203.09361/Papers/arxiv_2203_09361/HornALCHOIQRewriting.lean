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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingS2
public import Papers.arxiv_2203_09361.HornALCHOIQRewritingSize
public import Papers.arxiv_2203_09361.HornALCHOIQComplete
public import Papers.arxiv_2203_09361.HornALCHOIQCompleteAPI
public import Papers.arxiv_2203_09361.GenericCompilation

/-!
# Strata 3–4 Exact Characterization and Theorem 2 (Horn-ALCHOIQ Datalog¬-Rewritability)

This module proves exact least-Herbrand-model equivalence for Strata 3 and 4 of
`hornALCHOIQProg`, establishes **Theorem 2** (`hornALCHOIQ_ucq_poly_datalogNeg_rewritable`),
and combines Theorem 1 and Theorem 2 to yield exact-plan-size compilation for
Horn-$\mathcal{ALCHOIQ}$ eKABs (`hornALCHOIQ_ekab_domainRewriting`).
-/

namespace Papers.arxiv_2203_09361

public section

/-! ### Stratum-3 Exact Characterization (`S3Model` and `pFiltBad`) -/

/-- Intended Stratum-3 model of `hornALCHOIQProg`. -/
@[expose]
def S3Model (T : HornALCHOIQTBox) (uq : UCQ) (sigList : List PredSym) (s : State)
    (O : Finset ℕ) : Set GroundAtom :=
  let f := rewFreshId T sigList
  let m := T.concepts.length
  let k := T.roles.length
  { g |
    g ∈ S2Model T uq sigList s O ∨
    (∃ (qIdx : Fin uq.length),
      let cq := uq.get qIdx
      g.pred = pFiltBad f m k qIdx.val cq.terms.length ∧
      ∃ V, g.args = encMatchVec V ∧ ValidCOMatchRaw T s O cq V ∧ FiltBad T s O cq V) }

private theorem S2Model_ne_cat_ge20 {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
    {s : State} {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) {g : GroundAtom}
    (hg : g ∈ S2Model T uq sigList s O) {cat idx ar : ℕ} (hcat : 20 ≤ cat) :
    g.pred ≠ rewPred (rewFreshId T sigList) cat idx ar := by
  intro heq
  rcases hg with h1 | ⟨_, ⟨hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩⟩
  · exact S1Model_ne_cat_ge16 hsig h1 (by omega) heq
  all_goals rw [hp] at heq; have := rewPred_cat_of_eq heq; omega

theorem S3Model_S2_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym} {s : State}
    {O : Finset ℕ} {g : GroundAtom}
    (h2 : hornALCHOIQStratumFun (rewFreshId T sigList) g.pred < 3) :
    g ∈ S3Model T uq sigList s O ↔ g ∈ S2Model T uq sigList s O := by
  constructor
  · rintro (h | ⟨_, hp, _⟩)
    · exact h
    · rw [hp] at h2; simp [pFiltBad_def, hornALCHOIQStratumFun_rewPred, catStratum_def] at h2
  · exact Or.inl

theorem S3Model_pFiltBad_iff {T : HornALCHOIQTBox} {uq : UCQ} {sigList : List PredSym}
    {s : State} {O : Finset ℕ} (hsig : StateOverSig s sigList.toFinset) (qIdx : Fin uq.length)
    {args : List ℕ} :
    ⟨pFiltBad (rewFreshId T sigList) T.concepts.length T.roles.length qIdx.val
      (uq.get qIdx).terms.length, args⟩ ∈ S3Model T uq sigList s O ↔
    ∃ V, args = encMatchVec V ∧ ValidCOMatchRaw T s O (uq.get qIdx) V ∧
      FiltBad T s O (uq.get qIdx) V := by
  constructor
  · rintro (h2 | ⟨q', hp, V, ha, hraw, hbad⟩)
    · exact False.elim (S2Model_ne_cat_ge20 hsig h2 (by omega) rfl)
    · have h := rewPred_cat_of_eq hp
      have hq : q' = qIdx := Fin.ext h.2.1.symm
      subst hq; exact ⟨V, ha, hraw, hbad⟩
  · rintro ⟨V, ha, hraw, hbad⟩
    exact Or.inr ⟨qIdx, rfl, V, ha, hraw, hbad⟩

theorem evalStrata_3_eq_S3Model (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (hqSig : uq.OverTBox T) (O_dom : Finset ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    R.evalStrata strat.stratum O_dom { a | a ∈ s } 4 = S3Model T uq sigList s O := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set E := coAr m k
  have hM2 : R.evalStrata strat.stratum O_dom { a | a ∈ s } 3 = S2Model T uq sigList s O :=
    evalStrata_2_eq_S2Model T hwf uq freeVars sigList s hsig hqSig O_dom hO_sub
  apply Set.Subset.antisymm
  · change OrderHom.lfp
      (stratumStep R strat.stratum 3 O_dom (R.evalStrata strat.stratum O_dom { a | a ∈ s } 3)) ⊆
      S3Model T uq sigList s O
    rw [hM2]
    apply OrderHom.lfp_le
    intro g hg
    rcases hg with hbase | ⟨r, hr, hstr, σ, _, hholds, rfl⟩
    · exact Or.inl hbase
    have hpos_mem : ∀ l ∈ r.body, l.pos = true → l.atom.ground σ ∈ S3Model T uq sigList s O := by
      intro l hl hp; have hh := hholds l hl; simp only [Literal.holdsAt_def, hp, ↓reduceIte] at hh
      exact hh
    have hneg_mem : ∀ l ∈ r.body, l.pos = false → l.atom.ground σ ∉ S2Model T uq sigList s O := by
      intro l hl hn; have hh := hholds l hl; simp only [Literal.holdsAt_def, hn] at hh; exact hh
    have hS2 : ∀ {a : GroundAtom}, hornALCHOIQStratumFun f a.pred < 3 →
        a ∈ S3Model T uq sigList s O → a ∈ S2Model T uq sigList s O :=
      fun hlt ha => (S3Model_S2_iff hlt).mp ha
    obtain ⟨qIdx, hq⟩ := rule_stratum_two_or_three_in_cqFilt hr (Or.inr hstr)
    set cq := uq.get qIdx
    set L := cq.terms.length
    simp only [cqFiltRules_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_map] at hq
    rcases hq with ((((((((((((rfl | ⟨a, _, hax⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨i, _, rfl⟩) |
      ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, l, _, n, _, rfl⟩
    · simp [strat, hornALCHOIQStrat_stratum, pMatch_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at hstr
    · cases a with
      | top _ | bot _ | concept _ _ => simp at hax
      | role _ _ _ =>
        dsimp only at hax
        split at hax
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
          rcases hax with rfl | rfl <;>
            simp [strat, hornALCHOIQStrat_stratum, pFiltEdge_def,
              hornALCHOIQStratumFun_rewPred, catStratum_def] at hstr
        · simp at hax
    case inl.inl.inl.inl.inl.inl.inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inl.inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inl.inr |
         inl.inl.inl.inl.inr |
         inl.inl.inl.inr =>
      simp [strat, hornALCHOIQStrat_stratum, pFiltEq_def, pFiltReach_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def] at hstr
    · -- badCycle
      have hm1 := hS2 (by simp [f, posLit_def, Atom.ground_def, pFiltReach_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def]) (hpos_mem _ List.mem_cons_self rfl)
      obtain ⟨V, hV, hraw, hcyc⟩ := (S2Model_pFiltReach_iff hsig qIdx i i).mp hm1
      exact (S3Model_pFiltBad_iff hsig qIdx).mpr ⟨V, hV, hraw, Or.inl ⟨i, hcyc⟩⟩
    · -- badIncompat
      have hm1 := hS2 (by simp [f, posLit_def, Atom.ground_def, pFiltEq_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def]) (hpos_mem _ List.mem_cons_self rfl)
      have hm2 := hneg_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      obtain ⟨V, hV, hraw, heq⟩ := (S2Model_pFiltEq_iff hsig qIdx i j).mp hm1
      have ⟨_, _, hact, _⟩ := hraw
      have hs1 := eval_matchSlot_of_matchAllVars hV i
      have hs2 := eval_matchSlot_of_matchAllVars hV j
      have hnco : ¬ COEq T s O (V i) (V j) := fun hco => by
        apply hm2
        simp only [negLit_def, Atom.ground_def, List.map_append, hs1, hs2]
        exact Or.inl ((S1Model_pCOEq_iff hsig).mpr ⟨V i, V j, rfl, hact i, hact j, hco⟩)
      exact (S3Model_pFiltBad_iff hsig qIdx).mpr
        ⟨V, hV, hraw, Or.inr (Or.inl ⟨i, j, heq, hnco⟩)⟩
    · -- badDiamond
      have hm1 := hS2 (by simp [f, posLit_def, Atom.ground_def, pFiltEdge_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def]) (hpos_mem _ List.mem_cons_self rfl)
      have hm2 := hS2 (by simp [f, posLit_def, Atom.ground_def, pFiltEdge_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def])
        (hpos_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
      have hm3 := hneg_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
      have hm4 := hS2 (by simp [f, posLit_def, Atom.ground_def, pFiltReach_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def])
        (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) rfl)
      have hm5 := hS2 (by simp [f, posLit_def, Atom.ground_def, pFiltReach_def,
        hornALCHOIQStratumFun_rewPred, catStratum_def])
        (hpos_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) rfl)
      obtain ⟨V, hV, hraw, he1⟩ := (S2Model_pFiltEdge_iff hsig qIdx i j).mp hm1
      obtain ⟨V2, hV2, _, he2⟩ := (S2Model_pFiltEdge_iff hsig qIdx i l).mp hm2
      obtain ⟨V4, hV4, _, hr1⟩ := (S2Model_pFiltReach_iff hsig qIdx j n).mp hm4
      obtain ⟨V5, hV5, _, hr2⟩ := (S2Model_pFiltReach_iff hsig qIdx l n).mp hm5
      have hVeq2 : V = V2 := encMatchVec_injective (hV.symm.trans hV2); subst hVeq2
      have hVeq4 : V = V4 := encMatchVec_injective (hV.symm.trans hV4); subst hVeq4
      have hVeq5 : V = V5 := encMatchVec_injective (hV.symm.trans hV5); subst hVeq5
      have hneq : ¬ FiltEqual T s O cq V j l := fun hjl =>
        hm3 ((S2Model_pFiltEq_iff hsig qIdx j l).mpr ⟨V, hV, hraw, hjl⟩)
      exact (S3Model_pFiltBad_iff hsig qIdx).mpr
        ⟨V, hV, hraw, Or.inr (Or.inr ⟨i, j, l, n, he1, he2, hneq, hr1, hr2⟩)⟩
  · let fire3 := @fire_rule_mem R strat O_dom { a | a ∈ s } 3
    have hM2_sub : S2Model T uq sigList s O ⊆ R.evalStrata strat.stratum O_dom { a | a ∈ s } 4 := by
      rw [← hM2]; exact evalStrata_mono_step R strat.stratum O_dom { a | a ∈ s } 3
    have h0O : 0 ∈ O_dom := hO_sub (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
    have h1O : 1 ∈ O_dom := hO_sub (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
    have h2O : 2 ∈ O_dom := hO_sub (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
    have hsO : s.adom ⊆ O := Finset.subset_union_left
    have hTO : T.nominals ⊆ O := fun x hx => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hmem_cq : ∀ (qIdx : Fin uq.length) r,
        r ∈ cqFiltRules T f qIdx.val (uq.get qIdx) → r ∈ R := by
      intro qIdx r hr
      simp only [R, hornALCHOIQProg_def, List.mem_append]
      left; right; exact List.mem_flatMap.mpr ⟨qIdx, List.mem_finRange qIdx, hr⟩
    intro g hg
    rcases hg with h2 | ⟨qIdx, hp, V, ha, hraw, hbad⟩
    · exact hM2_sub h2
    · cases g; dsimp only at hp ha; subst hp ha
      let cq := uq.get qIdx
      let L := cq.terms.length
      have ⟨_, _, hact, _⟩ := hraw
      let σ := setBlock 0 (encMatchVec V) (fun _ => 0)
      have hσm : ∀ x, σ x ∈ O_dom :=
        setBlock_mem (encMatchVec_mem_dom hsO hTO hO_sub h0O h1O h2O hact) (fun _ => h0O)
      have hev_all : (matchAllVars E L).map (Term.eval σ) = encMatchVec V :=
        eval_vBlock_setBlock (encMatchVec_length V)
      have hev_slot : ∀ idx : Fin L, (matchSlot E idx.val).map (Term.eval σ) = encCOElem (V idx) :=
        eval_matchSlot_of_matchAllVars hev_all
      rcases hbad with ⟨i, hcyc⟩ | ⟨i, j, heq, hnco⟩ | ⟨i, j, l, n, he1, he2, hneq, hr1, hr2⟩
      · have hrmem : ⟨⟨pFiltBad f m k qIdx.val L, matchAllVars E L⟩,
            [posLit (pFiltReach f m k qIdx.val i.val i.val L) (matchAllVars E L)]⟩ ∈
            cqFiltRules T f qIdx.val cq := by
          simp only [cqFiltRules_def, List.mem_append]
          left; left; right; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        have hfire := fire3 (σ := σ) (hmem_cq qIdx _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltBad_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
            intro lt hlt; simp only [List.mem_singleton] at hlt; subst hlt
            exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_all]
              exact hM2_sub ((S2Model_pFiltReach_iff hsig qIdx i i).mpr ⟨V, rfl, hraw, hcyc⟩),
              fun h => by cases h⟩)
        simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
      · have hrmem : ⟨⟨pFiltBad f m k qIdx.val L, matchAllVars E L⟩,
            [posLit (pFiltEq f m k qIdx.val i.val j.val L) (matchAllVars E L),
             negLit (pCOEq f m k) (matchSlot E i.val ++ matchSlot E j.val)]⟩ ∈
            cqFiltRules T f qIdx.val cq := by
          simp only [cqFiltRules_def, List.mem_append]
          left; right
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
        have hfire := fire3 (σ := σ) (hmem_cq qIdx _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltBad_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
            intro lt hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl
            · exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, hev_all]
                exact hM2_sub ((S2Model_pFiltEq_iff hsig qIdx i j).mpr ⟨V, rfl, hraw, heq⟩),
                fun h => by cases h⟩
            · refine ⟨(fun h => by cases h), fun _ => ?_⟩
              simp only [negLit_def, Atom.instantiate_def, List.map_append, hev_slot]
              rw [hM2]; intro hm
              have hm1 := (S2Model_S1_iff (by simp [f, pCOEq_def,
                hornALCHOIQStratumFun_rewPred, catStratum_def])).mp hm
              obtain ⟨x, y, hxy, _, _, hco⟩ := (S1Model_pCOEq_iff hsig).mp hm1
              have hsp := List.append_inj hxy (by simp [encCOElem_length])
              rw [← encCOElem_injective hsp.1, ← encCOElem_injective hsp.2] at hco
              exact hnco hco)
        simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire
      · have hrmem : ⟨⟨pFiltBad f m k qIdx.val L, matchAllVars E L⟩,
            [posLit (pFiltEdge f m k qIdx.val i.val j.val L) (matchAllVars E L),
             posLit (pFiltEdge f m k qIdx.val i.val l.val L) (matchAllVars E L),
             negLit (pFiltEq f m k qIdx.val j.val l.val L) (matchAllVars E L),
             posLit (pFiltReach f m k qIdx.val j.val n.val L) (matchAllVars E L),
             posLit (pFiltReach f m k qIdx.val l.val n.val L) (matchAllVars E L)]⟩ ∈
            cqFiltRules T f qIdx.val cq := by
          simp only [cqFiltRules_def, List.mem_append]
          right
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
              List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
                List.mem_map.mpr ⟨n, List.mem_finRange n, rfl⟩⟩⟩⟩
        have hfire := fire3 (σ := σ) (hmem_cq qIdx _ hrmem)
          (by simp [strat, hornALCHOIQStrat_stratum, f, pFiltBad_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def]) hσm (by
            intro lt hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, hev_all]
                exact hM2_sub ((S2Model_pFiltEdge_iff hsig qIdx i j).mpr ⟨V, rfl, hraw, he1⟩),
                fun h => by cases h⟩
            · exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, hev_all]
                exact hM2_sub ((S2Model_pFiltEdge_iff hsig qIdx i l).mpr ⟨V, rfl, hraw, he2⟩),
                fun h => by cases h⟩
            · refine ⟨(fun h => by cases h), fun _ => ?_⟩
              simp only [negLit_def, Atom.instantiate_def, hev_all]
              rw [hM2]; intro hm
              obtain ⟨V', hV', _, hjl⟩ := (S2Model_pFiltEq_iff hsig qIdx j l).mp hm
              have hVeq : V = V' := encMatchVec_injective hV'; subst hVeq
              exact hneq hjl
            · exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, hev_all]
                exact hM2_sub ((S2Model_pFiltReach_iff hsig qIdx j n).mpr ⟨V, rfl, hraw, hr1⟩),
                fun h => by cases h⟩
            · exact ⟨fun _ => by
                simp only [posLit_def, Atom.instantiate_def, hev_all]
                exact hM2_sub ((S2Model_pFiltReach_iff hsig qIdx l n).mpr ⟨V, rfl, hraw, hr2⟩),
                fun h => by cases h⟩)
        simp only [Atom.instantiate_def, hev_all] at hfire; exact hfire

/-! ### Stratum-4 Answer Equivalence (`pAns ↔ UCQMatchCO`) -/

/-- Exact equivalence between Stratum 4 (`pAns`) of `hornALCHOIQProg` and `UCQMatchCO`. -/
theorem evalStrata_4_pAns_iff (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym) (s : State)
    (hsig : StateOverSig s sigList.toFinset) (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars)
    (O_dom : Finset ℕ) (θ : ℕ → ℕ)
    (hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom)
    (hθ : ∀ v ∈ freeVars, θ v ∈ s.adom) :
    let R := hornALCHOIQProg T uq freeVars sigList
    let strat := hornALCHOIQStrat T uq freeVars sigList
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    ⟨pAns (rewFreshId T sigList) freeVars.length, freeVars.map θ⟩ ∈ R.model strat O_dom s ↔
    UCQMatchCO T s O θ uq := by
  intro R strat O
  set f := rewFreshId T sigList
  set m := T.concepts.length
  set k := T.roles.length
  set E := coAr m k
  have hM3 : R.evalStrata strat.stratum O_dom { a | a ∈ s } 4 = S3Model T uq sigList s O :=
    evalStrata_3_eq_S3Model T hwf uq freeVars sigList s hsig hqSig O_dom hO_sub
  have hmod_eq : R.model strat O_dom s = R.evalStrata strat.stratum O_dom { a | a ∈ s } 5 := rfl
  rw [hmod_eq]
  constructor
  · intro hm
    let S4 : Set GroundAtom :=
      { g | g ∈ S3Model T uq sigList s O ∨
            (g.pred = pAns f freeVars.length ∧
             ∃ θ' : ℕ → ℕ, g.args = freeVars.map θ' ∧ UCQMatchCO T s O θ' uq) }
    have hsub4 : R.evalStrata strat.stratum O_dom { a | a ∈ s } 5 ⊆ S4 := by
      change OrderHom.lfp
        (stratumStep R strat.stratum 4 O_dom (R.evalStrata strat.stratum O_dom { a | a ∈ s } 4)) ⊆
        S4
      rw [hM3]
      apply OrderHom.lfp_le
      intro g hg
      rcases hg with hbase | ⟨r, hr, hstr, σ, _, hholds, rfl⟩
      · exact Or.inl hbase
      have hpos_mem : ∀ l ∈ r.body, l.pos = true → l.atom.ground σ ∈ S4 := by
        intro l hl hp; have hh := hholds l hl; simp only [Literal.holdsAt_def, hp, ↓reduceIte] at hh
        exact hh
      have hneg_mem : ∀ l ∈ r.body, l.pos = false → l.atom.ground σ ∉ S3Model T uq sigList s O := by
        intro l hl hn; have hh := hholds l hl; simp only [Literal.holdsAt_def, hn] at hh; exact hh
      have hS3 : ∀ {a : GroundAtom}, hornALCHOIQStratumFun f a.pred < 4 →
          a ∈ S4 → a ∈ S3Model T uq sigList s O := by
        rintro a hlt (h3 | ⟨hp, _⟩)
        · exact h3
        · rw [hp] at hlt; simp [pAns_def, hornALCHOIQStratumFun_rewPred, catStratum_def] at hlt
      have hans := rule_stratum4_in_ans hr hstr
      simp only [ansRules_def, List.mem_cons, List.mem_map] at hans
      rcases hans with rfl | ⟨qIdx, _, rfl⟩
      · -- botAnsRule
        have hm1 := hS3 (by simp [f, posLit_def, Atom.ground_def, pBot_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) (hpos_mem _ List.mem_cons_self rfl)
        have hm2 := (S3Model_S2_iff (by simp [posLit_def, Atom.ground_def, pBot_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])).mp hm1
        have hm0 := (S1Model_S0_iff (by simp [posLit_def, Atom.ground_def, pBot_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])).mp
          ((S2Model_S1_iff (by simp [posLit_def, Atom.ground_def, pBot_def,
            hornALCHOIQStratumFun_rewPred, catStratum_def])).mp hm2)
        have hbot := ((S0Model_pBot_iff hsig).mp hm0).2
        exact Or.inr ⟨rfl, σ, by simp [Atom.ground_def, Term.eval_eq1], Or.inl hbot⟩
      · -- cqAnsRules
        let cq := uq.get qIdx
        let L := cq.terms.length
        have hm1 := hS3 (by simp [f, posLit_def, Atom.ground_def, pMatch_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def]) (hpos_mem _ List.mem_cons_self rfl)
        have hm2 := hneg_mem _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        have hm1' := (S3Model_S2_iff (by simp [posLit_def, Atom.ground_def, pMatch_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])).mp hm1
        obtain ⟨V, hV, _, _, hact, hatoms⟩ := (S2Model_pMatch_iff hsig qIdx).mp hm1'
        let θ' : ℕ → ℕ := fun v => σ (L * E + v)
        have hfree' : ∀ idx : Fin L, match cq.terms.get idx with
            | .const c => V idx = .named (.ind c)
            | .var v => v ∉ cq.exVars → V idx = .named (.ind (θ' v)) := by
          intro idx
          have hslot := eval_cqMatchTuple_slot cq m k (L * E) σ idx
          simp only [posLit_def] at hV
          dsimp only [cq, L, E, m, k] at hslot
          rw [hV, encMatchVec_slot V idx] at hslot
          dsimp only [cqMatchSlot_def] at hslot
          cases hgi : cq.terms.get idx with
          | const c =>
            dsimp only [cq] at hgi
            rw [hgi, eval_coNamedVec_indVec] at hslot
            exact encCOElem_injective hslot
          | var v =>
            intro hnex
            dsimp only [cq] at hgi hnex
            rw [hgi] at hslot
            simp only [hnex, not_false_eq_true, ↓reduceIte, eval_coNamedVec_indVec,
              Term.eval_eq1] at hslot
            exact encCOElem_injective hslot
        have hnbad : ¬ FiltBad T s O cq V := fun hbad =>
          hm2 ((S3Model_pFiltBad_iff hsig qIdx).mpr ⟨V, hV, ⟨θ', hfree', hact, hatoms⟩, hbad⟩)
        have hucq' : UCQMatchCO T s O θ' uq := by
          by_cases hbot : SatFact T s O .bot
          · exact Or.inl hbot
          · refine Or.inr ⟨cq, List.get_mem uq qIdx, V, ⟨hfree', hact, fun a ha => ?_⟩, hnbad⟩
            have hsa := hatoms a ha
            cases a with
            | top _ => trivial
            | bot _ => exact hbot hsa
            | concept _ _ => exact hsa
            | role _ _ _ => exact hsa
        exact Or.inr ⟨rfl, θ', by simp [Atom.ground_def, Term.eval_eq1, θ', L, cq, E, m, k], hucq'⟩
    rcases hsub4 hm with h3 | ⟨_, θ', hmap, hucq'⟩
    · exfalso
      rcases h3 with h2 | ⟨_, hp, _⟩
      · exact S2Model_ne_cat_ge20 hsig h2 (by omega) rfl
      · have := rewPred_cat_of_eq hp; omega
    · rcases hucq' with hbot | ⟨cq, hcq, V, ⟨hfree', hact, hatoms⟩, hnbad⟩
      · exact Or.inl hbot
      · refine Or.inr ⟨cq, hcq, V, ⟨fun idx => ?_, hact, hatoms⟩, hnbad⟩
        have hfi := hfree' idx
        cases hgi : cq.terms.get idx with
        | const c => rw [hgi] at hfi; exact hfi
        | var v =>
          intro hnex
          rw [hgi] at hfi
          have hv_mem : v ∈ freeVars := hqFree cq hcq v (hgi ▸ List.get_mem cq.terms idx) hnex
          have hθeq : θ v = θ' v := (List.map_eq_map_iff.mp hmap) v hv_mem
          rw [hθeq]; exact hfi hnex
  · intro hucq
    let fire4 := @fire_rule_mem R strat O_dom { a | a ∈ s } 4
    have hM3_sub : S3Model T uq sigList s O ⊆ R.evalStrata strat.stratum O_dom { a | a ∈ s } 5 := by
      rw [← hM3]; exact evalStrata_mono_step R strat.stratum O_dom { a | a ∈ s } 4
    have h0O : 0 ∈ O_dom := hO_sub (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
    have h1O : 1 ∈ O_dom := hO_sub (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
    have h2O : 2 ∈ O_dom := hO_sub (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))))
    have hsO : s.adom ⊆ O := Finset.subset_union_left
    have hTO : T.nominals ⊆ O := fun x hx => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hmem_ans : ∀ r ∈ ansRules T uq freeVars f, r ∈ R := by
      intro r hr; simp only [R, hornALCHOIQProg_def, List.mem_append]; right; exact hr
    rcases hucq with hbot | ⟨cq, hcq, V, ⟨hfree, hact, hatoms⟩, hnbad⟩
    · -- Fire botAnsRule
      classical
      let σ : ℕ → ℕ := fun v => if v ∈ freeVars then θ v else 0
      have hσm : ∀ v, σ v ∈ O_dom := by
        intro v; dsimp only [σ]; split_ifs with hv
        · exact hO_sub (hsO (hθ v hv))
        · exact h0O
      have hrmem : ⟨⟨pAns f freeVars.length, freeVars.map Term.var⟩,
          posLit (pBot f) [] ::
          freeVars.map fun v => posLit (pNamed f m) (indVec (.var v) m)⟩ ∈
          ansRules T uq freeVars f := by
        simp [ansRules_def, m]
      have hfire := fire4 (σ := σ) (hmem_ans _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pAns_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl; simp only [List.mem_cons, List.mem_map] at hl
          rcases hl with rfl | ⟨v, hv, rfl⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, List.map_nil]
              exact hM3_sub (Or.inl (Or.inl (Or.inl ((S0Model_pBot_iff hsig).mpr ⟨rfl, hbot⟩)))),
              fun h => by cases h⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, indVec_def, List.map_append,
                List.map_cons,
                List.map_nil, List.map_replicate, Term.eval_eq1, Term.eval_eq2, σ, hv, ↓reduceIte]
              exact hM3_sub (Or.inl (Or.inl (Or.inl ((S0Model_pNamed_iff hsig).mpr
                ⟨.ind (θ v), rfl, .named_ind (hsO (hθ v hv))⟩)))),
              fun h => by cases h⟩)
      have hmap : (freeVars.map Term.var).map (Term.eval σ) = freeVars.map θ := by
        rw [List.map_map]; apply List.map_congr_left
        intro v hv; simp [Term.eval_eq1, σ, hv]
      simpa [Atom.instantiate_def, hmap] using hfire
    · -- Fire cqAnsRules for qIdx with uq.get qIdx = cq
      obtain ⟨qIdx, hqeq⟩ := List.mem_iff_get.mp hcq
      subst hqeq
      let cq := uq.get qIdx
      let L := cq.terms.length
      classical
      let σ_hi : ℕ → ℕ := fun x =>
        if x - L * E ∈ freeVars then θ (x - L * E) else 0
      let σ : ℕ → ℕ := setBlock 0 (encMatchVec V) σ_hi
      have hσ_hi : ∀ x, σ_hi x ∈ O_dom := by
        intro x; dsimp only [σ_hi]; split_ifs with hv
        · exact hO_sub (hsO (hθ _ hv))
        · exact h0O
      have hσm : ∀ x, σ x ∈ O_dom :=
        setBlock_mem (encMatchVec_mem_dom hsO hTO hO_sub h0O h1O h2O hact) hσ_hi
      have hσ_fv : ∀ v ∈ freeVars, σ (L * E + v) = θ v := by
        intro v hv
        have hge : ¬ (L * E + v < (encMatchVec V).length) := by
          rw [encMatchVec_length]; dsimp only [L, cq, E, m, k]; omega
        simp [σ, setBlock_def, hge, σ_hi, hv]
      have hev_all : (matchAllVars E L).map (Term.eval σ) = encMatchVec V :=
        eval_vBlock_setBlock (encMatchVec_length V)
      have hev_slot : ∀ i : Fin L,
          (cqMatchSlot cq m k (L * E) i).map (Term.eval σ) = encCOElem (V i) := by
        intro i; dsimp only [cqMatchSlot_def]
        have hfi := hfree i
        cases hgi : cq.terms.get i with
        | const c => rw [hgi] at hfi; rw [hfi, eval_coNamedVec_indVec]; rfl
        | var v =>
          rw [hgi] at hfi
          dsimp only
          by_cases hnex : v ∉ cq.exVars
          · simp only [hnex, not_false_eq_true, ↓reduceIte]
            have hv_mem : v ∈ freeVars := hqFree cq (List.get_mem uq qIdx) v
              (hgi ▸ List.get_mem cq.terms i) hnex
            rw [hfi hnex, eval_coNamedVec_indVec]
            simp [Term.eval_eq1, hσ_fv v hv_mem]
          · simp only [hnex, ↓reduceIte]; exact eval_matchSlot_of_matchAllVars hev_all i
      have hev_tup : (cqMatchTuple cq m k (L * E)).map (Term.eval σ) = encMatchVec V := by
        dsimp only [cqMatchTuple_def, encMatchVec_def]
        rw [List.map_flatMap]
        exact List.flatMap_congr (fun i _ => hev_slot i)
      have hraw : ValidCOMatchRaw T s O cq V :=
        ⟨θ, hfree, hact, fun a ha => by
          have hsa := hatoms a ha
          cases a with
          | top _ => trivial
          | bot _ => exact False.elim hsa
          | concept _ _ => exact hsa
          | role _ _ _ => exact hsa⟩
      have hrmem : ⟨⟨pAns f freeVars.length, freeVars.map fun v => Term.var (L * E + v)⟩,
          [posLit (pMatch f m k qIdx.val L) (cqMatchTuple cq m k (L * E)),
           negLit (pFiltBad f m k qIdx.val L) (cqMatchTuple cq m k (L * E))] ++
          freeVars.map fun v => posLit (pNamed f m) (indVec (.var (L * E + v)) m)⟩ ∈
          ansRules T uq freeVars f := by
        simp only [ansRules_def, List.mem_cons, List.mem_map]
        right; exact ⟨qIdx, List.mem_finRange qIdx, rfl⟩
      have hfire := fire4 (σ := σ) (hmem_ans _ hrmem)
        (by simp [strat, hornALCHOIQStrat_stratum, f, pAns_def,
          hornALCHOIQStratumFun_rewPred, catStratum_def])
        hσm (by
          intro l hl
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hl
          rcases hl with (rfl | rfl) | ⟨v, hv, rfl⟩
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, hev_tup]
              exact hM3_sub (Or.inl ((S2Model_pMatch_iff hsig qIdx).mpr ⟨V, rfl, hraw⟩)),
              fun h => by cases h⟩
          · refine ⟨(fun h => by cases h), fun _ => ?_⟩
            simp only [negLit_def, Atom.instantiate_def, hev_tup]
            rw [hM3]; intro hbadm
            obtain ⟨V', hV', _, hbad⟩ := (S3Model_pFiltBad_iff hsig qIdx).mp hbadm
            have hVeq : V = V' := encMatchVec_injective hV'; subst hVeq
            exact hnbad hbad
          · exact ⟨fun _ => by
              simp only [posLit_def, Atom.instantiate_def, indVec_def, List.map_append,
                List.map_cons,
                List.map_nil, List.map_replicate, Term.eval_eq1, Term.eval_eq2, hσ_fv v hv]
              exact hM3_sub (Or.inl (Or.inl (Or.inl ((S0Model_pNamed_iff hsig).mpr
                ⟨.ind (θ v), rfl, .named_ind (hsO (hθ v hv))⟩)))),
              fun h => by cases h⟩)
      have hmap : (freeVars.map fun v => Term.var (L * E + v)).map (Term.eval σ) =
          freeVars.map θ := by
        rw [List.map_map]; apply List.map_congr_left
        intro v hv; simp [Term.eval_eq1, hσ_fv v hv]
      simpa [Atom.instantiate_def, hmap] using hfire

/-! ### Theorem 2: Polynomial-Size Datalog¬-Rewriting for Horn-ALCHOIQ UCQs -/

/-- Explicit polynomial-size stratified Datalog¬ rewriting for a normal-form
Horn-$\mathcal{ALCHOIQ}$ TBox `T` and UCQ `uq` (`thm:alchoiq-rewriting`). -/
noncomputable def hornALCHOIQRewriting (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    DatalogNegRewriting sigList.toFinset T.toTBox uq freeVars where
  prog := hornALCHOIQProg T uq freeVars sigList
  strat := hornALCHOIQStrat T uq freeVars sigList
  safe := hornALCHOIQProg_isSafe T uq freeVars sigList
  ansPred := pAns (rewFreshId T sigList) freeVars.length
  arity_eq := rfl
  disj := hornALCHOIQProg_disj T uq freeVars sigList
  correct := by
    intro s O_dom θ hsig hsO hconsts hθ
    have hO_sub : s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts) ⊆ O_dom :=
      Finset.union_subset hsO
        ((hornALCHOIQProg_consts_superset T uq freeVars sigList).trans hconsts)
    let O := s.adom ∪ (({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts)
    have hneO : O.Nonempty := ⟨0, Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))⟩
    have hTO : T.nominals ⊆ O := fun x hx => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hqO : uq.consts ⊆ O := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
    have hθO : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → θ v ∈ O :=
      fun cq hcq v hv hnex => Finset.mem_union_left _ (hθ v (hqFree cq hcq v hv hnex))
    rw [entailsUCQ_iff_ucqMatchCO T hwf s O θ uq hneO Finset.subset_union_left hTO hqO hqSig hθO]
    exact (evalStrata_4_pAns_iff T hwf uq freeVars sigList s hsig hqSig hqFree O_dom θ
      hO_sub hθ).symm

/-- **Theorem 2** (`thm:alchoiq-rewriting`, `compilation.tex:216-220`, `appendix.tex:54-288`):
Every normal-form Horn-$\mathcal{ALCHOIQ}$ TBox `T` and UCQ `uq` over `T` admit a stratified
Datalog¬-rewriting of size polynomial in `|T| + |uq| + |freeVars| + |sigList|`
(explicitly bounded by `5000 * S ^ 7`). -/
theorem hornALCHOIQ_ucq_poly_datalogNeg_rewritable (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (uq : UCQ) (freeVars : List ℕ) (sigList : List PredSym)
    (hqSig : uq.OverTBox T)
    (hqFree : ∀ cq ∈ uq, ∀ v, Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ freeVars) :
    ∃ rw : DatalogNegRewriting sigList.toFinset T.toTBox uq freeVars,
      rw.prog.size ≤ 5000 * (T.size + uq.size + freeVars.length + sigListSize sigList) ^ 7 :=
  ⟨hornALCHOIQRewriting T hwf uq freeVars sigList hqSig hqFree,
   hornALCHOIQProg_size_poly T uq freeVars sigList⟩

/-- Combining **Theorem 1** and **Theorem 2**: every well-formed Horn-$\mathcal{ALCHOIQ}$ eKAB
domain `Δ` admits a polynomial-size `DomainRewriting Δ`, hence lies in `RewritableEKABDomains`
and is compiled by `genericCompilationScheme` preserving plan size exactly. -/
noncomputable def hornALCHOIQ_ekab_domainRewriting (Δ : EKABDomain) (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (hT : Δ.tbox = T.toTBox)
    (hucq_sig : ∀ p ∈ Δ.allUCQs, p.1.OverTBox T)
    (hucq_free : ∀ p ∈ Δ.allUCQs, ∀ cq ∈ p.1, ∀ v,
      Term.var v ∈ cq.terms → v ∉ cq.exVars → v ∈ p.2) :
    DomainRewriting Δ where
  rwBot := hT ▸ hornALCHOIQRewriting T hwf botUCQ [] Δ.rewPreds
    (fun cq hcq a ha => by
      simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
      simp only [List.mem_singleton] at ha; subst ha; trivial)
    (fun cq hcq v hv hnex => by
      simp only [botUCQ_def, List.mem_singleton] at hcq; subst hcq
      simp only [CQ.terms_def, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_dedup,
        List.mem_singleton, Term.var.injEq] at hv
      exact absurd (by simp [hv]) hnex)
  rwUCQ := fun p hp =>
    hT ▸ hornALCHOIQRewriting T hwf p.1 p.2 Δ.rewPreds (hucq_sig p hp) (hucq_free p hp)

end

end Papers.arxiv_2203_09361
