module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.GreedyConstructionState

/-!
# Global Invariant Preservation for the Non-Greedy Computable Forest Construction

This module proves that the primitive-recursive staged state machine `gcRun` from
`GreedyConstructionState` preserves the global graph-structural and slice invariants `GCStateInv`
at every stage under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Invariant Preservation for `gcAddJoinedVertex` and `gcAddJoinedVertices` -/

private lemma gcAddJoinedVertex_core_inv {Δ : ℕ} {st : GCState} {owner : ℕ → ℕ}
    {t : ℕ} {gs rest : List ℕ}
    (hinv : GCStateCoreInv Δ st owner)
    (hgs_len : gs.length ≤ Δ)
    (hgs_lt : ∀ g ∈ gs, g < st.eFirst.length)
    (hgs_virt : ∀ g ∈ gs, gcIsVirtual st g = true)
    (hgs_own : ∀ g (hg : g ∈ gs), owner (st.eFirst[g]'(hgs_lt g hg)) = t)
    (hrest_lt : ∀ r ∈ rest, r < st.vEdges.length)
    (hpw : (gs.map (fun g ↦ if hg : g < st.eFirst.length then st.eFirst[g]'hg else 0) ++
      rest).Pairwise (fun a b ↦ ¬ (gcSimpleGraph st).Reachable a b)) :
    let st' := gcAddJoinedVertex Δ st gs
    let owner' : ℕ → ℕ := fun v ↦ if v < st.vEdges.length then owner v else t
    GCStateCoreInv Δ st' owner' ∧
    (st.vEdges.length :: rest).Pairwise (fun a b ↦ ¬ (gcSimpleGraph st').Reachable a b) ∧
    (∀ x y, x < st.vEdges.length → y < st.vEdges.length → owner x ≠ t →
      ((gcSimpleGraph st').Reachable x y ↔ (gcSimpleGraph st).Reachable x y)) := by
  intro st' owner'
  set v0 := st.vEdges.length
  set e0 := st.eFirst.length
  set m := Δ - gs.length
  have hst'_eq : st' =
      { vEdges := st.vEdges ++ [gs ++ (List.range m).map (e0 + ·)]
        eFirst := st.eFirst ++ (List.range m).map fun _ ↦ v0
        eSecond := (gs.map fun g ↦ (g, v0)) ++ st.eSecond
        slices := st.slices } := gcAddJoinedVertex_def Δ st gs
  have hv0_ne : ∀ r ∈ gs.map (fun g ↦ if hg : g < e0 then st.eFirst[g]'hg else 0) ++ rest,
      ¬ (gcSimpleGraph st).Reachable v0 r := by
    intro r hr
    refine gcSimpleGraph_not_reachable_of_ge hinv le_rfl fun heq ↦ ?_
    rw [List.mem_append, List.mem_map] at hr
    rcases hr with ⟨g, hg, rfl⟩ | hr_rest
    · have hglt := hgs_lt g hg
      rw [dite_eq_left hglt] at heq
      have := hinv.eFirst_lt g hglt; omega
    · have := hrest_lt r hr_rest; omega
  have hpw_v0 : (v0 :: gs.map (fun g ↦ if hg : g < e0 then st.eFirst[g]'hg else 0) ++
      rest).Pairwise (fun a b ↦ ¬ (gcSimpleGraph st).Reachable a b) := by
    rw [List.cons_append, List.pairwise_cons]; exact ⟨hv0_ne, hpw⟩
  have hgraph_eq := gcAddJoinedVertex_graph_eq (Δ := Δ) hgs_lt (fun p hp ↦ (hinv.eSecond_lt p hp).1)
  have hfold := foldl_addEdge_acyclic_and_disj hinv.acyclic hgs_lt hpw_v0
  have hgs_first_nodup :
      (gs.map (fun g ↦ if hg : g < e0 then st.eFirst[g]'hg else 0)).Nodup :=
    (List.pairwise_append.mp hpw).1.imp fun hnr hab ↦ hnr (by rw [hab])
  have hgs_nodup : gs.Nodup := List.Nodup.of_map _ hgs_first_nodup
  have heSecond_lt' : ∀ p ∈ st'.eSecond, p.1 < st'.eFirst.length ∧ p.2 < st'.vEdges.length := by
    intro p hp
    simp only [hst'_eq, List.mem_append, List.mem_map, List.length_append, List.length_singleton,
      List.length_map, List.length_range] at hp ⊢
    rcases hp with ⟨g, hg, rfl⟩ | hp_old
    · exact ⟨by have := hgs_lt g hg; omega, by omega⟩
    · have := hinv.eSecond_lt p hp_old; exact ⟨by omega, by omega⟩
  have hreach_other : ∀ x y, x < v0 → y < v0 → owner x ≠ t →
      ((gcSimpleGraph st').Reachable x y ↔ (gcSimpleGraph st).Reachable x y) := by
    intro x y hx hy hox
    have hle : gcSimpleGraph st ≤ gcSimpleGraph st' := by
      intro a b hab
      rcases (gcSimpleGraph_adj_iff st).mp hab with ⟨hne, e, he, h⟩
      have he' : e < st'.eFirst.length := by
        simp only [hst'_eq, List.length_append, List.length_map, List.length_range]; omega
      have hfe : st'.eFirst[e]'he' = st.eFirst[e]'he := by
        simp only [hst'_eq, List.getElem_append_left he]
      refine (gcSimpleGraph_adj_iff st').mpr ⟨hne, e, he', ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hfe.trans h1, by simp [hst'_eq, h2]⟩
      · exact Or.inr ⟨hfe.trans h1, by simp [hst'_eq, h2]⟩
    refine ⟨?_, fun ⟨w⟩ ↦ ⟨w.map (SimpleGraph.Hom.ofLE hle)⟩⟩
    rintro ⟨w⟩
    have hlift : ∀ {a b : ℕ} (p : (gcSimpleGraph st').Walk a b),
        a < v0 → owner a ≠ t → (gcSimpleGraph st).Reachable a b := by
      intro a b p
      induction p with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a c d hac _ ih =>
        intro ha hoa
        have hst_adj : (gcSimpleGraph st).Adj a c := by
          rcases (gcSimpleGraph_adj_iff st').mp hac with ⟨hne, e, he, ⟨hef, hs⟩ | ⟨hef, hs⟩⟩
          · simp only [hst'_eq, List.mem_append, List.mem_map] at hs
            rcases hs with ⟨g, hg, hpair⟩ | hs_old
            · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              have hglt := hgs_lt g hg
              have hfe : st.eFirst[g]'hglt = a := by
                simpa [hst'_eq, List.getElem_append_left hglt] using hef
              exact False.elim (hoa (hfe ▸ hgs_own g hg))
            · have he_old := (hinv.eSecond_lt (e, c) hs_old).1
              have hfe : st.eFirst[e]'he_old = a := by
                simpa [hst'_eq, List.getElem_append_left he_old] using hef
              exact (gcSimpleGraph_adj_iff st).mpr ⟨hne, e, he_old, Or.inl ⟨hfe, hs_old⟩⟩
          · simp only [hst'_eq, List.mem_append, List.mem_map] at hs
            rcases hs with ⟨g, hg, hpair⟩ | hs_old
            · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; omega
            · have he_old := (hinv.eSecond_lt (e, a) hs_old).1
              have hfe : st.eFirst[e]'he_old = c := by
                simpa [hst'_eq, List.getElem_append_left he_old] using hef
              exact (gcSimpleGraph_adj_iff st).mpr ⟨hne, e, he_old, Or.inr ⟨hfe, hs_old⟩⟩
        have hc := gcSimpleGraph_adj_lt hinv hst_adj
        exact (SimpleGraph.Adj.reachable hst_adj).trans (ih hc.2.1 (hc.2.2 ▸ hoa))
    exact hlift w hx hox
  have hv0_get : (st.vEdges ++ [gs ++ (List.range m).map (e0 + ·)])[v0]'(by simp [v0]) =
      gs ++ (List.range m).map (e0 + ·) := by
    rw [List.getElem_append_right (show st.vEdges.length ≤ v0 by omega)]
    simp [v0]
  refine ⟨?_, hgraph_eq.symm ▸ hfold.2, hreach_other⟩
  refine
    { vEdges_len := fun v hv ↦ by
        simp only [hst'_eq, List.length_append, List.length_singleton] at hv ⊢
        by_cases hlt : v < v0
        · rw [List.getElem_append_left hlt]; exact hinv.vEdges_len v hlt
        · have hv_eq : v = v0 := by omega
          subst hv_eq
          rw [hv0_get]; simp only [List.length_append, List.length_map, List.length_range]; omega
      vEdges_nodup := fun v hv ↦ by
        simp only [hst'_eq, List.length_append, List.length_singleton] at hv ⊢
        by_cases hlt : v < v0
        · rw [List.getElem_append_left hlt]; exact hinv.vEdges_nodup v hlt
        · have hv_eq : v = v0 := by omega
          subst hv_eq
          rw [hv0_get, List.nodup_append]
          refine ⟨hgs_nodup, List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range, ?_⟩
          intro a ha b hb hab
          rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
          have := hgs_lt a ha; omega
      vEdges_lt := fun v hv e he ↦ by
        simp only [hst'_eq, List.length_append, List.length_singleton, List.length_map,
          List.length_range] at hv he ⊢
        by_cases hlt : v < v0
        · rw [List.getElem_append_left hlt] at he; have := hinv.vEdges_lt v hlt e he; omega
        · have hv_eq : v = v0 := by omega
          subst hv_eq
          rw [hv0_get] at he
          simp only [List.mem_append, List.mem_map, List.mem_range] at he
          rcases he with hg | ⟨k, hk, rfl⟩
          · have := hgs_lt e hg; omega
          · omega
      eFirst_lt := fun e he ↦ by
        simp only [hst'_eq, List.length_append, List.length_singleton, List.length_map,
          List.length_range] at he ⊢
        by_cases hlt : e < e0
        · rw [List.getElem_append_left hlt]; have := hinv.eFirst_lt e hlt; omega
        · rw [List.getElem_append_right (by omega)]; simp only [List.getElem_map]; omega
      eFirst_inc := fun e he ↦ by
        simp only [hst'_eq] at he ⊢
        by_cases hlt : e < e0
        · have hv_old := hinv.eFirst_lt e hlt
          simp only [List.getElem_append_left hlt, List.getElem_append_left hv_old]
          exact hinv.eFirst_inc e hlt
        · simp only [List.length_append, List.length_map, List.length_range] at he
          have hfeq : (st.eFirst ++ (List.range m).map fun _ ↦ v0)[e]'(by
              simp only [List.length_append, List.length_map, List.length_range]
              exact he) = v0 := by
            rw [List.getElem_append_right (by omega)]; simp
          simp only [hfeq]
          rw [hv0_get, List.mem_append, List.mem_map]
          exact Or.inr ⟨e - e0, List.mem_range.mpr (by omega), by omega⟩
      eSecond_fst_nodup := by
        simp only [hst'_eq, List.map_append, List.map_map, List.nodup_append]
        rw [show (Prod.fst ∘ fun g ↦ (g, v0)) = id from rfl, List.map_id]
        refine ⟨hgs_nodup, hinv.eSecond_fst_nodup, fun g hg e' he' hge ↦ ?_⟩
        subst hge
        rcases List.mem_map.mp he' with ⟨⟨g', v'⟩, hmem, rfl⟩
        exact (gcIsVirtual_eq_true_iff st g').mp (hgs_virt g' hg) v' hmem
      eSecond_lt := heSecond_lt'
      eSecond_gt := fun p hp ↦ by
        simp only [hst'_eq, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨g, hg, rfl⟩ | hp_old
        · have hglt := hgs_lt g hg
          simp only [hst'_eq, List.getElem_append_left hglt]; exact hinv.eFirst_lt g hglt
        · have he_old := (hinv.eSecond_lt p hp_old).1
          simp only [hst'_eq, List.getElem_append_left he_old]; exact hinv.eSecond_gt p hp_old
      eSecond_inc := fun p hp ↦ by
        simp only [hst'_eq, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨g, hg, rfl⟩ | hp_old
        · simp only [hst'_eq]; rw [hv0_get, List.mem_append]; exact Or.inl hg
        · have hv_old := (hinv.eSecond_lt p hp_old).2
          simp only [hst'_eq, List.getElem_append_left hv_old]; exact hinv.eSecond_inc p hp_old
      eSecond_unique_pair := fun p₁ hp₁ p₂ hp₂ hp2 he1 ↦ by
        simp only [hst'_eq, List.mem_append, List.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨g₁, hg₁, rfl⟩ | hp₁_old
        · rcases hp₂ with ⟨g₂, hg₂, rfl⟩ | hp₂_old
          · have h1 := hgs_lt g₁ hg₁
            have h2 := hgs_lt g₂ hg₂
            simp only [hst'_eq, List.getElem_append_left h1, List.getElem_append_left h2] at he1
            have hgi : g₁ = g₂ := by
              have hinj := (List.nodup_map_iff_inj_on hgs_nodup).mp hgs_first_nodup
              exact hinj g₁ hg₁ g₂ hg₂ (by simp only [dite_eq_left h1, dite_eq_left h2, he1])
            subst hgi; rfl
          · have := (hinv.eSecond_lt p₂ hp₂_old).2; omega
        · rcases hp₂ with ⟨g₂, hg₂, rfl⟩ | hp₂_old
          · have := (hinv.eSecond_lt p₁ hp₁_old).2; omega
          · have h1 := (hinv.eSecond_lt p₁ hp₁_old).1
            have h2 := (hinv.eSecond_lt p₂ hp₂_old).1
            simp only [hst'_eq, List.getElem_append_left h1, List.getElem_append_left h2] at he1
            exact hinv.eSecond_unique_pair p₁ hp₁_old p₂ hp₂_old hp2 he1
      inc_iff := fun v hv e he ↦ by
        simp only [hst'_eq, List.length_append, List.length_singleton, List.length_map,
          List.length_range] at hv he
        by_cases hvv : v < v0
        · by_cases hee : e < e0
          · simp only [hst'_eq, List.getElem_append_left hvv, List.getElem_append_left hee,
              List.mem_append, List.mem_map]
            rw [hinv.inc_iff v hvv e hee]
            constructor
            · rintro (h1 | h2)
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2)
            · rintro (h1 | ⟨_, _, hpair⟩ | h2)
              · exact Or.inl h1
              · rcases Prod.mk.inj hpair with ⟨_, h⟩; omega
              · exact Or.inr h2
          · simp only [hst'_eq, List.getElem_append_left hvv,
              List.getElem_append_right (show e0 ≤ e by omega), List.getElem_map,
              List.mem_append, List.mem_map]
            constructor
            · intro hm; have := hinv.vEdges_lt v hvv e hm; omega
            · rintro (h1 | ⟨_, _, hpair⟩ | h2)
              · omega
              · rcases Prod.mk.inj hpair with ⟨_, h⟩; omega
              · have := (hinv.eSecond_lt (e, v) h2).1; omega
        · have hv_eq : v = v0 := by omega
          subst hv_eq
          by_cases hee : e < e0
          · simp only [hst'_eq, hv0_get, List.getElem_append_left hee, List.mem_append,
              List.mem_map, Prod.mk.injEq]
            constructor
            · rintro (hg | ⟨_, _, rfl⟩)
              · exact Or.inr (Or.inl ⟨e, hg, rfl, trivial⟩)
              · omega
            · rintro (h1 | ⟨g, hg, rfl, _⟩ | h2)
              · have := hinv.eFirst_lt e hee; omega
              · exact Or.inl hg
              · have := (hinv.eSecond_lt (e, v0) h2).2; omega
          · simp only [hst'_eq, hv0_get, List.getElem_append_right (show e0 ≤ e by omega),
              List.getElem_map, List.mem_append, List.mem_map]
            exact ⟨fun _ ↦ Or.inl trivial,
              fun _ ↦ Or.inr ⟨e - e0, List.mem_range.mpr (by omega), by omega⟩⟩
      acyclic := hgraph_eq.symm ▸ hfold.1
      eSecond_same_owner := fun p hp ↦ by
        simp only [hst'_eq, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨g, hg, rfl⟩ | hp_old
        · have hglt := hgs_lt g hg
          have hfl : st.eFirst[g]'hglt < st.vEdges.length := hinv.eFirst_lt g hglt
          simp only [hst'_eq, owner', List.getElem_append_left hglt, hfl, ↓reduceIte, v0, lt_irrefl]
          exact hgs_own g hg
        · have hlt := hinv.eSecond_lt p hp_old
          have hfl : st.eFirst[p.1]'hlt.1 < st.vEdges.length := hinv.eFirst_lt p.1 hlt.1
          simp only [hst'_eq, owner', List.getElem_append_left hlt.1, hfl, hlt.2, ↓reduceIte]
          exact hinv.eSecond_same_owner p hp_old }

private lemma gcAddJoinedVertices_core_inv {Δ : ℕ} {st : GCState} {owner : ℕ → ℕ}
    {t : ℕ} {gss : List (List ℕ)} {rest : List ℕ}
    (hinv : GCStateCoreInv Δ st owner)
    (hgss_len : ∀ gs ∈ gss, gs.length ≤ Δ)
    (hgss_lt : ∀ gs ∈ gss, ∀ g ∈ gs, g < st.eFirst.length)
    (hgss_virt : ∀ gs ∈ gss, ∀ g ∈ gs, gcIsVirtual st g = true)
    (hgss_own : ∀ gs (hgs : gs ∈ gss), ∀ g (hg : g ∈ gs),
      owner (st.eFirst[g]'(hgss_lt gs hgs g hg)) = t)
    (hrest_lt : ∀ r ∈ rest, r < st.vEdges.length)
    (hpw : ((gss.flatMap fun gs ↦
        gs.map fun g ↦ if hg : g < st.eFirst.length then st.eFirst[g]'hg else 0) ++
      rest).Pairwise (fun a b ↦ ¬ (gcSimpleGraph st).Reachable a b)) :
    let st' := gcAddJoinedVertices Δ st gss
    let owner' : ℕ → ℕ := fun v ↦ if v < st.vEdges.length then owner v else t
    GCStateCoreInv Δ st' owner' ∧
    st'.vEdges.length = st.vEdges.length + gss.length ∧
    st.eFirst.length ≤ st'.eFirst.length ∧
    st'.slices = st.slices ∧
    (∀ v (hv : v < st.vEdges.length) (hv' : v < st'.vEdges.length),
      st'.vEdges[v]'hv' = st.vEdges[v]'hv) ∧
    (∀ e (he : e < st.eFirst.length) (he' : e < st'.eFirst.length),
      st'.eFirst[e]'he' = st.eFirst[e]'he) ∧
    (∀ p ∈ st.eSecond, p ∈ st'.eSecond) ∧
    (∀ p ∈ st'.eSecond, p ∉ st.eSecond → ∃ gs ∈ gss, p.1 ∈ gs) ∧
    (∀ i (hi : i < gss.length),
      let v := st.vEdges.length + i
      ∀ hv : v < st'.vEdges.length,
        (∀ j (hj : j < (gss[i]'hi).length),
          ∃ hjv : j < (st'.vEdges[v]'hv).length,
            (st'.vEdges[v]'hv)[j]'hjv = (gss[i]'hi)[j]'hj ∧
            ((gss[i]'hi)[j]'hj, v) ∈ st'.eSecond) ∧
        (∀ j (hj : j < (st'.vEdges[v]'hv).length), (gss[i]'hi).length ≤ j →
          gcIsVirtual st' ((st'.vEdges[v]'hv)[j]'hj) = true)) ∧
    ((List.range gss.length).map (st.vEdges.length + ·) ++ rest).Pairwise
      (fun a b ↦ ¬ (gcSimpleGraph st').Reachable a b) ∧
    (∀ x y, x < st.vEdges.length → y < st.vEdges.length → owner x ≠ t →
      ((gcSimpleGraph st').Reachable x y ↔ (gcSimpleGraph st).Reachable x y)) := by
  induction gss generalizing st owner rest with
  | nil =>
    intro st' owner'
    have hnil : st' = st := gcAddJoinedVertices_nil Δ st
    rw [hnil]
    have hcore : GCStateCoreInv Δ st owner' :=
      { vEdges_len := hinv.vEdges_len, vEdges_nodup := hinv.vEdges_nodup
        vEdges_lt := hinv.vEdges_lt, eFirst_lt := hinv.eFirst_lt
        eFirst_inc := hinv.eFirst_inc, eSecond_fst_nodup := hinv.eSecond_fst_nodup
        eSecond_lt := hinv.eSecond_lt, eSecond_gt := hinv.eSecond_gt
        eSecond_inc := hinv.eSecond_inc, eSecond_unique_pair := hinv.eSecond_unique_pair
        inc_iff := hinv.inc_iff, acyclic := hinv.acyclic
        eSecond_same_owner := fun p hp ↦ by
          have hlt := hinv.eSecond_lt p hp
          simp only [owner', hinv.eFirst_lt p.1 hlt.1, hlt.2, ↓reduceIte]
          exact hinv.eSecond_same_owner p hp }
    exact ⟨hcore, by simp, le_rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ h,
      fun _ h1 h2 ↦ False.elim (h2 h1), fun _ hi ↦ by simp at hi, by simpa using hpw,
      fun _ _ _ _ _ ↦ Iff.rfl⟩
  | cons gs gss ih =>
    intro st' owner'
    set v0 := st.vEdges.length
    set e0 := st.eFirst.length
    set st1 := gcAddJoinedVertex Δ st gs
    set owner1 : ℕ → ℕ := fun v ↦ if v < v0 then owner v else t
    have hst1_def : st1 =
        { vEdges := st.vEdges ++ [gs ++ (List.range (Δ - gs.length)).map (e0 + ·)]
          eFirst := st.eFirst ++ (List.range (Δ - gs.length)).map fun _ ↦ v0
          eSecond := (gs.map fun g ↦ (g, v0)) ++ st.eSecond
          slices := st.slices } := gcAddJoinedVertex_def Δ st gs
    have hgs_len : gs.length ≤ Δ := hgss_len gs (by simp)
    have hgs_lt : ∀ g ∈ gs, g < e0 := hgss_lt gs (by simp)
    have hgs_virt : ∀ g ∈ gs, gcIsVirtual st g = true := hgss_virt gs (by simp)
    have hgs_own : ∀ g (hg : g ∈ gs), owner (st.eFirst[g]'(hgs_lt g hg)) = t :=
      hgss_own gs (by simp)
    let f0 : ℕ → ℕ := fun g ↦ if hg : g < e0 then st.eFirst[g]'hg else 0
    have hrest1_lt : ∀ r ∈ gss.flatMap (fun gs' ↦ gs'.map f0) ++ rest, r < v0 := by
      intro r hr
      rcases List.mem_append.mp hr with hr_flat | hr_rest
      · rcases List.mem_flatMap.mp hr_flat with ⟨gs', hgs', hr_map⟩
        rcases List.mem_map.mp hr_map with ⟨g, hg, rfl⟩
        have hglt : g < e0 := hgss_lt gs' (by simp [hgs']) g hg
        simp only [f0, dite_eq_left hglt]; exact hinv.eFirst_lt g hglt
      · exact hrest_lt r hr_rest
    have hpw_split : (gs.map f0 ++ (gss.flatMap (fun gs' ↦ gs'.map f0) ++ rest)).Pairwise
        (fun a b ↦ ¬ (gcSimpleGraph st).Reachable a b) := by
      simpa only [List.flatMap_cons, List.append_assoc] using hpw
    obtain ⟨hinv1, hpw1, hreach1⟩ :=
      gcAddJoinedVertex_core_inv hinv hgs_len hgs_lt hgs_virt hgs_own hrest1_lt hpw_split
    have hv1_len : st1.vEdges.length = v0 + 1 := by simp [hst1_def, v0]
    have he1_len : e0 ≤ st1.eFirst.length := by simp [hst1_def, e0]
    have hgs_disj_gss : ∀ gs' ∈ gss, ∀ g ∈ gs', g ∉ gs := fun gs' hgs' g hg hmem_gs ↦
      (List.pairwise_append.mp hpw_split).2.2 (f0 g) (List.mem_map.mpr ⟨g, hmem_gs, rfl⟩) (f0 g)
        (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
          ⟨gs', hgs', List.mem_map.mpr ⟨g, hg, rfl⟩⟩))) (SimpleGraph.Reachable.refl _)
    have hgss_lt1 : ∀ gs' ∈ gss, ∀ g ∈ gs', g < st1.eFirst.length := fun gs' hgs' g hg ↦
      lt_of_lt_of_le (hgss_lt gs' (by simp [hgs']) g hg) he1_len
    have hgss_virt1 : ∀ gs' ∈ gss, ∀ g ∈ gs', gcIsVirtual st1 g = true := by
      intro gs' hgs' g hg
      rw [gcIsVirtual_eq_true_iff]
      intro w hw
      simp only [hst1_def, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨g', hg', hpair⟩ | hw_old
      · exact hgs_disj_gss gs' hgs' g hg ((Prod.mk.inj hpair).1 ▸ hg')
      · exact (gcIsVirtual_eq_true_iff st g).mp (hgss_virt gs' (by simp [hgs']) g hg) w hw_old
    have hgss_own1 : ∀ gs' (hgs' : gs' ∈ gss), ∀ g (hg : g ∈ gs'),
        owner1 (st1.eFirst[g]'(hgss_lt1 gs' hgs' g hg)) = t := by
      intro gs' hgs' g hg
      have hglt : g < e0 := hgss_lt gs' (by simp [hgs']) g hg
      have hfl : st.eFirst[g]'hglt < v0 := hinv.eFirst_lt g hglt
      simp only [hst1_def, List.getElem_append_left hglt, owner1, hfl, ↓reduceIte]
      exact hgss_own gs' (by simp [hgs']) g hg
    have hrest_v0_lt : ∀ r ∈ v0 :: rest, r < st1.vEdges.length := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · have := hrest_lt r hr'; omega
    let f1 : ℕ → ℕ := fun g ↦ if hg : g < st1.eFirst.length then st1.eFirst[g]'hg else 0
    have hflat_eq : gss.flatMap (fun gs' ↦ gs'.map f1) = gss.flatMap (fun gs' ↦ gs'.map f0) := by
      refine List.flatMap_congr fun gs' hgs' ↦ List.map_congr_left fun g hg ↦ ?_
      have hglt : g < e0 := hgss_lt gs' (by simp [hgs']) g hg
      have hglt1 : g < st1.eFirst.length := lt_of_lt_of_le hglt he1_len
      simp only [f1, f0, dite_eq_left hglt, dite_eq_left hglt1]
      simp only [hst1_def, List.getElem_append_left hglt]
    have hpw_next : (gss.flatMap (fun gs' ↦ gs'.map f1) ++ (v0 :: rest)).Pairwise
        (fun a b ↦ ¬ (gcSimpleGraph st1).Reachable a b) := by
      rw [hflat_eq]
      exact (List.Perm.pairwise_iff (fun {_ _} h hr ↦ h hr.symm) List.perm_middle.symm).mp hpw1
    obtain ⟨hinv_f, hv_len_f, he_len_f, hslices_f, hv_eq_f, he_eq_f, hs_sub_f, hs_new_f,
      hnew_star_f, hpw_f, hreach_f⟩ := ih hinv1 (fun gs' hgs' ↦ hgss_len gs' (by simp [hgs']))
        hgss_lt1 hgss_virt1 hgss_own1 hrest_v0_lt hpw_next
    have hst'_eq_f : st' = gcAddJoinedVertices Δ st1 gss := gcAddJoinedVertices_cons Δ st gs gss
    have howner_eq : (fun v ↦ if v < st1.vEdges.length then owner1 v else t) = owner' := by
      funext v
      simp only [owner1, owner', hv1_len, v0]
      split_ifs <;> first | rfl | omega
    rw [← hst'_eq_f, howner_eq] at hinv_f
    rw [← hst'_eq_f] at hv_len_f he_len_f hslices_f hv_eq_f he_eq_f
    rw [← hst'_eq_f] at hs_sub_f hs_new_f hnew_star_f hpw_f hreach_f
    have hv1_len' : (gcAddJoinedVertex Δ st gs).vEdges.length = v0 + 1 := hv1_len
    have he1_len' : e0 ≤ (gcAddJoinedVertex Δ st gs).eFirst.length := he1_len
    have hst1_def' : gcAddJoinedVertex Δ st gs =
        { vEdges := st.vEdges ++ [gs ++ (List.range (Δ - gs.length)).map (e0 + ·)]
          eFirst := st.eFirst ++ (List.range (Δ - gs.length)).map fun _ ↦ v0
          eSecond := (gs.map fun g ↦ (g, v0)) ++ st.eSecond
          slices := st.slices } := hst1_def
    refine ⟨hinv_f, by simp only [List.length_cons]; omega, by omega,
      by rw [hslices_f, hst1_def'], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hv'
      rw [hv_eq_f v (by omega) hv']; simp only [hst1_def', List.getElem_append_left hv]
    · intro e he he'
      rw [he_eq_f e (by omega) he']; simp only [hst1_def', List.getElem_append_left he]
    · intro p hp; exact hs_sub_f p (by simp [hst1_def', hp])
    · intro p hp hnot
      by_cases hp1 : p ∈ st1.eSecond
      · simp only [hst1_def, List.mem_append, List.mem_map] at hp1
        rcases hp1 with ⟨g, hg, rfl⟩ | hp_old
        · exact ⟨gs, by simp, hg⟩
        · exact False.elim (hnot hp_old)
      · obtain ⟨gs', hgs', hg'⟩ := hs_new_f p hp hp1
        exact ⟨gs', by simp [hgs'], hg'⟩
    · intro i hi; dsimp only; intro hv
      cases i with
      | zero =>
        have hv_eq0 : st'.vEdges[st.vEdges.length + 0]'hv =
            gs ++ (List.range (Δ - gs.length)).map (e0 + ·) := by
          rw [hv_eq_f (st.vEdges.length + 0) (by omega) hv]
          simp only [hst1_def', Nat.add_zero]
          rw [List.getElem_append_right le_rfl]
          simp
        refine ⟨fun j hj ↦ ?_, fun j hj hge ↦ ?_⟩
        · have hj0 : j < gs.length := hj
          refine ⟨by rw [hv_eq0, List.length_append]; omega,
            by simp only [hv_eq0, List.getElem_append_left hj0]; rfl, ?_⟩
          exact hs_sub_f _ (by simp [hst1_def', v0, List.getElem_mem hj0])
        · have hge0 : gs.length ≤ j := hge
          have he_ge : e0 ≤ (st'.vEdges[st.vEdges.length + 0]'hv)[j]'hj := by
            simp only [hv_eq0, List.getElem_append_right hge0, List.getElem_map, List.getElem_range]
            omega
          rw [gcIsVirtual_eq_true_iff]
          intro w hw
          by_cases hw1 : ((st'.vEdges[st.vEdges.length + 0]'hv)[j]'hj, w) ∈ st1.eSecond
          · simp only [hst1_def, List.mem_append, List.mem_map] at hw1
            rcases hw1 with ⟨g, hg, hpair⟩ | hw_old
            · have := hgs_lt g hg; have := (Prod.mk.inj hpair).1; omega
            · have := (hinv.eSecond_lt _ hw_old).1; omega
          · obtain ⟨gs', hgs', hmem⟩ := hs_new_f _ hw hw1
            have := hgss_lt gs' (by simp [hgs']) _ hmem; omega
      | succ k =>
        have hk : k < gss.length := by simpa using hi
        have hv_idx :
            st.vEdges.length + (k + 1) = (gcAddJoinedVertex Δ st gs).vEdges.length + k := by omega
        have hv' : (gcAddJoinedVertex Δ st gs).vEdges.length + k < st'.vEdges.length := by omega
        have hget : st'.vEdges[st.vEdges.length + (k + 1)]'hv =
            st'.vEdges[(gcAddJoinedVertex Δ st gs).vEdges.length + k]'hv' := by congr 1
        obtain ⟨hp1, hp2⟩ := hnew_star_f k hk hv'
        refine ⟨fun j hj ↦ ?_, fun j hj hge ↦ ?_⟩
        · obtain ⟨hjv, hval, hsec⟩ := hp1 j hj
          exact ⟨by rw [hget]; exact hjv,
            by change _ = gss[k][j]; rw [← hval]; congr 1,
            by rw [hv_idx]; exact hsec⟩
        · have hj' :
              j < (st'.vEdges[(gcAddJoinedVertex Δ st gs).vEdges.length + k]'hv').length := by
            rw [← hget]; exact hj
          have hveq : (st'.vEdges[st.vEdges.length + (k + 1)]'hv)[j]'hj =
              (st'.vEdges[(gcAddJoinedVertex Δ st gs).vEdges.length + k]'hv')[j]'hj' := by
            congr 1
          rw [hveq]; exact hp2 j hj' hge
    · have hperm : ((List.range (gss.length + 1)).map (v0 + ·) ++ rest).Perm
          ((List.range gss.length).map ((gcAddJoinedVertex Δ st gs).vEdges.length + ·) ++
            (v0 :: rest)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map,
          show ((v0 + ·) ∘ Nat.succ) = ((gcAddJoinedVertex Δ st gs).vEdges.length + ·) by
            funext k; dsimp; omega,
          Nat.add_zero, List.cons_append]
        exact List.perm_middle.symm
      exact (List.Perm.pairwise_iff (fun {_ _} h hr ↦ h hr.symm) hperm).mpr hpw_f
    · intro x y hx hy hox
      exact (hreach_f x y (by omega) (by omega) (by simp [hx, hox])).trans
        (hreach1 x y hx hy hox)

/-! ### Pigeonhole, Disjoint Pools, and `gcRun` Invariant -/

/-- Specification of the bad-witness lookup table `badTab` used in `gcRun`. -/
def BadTabValid (Δ q : ℕ) (badTab : ℕ → List ℕ) : Prop :=
  ∀ L : List ℕ, (∀ a ∈ L, a < q) →
    (badTab (subsetCode q L)).length ≤ Δ ∧ ∀ c ∈ badTab (subsetCode q L), c ∈ L

/-- Characterizing lemma for `BadTabValid`. -/
lemma badTabValid_iff (Δ q : ℕ) (badTab : ℕ → List ℕ) :
    BadTabValid Δ q badTab ↔
      ∀ L : List ℕ, (∀ a ∈ L, a < q) →
        (badTab (subsetCode q L)).length ≤ Δ ∧ ∀ c ∈ badTab (subsetCode q L), c ∈ L := Iff.rfl

private lemma gcBestColor_spec {q : ℕ} (hq : 1 ≤ q) (p : (GCState × ℕ × ℕ) × GCSliceData) :
    gcBestColor q p < q ∧
    ∀ c < q, (gcBucket q p c).length ≤ (gcBucket q p (gcBestColor q p)).length := by
  rw [gcBestColor_def]
  have hfold : ∀ (L : List ℕ) (acc : ℕ),
      (∀ x ∈ L, x < q) → acc < q →
      let res := L.foldl
        (fun best c ↦ if (gcBucket q p best).length < (gcBucket q p c).length then c else best) acc
      res < q ∧ (gcBucket q p acc).length ≤ (gcBucket q p res).length ∧
      ∀ c ∈ L, (gcBucket q p c).length ≤ (gcBucket q p res).length := by
    intro L
    induction L with
    | nil => intro acc _ hacc; exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
    | cons a L ih =>
      intro acc hL hacc
      simp only [List.foldl_cons]
      have ha : a < q := hL a (by simp)
      set acc' := if (gcBucket q p acc).length < (gcBucket q p a).length then a else acc
      obtain ⟨hlt, hge, hall⟩ := ih acc' (fun x hx ↦ hL x (by simp [hx]))
        (by dsimp only [acc']; split_ifs <;> assumption)
      refine ⟨hlt, le_trans (by dsimp only [acc']; split_ifs <;> omega) hge, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hcL
      · exact le_trans (by dsimp only [acc']; split_ifs <;> omega) hge
      · exact hall c hcL
  obtain ⟨hlt, _, hall⟩ := hfold (List.range q) 0 (fun _ h ↦ List.mem_range.mp h) (by omega)
  exact ⟨hlt, fun c hc ↦ hall c (List.mem_range.mpr hc)⟩

private lemma gcBucket_sum_length {q : ℕ} (p : (GCState × ℕ × ℕ) × GCSliceData)
    (hlt : ∀ r ∈ gcXTriples q p, r.2.2 < q) :
    (Finset.range q).sum (fun c ↦ (gcBucket q p c).length) = (gcXTriples q p).length := by
  have hgen : ∀ (L : List (ℕ × ℕ × ℕ)), (∀ r ∈ L, r.2.2 < q) →
      (Finset.range q).sum (fun c ↦ (L.filter fun r ↦ r.2.2 == c).length) = L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons r L ih =>
      intro hL
      have hr : r.2.2 < q := hL r (by simp)
      have hstep : ∀ c, ((r :: L).filter fun x ↦ x.2.2 == c).length =
          (if r.2.2 = c then 1 else 0) + (L.filter fun x ↦ x.2.2 == c).length := fun c ↦ by
        simp only [List.filter_cons]
        by_cases hrc : r.2.2 = c <;> simp [hrc, Nat.add_comm]
      simp only [hstep, Finset.sum_add_distrib, ih (fun x hx ↦ hL x (by simp [hx])),
        Finset.sum_ite_eq, Finset.mem_range, hr, ↓reduceIte, List.length_cons]
      omega
  simp only [show ∀ c, (gcBucket q p c).length = ((gcXTriples q p).filter fun r ↦ r.2.2 == c).length
    from fun c ↦ by rw [gcBucket_def, List.length_map]]
  exact hgen (gcXTriples q p) hlt

private lemma flatMap_pairwise_getElem {α : Type*} {R : α → α → Prop}
    (hR : ∀ ⦃a b⦄, R a b → R b a)
    {L : List (List α)} (hpw : (L.flatMap id).Pairwise R)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length)
    (hj₁ : j₁ < (L[i₁]'hi₁).length) (hj₂ : j₂ < (L[i₂]'hi₂).length)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    R ((L[i₁]'hi₁)[j₁]'hj₁) ((L[i₂]'hi₂)[j₂]'hj₂) := by
  induction L generalizing i₁ i₂ j₁ j₂ with
  | nil => simp at hi₁
  | cons xs L ih =>
    simp only [List.flatMap_cons, id_eq, List.pairwise_append] at hpw
    rcases hpw with ⟨hxs, hL, hcross⟩
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        have hjne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hxs j₁ j₂ hj₁ hj₂ hlt
        · exact hR (List.pairwise_iff_getElem.mp hxs j₂ j₁ hj₂ hj₁ hgt)
      | succ k₂ =>
        have hk₂ : k₂ < L.length := by simpa using hi₂
        exact hcross _ (List.getElem_mem hj₁) _ (List.mem_flatMap.mpr
          ⟨L[k₂]'hk₂, List.getElem_mem hk₂, List.getElem_mem hj₂⟩)
    | succ k₁ =>
      cases i₂ with
      | zero =>
        have hk₁ : k₁ < L.length := by simpa using hi₁
        exact hR (hcross _ (List.getElem_mem hj₂) _ (List.mem_flatMap.mpr
          ⟨L[k₁]'hk₁, List.getElem_mem hk₁, List.getElem_mem hj₁⟩))
      | succ k₂ =>
        exact ih hL (by simpa using hi₁) (by simpa using hi₂) hj₁ hj₂
          (fun h ↦ hne (by cases h; rfl))

private lemma gcStateInv_owner_congr {Δ q : ℕ} {badTab : ℕ → List ℕ} {st : GCState}
    {owner owner' : ℕ → ℕ} (hinv : GCStateInv Δ q badTab st owner)
    (heq : ∀ v < st.vEdges.length, owner' v = owner v) :
    GCStateInv Δ q badTab st owner' :=
  ⟨{ vEdges_len := hinv.core.vEdges_len, vEdges_nodup := hinv.core.vEdges_nodup
     vEdges_lt := hinv.core.vEdges_lt, eFirst_lt := hinv.core.eFirst_lt
     eFirst_inc := hinv.core.eFirst_inc, eSecond_fst_nodup := hinv.core.eSecond_fst_nodup
     eSecond_lt := hinv.core.eSecond_lt, eSecond_gt := hinv.core.eSecond_gt
     eSecond_inc := hinv.core.eSecond_inc, eSecond_unique_pair := hinv.core.eSecond_unique_pair
     inc_iff := hinv.core.inc_iff, acyclic := hinv.core.acyclic
     eSecond_same_owner := fun p hp ↦ by
       have hlt := hinv.core.eSecond_lt p hp
       rw [heq _ (hinv.core.eFirst_lt p.1 hlt.1), heq _ hlt.2]
       exact hinv.core.eSecond_same_owner p hp },
   fun t sl hlook ↦
     have hsl := hinv.slice_inv t sl hlook
     { sPrime_nodup := hsl.sPrime_nodup, sPrime_lt := hsl.sPrime_lt
       sPrime_len := hsl.sPrime_len, xs_len := hsl.xs_len
       xs_lt := fun x hx ↦ ⟨(hsl.xs_lt x hx).1, (heq x (hsl.xs_lt x hx).1).trans (hsl.xs_lt x hx).2⟩
       ys_len := hsl.ys_len, ys_bucket_len := hsl.ys_bucket_len
       ys_spec := fun α hα p hp ↦ by
         obtain ⟨hy, ho, hi, hv, hev⟩ := hsl.ys_spec α hα p hp
         exact ⟨hy, (heq p.1 hy).trans ho, hi, hv, hev⟩
       active_disj := hsl.active_disj, xs_star := hsl.xs_star }⟩

private lemma gcStateCoreInv_with_slices {Δ : ℕ} {st : GCState} {owner : ℕ → ℕ}
    {sls : List (ℕ × GCSliceData)} (h : GCStateCoreInv Δ st owner) :
    GCStateCoreInv Δ { st with slices := sls } owner :=
  { vEdges_len := h.vEdges_len, vEdges_nodup := h.vEdges_nodup, vEdges_lt := h.vEdges_lt
    eFirst_lt := h.eFirst_lt, eFirst_inc := h.eFirst_inc
    eSecond_fst_nodup := h.eSecond_fst_nodup, eSecond_lt := h.eSecond_lt
    eSecond_gt := h.eSecond_gt, eSecond_inc := h.eSecond_inc
    eSecond_unique_pair := h.eSecond_unique_pair, inc_iff := h.inc_iff
    acyclic := (show gcSimpleGraph { st with slices := sls } = gcSimpleGraph st by
      ext x y; simp only [gcSimpleGraph_adj_iff]) ▸ h.acyclic
    eSecond_same_owner := h.eSecond_same_owner }

/-- Global invariant preservation for `gcRun` at every stage `n`. -/
theorem gcRun_inv {Δ q : ℕ} (hq : 1 ≤ q) {badTab : ℕ → List ℕ}
    (hbad : BadTabValid Δ q badTab) (n : ℕ) :
    GCStateInv Δ q badTab (gcRun Δ q badTab n) (gcOwner Δ q badTab n) := by
  induction n with
  | zero =>
    refine ⟨
      { vEdges_len := fun _ hv ↦ by simp [gcRun_zero] at hv
        vEdges_nodup := fun _ hv ↦ by simp [gcRun_zero] at hv
        vEdges_lt := fun _ hv ↦ by simp [gcRun_zero] at hv
        eFirst_lt := fun _ he ↦ by simp [gcRun_zero] at he
        eFirst_inc := fun _ he ↦ by simp [gcRun_zero] at he
        eSecond_fst_nodup := by simp [gcRun_zero]
        eSecond_lt := fun _ hp ↦ by simp [gcRun_zero] at hp
        eSecond_gt := fun _ hp ↦ by simp [gcRun_zero] at hp
        eSecond_inc := fun _ hp ↦ by simp [gcRun_zero] at hp
        eSecond_unique_pair := fun _ hp ↦ by simp [gcRun_zero] at hp
        inc_iff := fun _ hv ↦ by simp [gcRun_zero] at hv
        acyclic := fun _ c hc ↦ by
          cases hc_eq : c with
          | nil => exact hc.ne_nil hc_eq
          | cons hab _ =>
            rcases (gcSimpleGraph_adj_iff _).mp hab with ⟨_, _, he, _⟩
            simp [gcRun_zero] at he
        eSecond_same_owner := fun _ hp ↦ by simp [gcRun_zero] at hp },
      fun _ _ hlook ↦ by simp [gcLookupSlice_def, gcRun_zero] at hlook⟩
  | succ n ih =>
    rw [gcRun_succ, gcStep_def]
    dsimp only
    set st := gcRun Δ q badTab n
    set owner := gcOwner Δ q badTab n
    set t := (Nat.unpair n).1
    set s := (Nat.unpair n).2
    set owner' := gcOwner Δ q badTab (n + 1)
    have howner'_eq : owner' = fun v ↦ if v < st.vEdges.length then owner v else t := by
      funext v; exact gcOwner_succ Δ q badTab n v
    have howner_same : ∀ v < st.vEdges.length, owner' v = owner v := fun v hv ↦ by
      rw [howner'_eq]; simp [hv]
    by_cases hs0 : s = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte]
      let N0 := ((Δ + 1) * q) ^ q
      let gss : List (List ℕ) := (List.range N0).map fun _ ↦ []
      let st1 := gcAddJoinedVertices Δ st gss
      let newXs := (List.range N0).map (st.vEdges.length + ·)
      let newYs : List (List (ℕ × ℕ)) := (List.range q).map fun _ ↦ []
      let st' : GCState := { st1 with slices := (t, ⟨[], newXs, newYs⟩) :: st1.slices }
      obtain ⟨hcore1, hv_len1, he_len1, hslices1, hv_eq1, he_eq1, hs_sub1, hs_new1,
        hstar1, hpw1, hreach1⟩ := gcAddJoinedVertices_core_inv ih.core (t := t) (gss := gss)
          (rest := [])
          (fun gs hgs ↦ by rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩; simp)
          (fun gs hgs g hg ↦ by rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩; simp at hg)
          (fun gs hgs g hg ↦ by rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩; simp at hg)
          (fun gs hgs g hg ↦ by rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩; simp at hg)
          (fun _ hr ↦ by simp at hr)
          (by
            have hemp : gss.flatMap (fun gs ↦
                gs.map fun g ↦ if hg : g < st.eFirst.length then st.eFirst[g]'hg else 0) = [] :=
              List.flatMap_eq_nil_iff.mpr fun gs hgs ↦ by
                rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩; simp
            simp [hemp])
      have hv_len1' : st1.vEdges.length = st.vEdges.length + gss.length := hv_len1
      have hst'_graph : gcSimpleGraph st' = gcSimpleGraph st1 := by
        ext x y; simp only [gcSimpleGraph_adj_iff, st']
      have hst'_virt : ∀ e, gcIsVirtual st' e = gcIsVirtual st1 e := fun e ↦ by
        simp only [gcIsVirtual_def, st']
      refine ⟨howner'_eq ▸ gcStateCoreInv_with_slices hcore1, fun t' sl' hlook ↦ ?_⟩
      change gcLookupSlice st' t' = some sl' at hlook
      rw [gcLookupSlice_cons] at hlook
      by_cases htt' : t = t'
      · subst htt'
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
        subst hlook
        have hgss_len0 : gss.length = N0 := by simp [gss]
        refine
          { sPrime_nodup := List.nodup_nil, sPrime_lt := fun _ h ↦ by simp at h
            sPrime_len := by simp, xs_len := by simp [newXs, N0]
            xs_lt := fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
              have hi' := List.mem_range.mp hi
              exact ⟨by change st.vEdges.length + i < st1.vEdges.length; omega,
                by rw [howner'_eq]; simp⟩
            ys_len := by simp [newYs], ys_bucket_len := fun _ h ↦ by simp at h
            ys_spec := fun _ h ↦ by simp at h
            active_disj := by
              rw [gcSliceActiveVerts_def, hst'_graph]
              simpa only [List.flatMap_nil, List.append_nil, newXs, hgss_len0] using hpw1
            xs_star := fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
              have hi_gss : i < gss.length := by simp [gss, List.mem_range.mp hi]
              have hxv : st.vEdges.length + i < st'.vEdges.length := by
                change st.vEdges.length + i < st1.vEdges.length; omega
              refine ⟨hxv, fun _ e he ↦ ?_, fun hne ↦ False.elim (hne rfl)⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
              rw [hst'_virt]
              exact (hstar1 i hi_gss hxv).2 j hj (by simp [gss]) }
      · rw [beq_false_of_ne htt'] at hlook
        simp only [Bool.false_eq_true, ↓reduceIte] at hlook
        have hlook_old : gcLookupSlice st t' = some sl' := by
          rw [gcLookupSlice_def] at hlook ⊢; rwa [hslices1] at hlook
        exact gcSliceInv_lift_other ih.core (ih.slice_inv t' sl' hlook_old) (Ne.symm htt')
          (by change st.vEdges.length ≤ st1.vEdges.length; omega) he_len1
          (fun v hv ↦ hv_eq1 v hv _) (fun e he ↦ he_eq1 e he _) hs_sub1
          (fun p hp hnot ↦ by
            obtain ⟨gs, hgs, hg⟩ := hs_new1 p hp hnot
            rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩; simp at hg)
          howner_same (fun x y hx hy hox ↦ by rw [hst'_graph]; exact hreach1 x y hx hy hox)
    · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte]
      cases hlook_t : gcLookupSlice st t with
      | none => exact gcStateInv_owner_congr ih howner_same
      | some sl =>
        dsimp only
        by_cases htrig : gcInterestingTrigger q st t (s - 1) sl = true
        · simp only [htrig, ↓reduceIte]
          rw [gcInterestingUpdate_def]
          dsimp only
          let m := s - 1
          let p := ((st, t, m), sl)
          let β := gcBestColor q p
          let newSPrime := β :: sl.sPrime
          let αs := badTab (subsetCode q newSPrime)
          let M' := sl.xs.length / ((Δ + 1) * q)
          let gss := (List.range M').map fun i ↦
            (List.range αs.length).map fun j ↦
              (((gcPool q p ((αs[j]?).getD 0))[j * M' + i]?).getD (0, 0)).2
          let newXs := (List.range M').map (st.vEdges.length + ·)
          let newYs := (List.range q).map fun α ↦
            if decide (α ∈ newSPrime) then ((gcPool q p α).drop (Δ * M')).take M' else []
          let st1 := gcAddJoinedVertices Δ st gss
          let st' : GCState := { st1 with slices := (t, ⟨newSPrime, newXs, newYs⟩) :: st1.slices }
          have hsl := ih.slice_inv t sl hlook_t
          have htrig_all : ∀ x ∈ sl.xs, (gcFindFreshVirt q st t m sl.sPrime x).isSome = true := by
            rwa [gcInterestingTrigger_def, List.all_eq_true] at htrig
          have htriples_spec : ∀ r ∈ gcXTriples q p,
              r.1 ∈ sl.xs ∧
              ∃ hx : r.1 < st.vEdges.length,
                owner r.1 = t ∧ r.2.1 ∈ st.vEdges[r.1]'hx ∧ gcIsVirtual st r.2.1 = true ∧
                (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair r.1 r.2.1) = Part.some r.2.2 ∧
                r.2.2 < q ∧ r.2.2 ∉ sl.sPrime := by
            intro r hr
            rw [gcXTriples_def] at hr
            rcases List.mem_map.mp hr with ⟨x, hx_mem, rfl⟩
            obtain ⟨⟨f, c⟩, hfc⟩ := Option.isSome_iff_exists.mp (htrig_all x hx_mem)
            have hspec := gcFindFreshVirt_eq_some_iff hfc
            obtain ⟨hxlt, hown⟩ := hsl.xs_lt x hx_mem
            have hfc_d : (gcFindFreshVirt q p.1.1 p.1.2.1 p.1.2.2 p.2.sPrime x).getD (0, 0) =
                (f, c) := by
              change (gcFindFreshVirt q st t m sl.sPrime x).getD (0, 0) = (f, c)
              rw [hfc]; rfl
            simp only [hfc_d]
            exact ⟨hx_mem, hxlt, hown, by simpa [hxlt] using hspec.1, hspec.2.1,
              Part.eq_some_iff.mpr (Nat.Partrec.Code.evaln_sound hspec.2.2.1),
              hspec.2.2.2.1, hspec.2.2.2.2⟩
          have hxs_pos : 0 < sl.xs.length := by rw [hsl.xs_len]; exact pow_pos (by positivity) _
          have hsPrime_lt_q : sl.sPrime.length < q := by
            obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos hxs_pos
            obtain ⟨⟨_, c0⟩, hfc0⟩ := Option.isSome_iff_exists.mp (htrig_all x0 hx0)
            have hspec0 := gcFindFreshVirt_eq_some_iff hfc0
            have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun a ha ↦ Finset.mem_range.mpr (hsl.sPrime_lt a (List.mem_toFinset.mp ha)),
               fun heq ↦ hspec0.2.2.2.2 (List.mem_toFinset.mp
                 (heq ▸ Finset.mem_range.mpr hspec0.2.2.2.1))⟩)
            rwa [List.toFinset_card_of_nodup hsl.sPrime_nodup, Finset.card_range] at hcard
          have hsub_eq : q - sl.sPrime.length = (q - (sl.sPrime.length + 1)) + 1 := by omega
          have hM'_eq : M' = ((Δ + 1) * q) ^ (q - (sl.sPrime.length + 1)) := by
            dsimp only [M']; rw [hsl.xs_len, hsub_eq, pow_succ']
            exact Nat.mul_div_right _ (by positivity)
          have hM'_pos : 0 < M' := by rw [hM'_eq]; exact pow_pos (by positivity) _
          have hxs_eq_mul : sl.xs.length = q * ((Δ + 1) * M') := by
            rw [hsl.xs_len, hsub_eq, pow_succ', hM'_eq]; ring
          have hbest := gcBestColor_spec hq p
          have hbucket_len : (Δ + 1) * M' ≤ (gcBucket q p β).length := by
            have hsum := gcBucket_sum_length p
              (fun r hr ↦ (htriples_spec r hr).2.choose_spec.2.2.2.2.1)
            have hle_sum : (Finset.range q).sum (fun c ↦ (gcBucket q p c).length) ≤
                q * (gcBucket q p β).length := by
              calc _ ≤ (Finset.range q).sum (fun _ ↦ (gcBucket q p β).length) :=
                    Finset.sum_le_sum fun c hc ↦ hbest.2 c (Finset.mem_range.mp hc)
                _ = q * (gcBucket q p β).length := by simp
            rw [hsum, gcXTriples_def, List.length_map] at hle_sum
            change sl.xs.length ≤ q * (gcBucket q p β).length at hle_sum
            rw [hxs_eq_mul] at hle_sum
            exact Nat.le_of_mul_le_mul_left hle_sum (by omega)
          have hβ_not_mem : β ∉ sl.sPrime := by
            have hpos_b : 0 < (gcBucket q p β).length := by
              have hpos_m : 0 < (Δ + 1) * M' := by positivity
              omega
            obtain ⟨pair, hpair⟩ := List.exists_mem_of_length_pos hpos_b
            rw [gcBucket_def] at hpair
            rcases List.mem_map.mp hpair with ⟨r, hr_filt, _⟩
            rw [List.mem_filter, beq_iff_eq] at hr_filt
            rw [← hr_filt.2]
            exact (htriples_spec r hr_filt.1).2.choose_spec.2.2.2.2.2
          have hnewSPrime_nodup : newSPrime.Nodup :=
            List.nodup_cons.mpr ⟨hβ_not_mem, hsl.sPrime_nodup⟩
          have hnewSPrime_lt : ∀ a ∈ newSPrime, a < q := fun a ha ↦ by
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact hbest.1
            · exact hsl.sPrime_lt a ha'
          obtain ⟨hαs_len, hαs_mem⟩ := hbad newSPrime hnewSPrime_lt
          have hpool_eq_β : gcPool q p β = gcBucket q p β := by
            rw [gcPool_def]; simp [β]
          have hpool_eq_ne : ∀ α, α ≠ β → gcPool q p α = (sl.ys[α]?).getD [] := fun α hne ↦ by
            rw [gcPool_def]; simp [β, hne, p]
          have hpool_len : ∀ α ∈ newSPrime, (Δ + 1) * M' ≤ (gcPool q p α).length := by
            intro α hα
            rcases List.mem_cons.mp hα with rfl | hα'
            · rw [hpool_eq_β]; exact hbucket_len
            · rw [hpool_eq_ne α (fun h ↦ hβ_not_mem (h ▸ hα')), hsl.ys_bucket_len α hα',
                ← hsl.xs_len, hxs_eq_mul]
              have := Nat.mul_le_mul_right ((Δ + 1) * M') hq; omega
          have hpool_spec : ∀ α ∈ newSPrime, ∀ z ∈ gcPool q p α,
              ∃ hz : z.1 < st.vEdges.length,
                owner z.1 = t ∧ z.2 ∈ st.vEdges[z.1]'hz ∧ gcIsVirtual st z.2 = true ∧
                (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair z.1 z.2) = Part.some α := by
            intro α hα z hz
            rcases List.mem_cons.mp hα with rfl | hα'
            · rw [hpool_eq_β, gcBucket_def] at hz
              rcases List.mem_map.mp hz with ⟨r, hr_filt, rfl⟩
              rw [List.mem_filter, beq_iff_eq] at hr_filt
              obtain ⟨_, hzlt, hown, hinc, hvirt, hev, _, _⟩ := htriples_spec r hr_filt.1
              exact ⟨hzlt, hown, hinc, hvirt, hr_filt.2 ▸ hev⟩
            · rw [hpool_eq_ne α (fun h ↦ hβ_not_mem (h ▸ hα'))] at hz
              exact hsl.ys_spec α hα' z hz
          have hpool_eFirst : ∀ α ∈ newSPrime, ∀ z ∈ gcPool q p α,
              ∃ hg : z.2 < st.eFirst.length, st.eFirst[z.2]'hg = z.1 := by
            intro α hα z hz
            obtain ⟨hzlt, _, hinc, hvirt, _⟩ := hpool_spec α hα z hz
            have hglt := ih.core.vEdges_lt z.1 hzlt z.2 hinc
            refine ⟨hglt, ?_⟩
            rcases (ih.core.inc_iff z.1 hzlt z.2 hglt).mp hinc with hfe | hsec
            · exact hfe
            · exact False.elim ((gcIsVirtual_eq_true_iff st z.2).mp hvirt z.1 hsec)
          have hallPool_pw :
              (newSPrime.flatMap fun α ↦ (gcPool q p α).map Prod.fst).Pairwise
                (fun u v ↦ ¬ (gcSimpleGraph st).Reachable u v) := by
            refine hsl.active_disj.sublist ?_
            rw [gcSliceActiveVerts_def]
            dsimp only [newSPrime]
            rw [List.flatMap_cons]
            apply List.Sublist.append
            · rw [hpool_eq_β, gcBucket_def, List.map_map]
              have hsub_f := List.Sublist.map (Prod.fst ∘ fun r : ℕ × ℕ × ℕ ↦ (r.1, r.2.1))
                (List.filter_sublist (l := gcXTriples q p) (p := fun r ↦ r.2.2 == β))
              have hmap_xs : (gcXTriples q p).map (Prod.fst ∘ fun r ↦ (r.1, r.2.1)) = sl.xs := by
                rw [gcXTriples_def, List.map_map]; simp [Function.comp_def, p]
              rwa [hmap_xs] at hsub_f
            · have heq_tail : (sl.sPrime.flatMap fun α ↦ (gcPool q p α).map Prod.fst) =
                  (sl.sPrime.flatMap fun α ↦ ((sl.ys[α]?).getD []).map Prod.fst) :=
                List.flatMap_congr fun α hα ↦ by
                  rw [hpool_eq_ne α (fun h ↦ hβ_not_mem (h ▸ hα))]
              rw [heq_tail]
          have hpool_disj : ∀ {α₁ α₂ pos₁ pos₂ : ℕ}
              (hα₁ : α₁ ∈ newSPrime) (hα₂ : α₂ ∈ newSPrime)
              (hp₁ : pos₁ < (gcPool q p α₁).length) (hp₂ : pos₂ < (gcPool q p α₂).length),
              (α₁, pos₁) ≠ (α₂, pos₂) →
              ¬ (gcSimpleGraph st).Reachable ((gcPool q p α₁)[pos₁]'hp₁).1
                ((gcPool q p α₂)[pos₂]'hp₂).1 := by
            intro α₁ α₂ pos₁ pos₂ hα₁ hα₂ hp₁ hp₂ hne
            obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hα₁
            obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hα₂
            let LL := newSPrime.map fun α ↦ (gcPool q p α).map Prod.fst
            have hpw_LL : (LL.flatMap id).Pairwise (fun u v ↦ ¬ (gcSimpleGraph st).Reachable u v) :=
              (show LL.flatMap id = newSPrime.flatMap fun α ↦ (gcPool q p α).map Prod.fst by
                simp [LL, List.flatMap_map]) ▸ hallPool_pw
            have hi₁' : i₁ < LL.length := by simp [LL, hi₁]
            have hi₂' : i₂ < LL.length := by simp [LL, hi₂]
            have hp₁' : pos₁ < (LL[i₁]'hi₁').length := by simp [LL, hp₁]
            have hp₂' : pos₂ < (LL[i₂]'hi₂').length := by simp [LL, hp₂]
            have hres := flatMap_pairwise_getElem (fun {_ _} h hr ↦ h hr.symm) hpw_LL
              hi₁' hi₂' hp₁' hp₂' (fun h ↦ by cases h; exact hne rfl)
            simpa [LL] using hres
          let usedPairs : List (ℕ × ℕ) :=
            (List.range M').flatMap fun i ↦
              (List.range αs.length).map fun j ↦ ((αs[j]?).getD 0, j * M' + i)
          let restPairs : List (ℕ × ℕ) :=
            newSPrime.flatMap fun α ↦ (List.range M').map fun k ↦ (α, Δ * M' + k)
          have hused_mem : ∀ i < M', ∀ j < αs.length,
              ((αs[j]?).getD 0, j * M' + i) ∈ usedPairs ++ restPairs := fun i hi j hj ↦
            List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
              ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩))
          have hpair_valid : ∀ pr ∈ usedPairs ++ restPairs,
              pr.1 ∈ newSPrime ∧ pr.2 < (gcPool q p pr.1).length := by
            intro pr hpr
            rcases List.mem_append.mp hpr with hused | hrest
            · simp only [usedPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hused
              rcases hused with ⟨i, hi, j, hj, rfl⟩
              simp only [hj, getElem?_pos, Option.getD_some]
              have hαm := hαs_mem _ (List.getElem_mem hj)
              have hlen := hpool_len _ hαm
              have hjΔ : j + 1 ≤ Δ := by
                change j < (badTab (subsetCode q newSPrime)).length at hj; omega
              have h1 : (j + 1) * M' ≤ Δ * M' := Nat.mul_le_mul_right M' hjΔ
              have h2 : Δ * M' + M' = (Δ + 1) * M' := by ring
              have h3 : (j + 1) * M' = j * M' + M' := by ring
              exact ⟨hαm, by omega⟩
            · simp only [restPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hrest
              rcases hrest with ⟨α, hα, k, hk, rfl⟩
              have hlen := hpool_len α hα
              have : (Δ + 1) * M' = Δ * M' + M' := by ring
              exact ⟨hα, by dsimp only; omega⟩
          have hpairs_nodup : (usedPairs ++ restPairs).Nodup := by
            rw [List.nodup_append]
            refine ⟨?_, ?_, ?_⟩
            · rw [List.nodup_flatMap]
              refine ⟨fun i hi ↦ List.Nodup.map_on (fun j₁ _ j₂ _ heq ↦ by
                  have hmul : j₁ * M' = j₂ * M' := by have := (Prod.mk.inj heq).2; omega
                  exact Nat.eq_of_mul_eq_mul_right hM'_pos hmul) List.nodup_range,
                List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne pr h1 h2 ↦ ?_⟩
              rw [List.mem_range] at hi₁ hi₂
              rcases List.mem_map.mp h1 with ⟨j₁, _, rfl⟩
              rcases List.mem_map.mp h2 with ⟨j₂, _, hpair⟩
              have hmod := congrArg (· % M') (Prod.mk.inj hpair).2
              simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi₁,
                Nat.mod_eq_of_lt hi₂] at hmod
              exact hne hmod.symm
            · rw [List.nodup_flatMap]
              refine ⟨fun α _ ↦ List.Nodup.map (fun _ _ h ↦ by
                  have := (Prod.mk.inj h).2; omega) List.nodup_range,
                hnewSPrime_nodup.imp_of_mem fun {_ _} _ _ hne pr h1 h2 ↦ ?_⟩
              rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
              rcases List.mem_map.mp h2 with ⟨_, _, hpair⟩
              exact hne (Prod.mk.inj hpair).1.symm
            · intro pr₁ h1 pr₂ h2 heq; subst heq
              simp only [usedPairs, List.mem_flatMap, List.mem_map, List.mem_range] at h1
              simp only [restPairs, List.mem_flatMap, List.mem_map, List.mem_range] at h2
              rcases h1 with ⟨i, hi, j, hj, rfl⟩
              rcases h2 with ⟨_, _, k, _, hpair⟩
              have hjΔ : j + 1 ≤ Δ := by
                change j < (badTab (subsetCode q newSPrime)).length at hj; omega
              have h1' : (j + 1) * M' ≤ Δ * M' := Nat.mul_le_mul_right M' hjΔ
              have h2' : (j + 1) * M' = j * M' + M' := by ring
              have := (Prod.mk.inj hpair).2; omega
          let restVerts : List ℕ := newSPrime.flatMap fun α ↦
            (((gcPool q p α).drop (Δ * M')).take M').map Prod.fst
          have hgss_len' : ∀ gs ∈ gss, gs.length ≤ Δ := fun gs hgs ↦ by
            rcases List.mem_map.mp hgs with ⟨_, _, rfl⟩
            simp only [List.length_map, List.length_range]; exact hαs_len
          have hgss_mem : ∀ gs ∈ gss, ∀ g ∈ gs,
              ∃ (i : ℕ) (hi : i < M') (j : ℕ) (hj : j < αs.length),
                g = (((gcPool q p ((αs[j]?).getD 0))[j * M' + i]?).getD (0, 0)).2 := by
            intro gs hgs g hg
            rcases List.mem_map.mp hgs with ⟨i, hi, rfl⟩
            rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
            exact ⟨i, List.mem_range.mp hi, j, List.mem_range.mp hj, rfl⟩
          have hgss_lt' : ∀ gs ∈ gss, ∀ g ∈ gs, g < st.eFirst.length := fun gs hgs g hg ↦ by
            obtain ⟨i, hi, j, hj, rfl⟩ := hgss_mem gs hgs g hg
            have hval := hpair_valid _ (hused_mem i hi j hj)
            simpa only [hval.2, getElem?_pos, Option.getD_some] using
              (hpool_eFirst _ hval.1 _ (List.getElem_mem hval.2)).1
          have hgss_virt' : ∀ gs ∈ gss, ∀ g ∈ gs, gcIsVirtual st g = true := fun gs hgs g hg ↦ by
            obtain ⟨i, hi, j, hj, rfl⟩ := hgss_mem gs hgs g hg
            have hval := hpair_valid _ (hused_mem i hi j hj)
            simpa only [hval.2, getElem?_pos, Option.getD_some] using
              (hpool_spec _ hval.1 _ (List.getElem_mem hval.2)).choose_spec.2.2.1
          have hgss_own' : ∀ gs (hgs : gs ∈ gss), ∀ g (hg : g ∈ gs),
              owner (st.eFirst[g]'(hgss_lt' gs hgs g hg)) = t := fun gs hgs g hg ↦ by
            obtain ⟨i, hi, j, hj, rfl⟩ := hgss_mem gs hgs g hg
            have hval := hpair_valid _ (hused_mem i hi j hj)
            obtain ⟨_, hfe0⟩ := hpool_eFirst _ hval.1 _ (List.getElem_mem hval.2)
            have hidx : (((gcPool q p ((αs[j]?).getD 0))[j * M' + i]?).getD (0, 0)).2 =
                ((gcPool q p ((αs[j]?).getD 0))[j * M' + i]'hval.2).2 := by simp [hval.2]
            rw [show st.eFirst[_]'(hgss_lt' _ hgs _ hg) = _ from by simpa only [hidx] using hfe0]
            exact (hpool_spec _ hval.1 _ (List.getElem_mem hval.2)).choose_spec.1
          have hrest_eq : restVerts = restPairs.map
              (fun pr ↦ (((gcPool q p pr.1)[pr.2]?).getD (0, 0)).1) := by
            simp only [restVerts, restPairs, List.map_flatMap]
            refine List.flatMap_congr fun α hα ↦ ?_
            have hlen := hpool_len α hα
            apply List.ext_getElem
            · simp only [List.length_map, List.length_take, List.length_drop, List.length_range]
              have : (Δ + 1) * M' = Δ * M' + M' := by ring
              omega
            · intro k hk1 hk2
              simp only [List.length_map, List.length_range] at hk2
              have hidx : Δ * M' + k < (gcPool q p α).length := by
                have : (Δ + 1) * M' = Δ * M' + M' := by ring
                omega
              simp [List.getElem_take, List.getElem_drop, hidx]
          have hused_eq : (gss.flatMap fun gs ↦
                gs.map fun g ↦ if hg : g < st.eFirst.length then st.eFirst[g]'hg else 0) =
              usedPairs.map (fun pr ↦ (((gcPool q p pr.1)[pr.2]?).getD (0, 0)).1) := by
            simp only [gss, usedPairs, List.flatMap_map, List.map_flatMap]
            refine List.flatMap_congr fun i hi ↦ ?_
            simp only [List.map_map]
            refine List.map_congr_left fun j hj ↦ ?_
            have hval := hpair_valid _ (hused_mem i (List.mem_range.mp hi) j (List.mem_range.mp hj))
            obtain ⟨hg0, hfe0⟩ := hpool_eFirst _ hval.1 _ (List.getElem_mem hval.2)
            simp only [Function.comp_apply, hval.2, getElem?_pos, Option.getD_some,
              dite_eq_left hg0]
            exact hfe0
          have hrest_lt' : ∀ r ∈ restVerts, r < st.vEdges.length := by
            intro r hr
            rw [hrest_eq] at hr
            rcases List.mem_map.mp hr with ⟨pr, hpr, rfl⟩
            have hval := hpair_valid pr (List.mem_append.mpr (Or.inr hpr))
            simp only [hval.2, getElem?_pos, Option.getD_some]
            exact (hpool_spec pr.1 hval.1 _ (List.getElem_mem hval.2)).choose
          have hpw_all : ((gss.flatMap fun gs ↦
                gs.map fun g ↦ if hg : g < st.eFirst.length then st.eFirst[g]'hg else 0) ++
              restVerts).Pairwise (fun a b ↦ ¬ (gcSimpleGraph st).Reachable a b) := by
            rw [hused_eq, hrest_eq, ← List.map_append, List.pairwise_map]
            refine hpairs_nodup.imp_of_mem fun {pr₁ pr₂} h1 h2 hne ↦ ?_
            have hv1 := hpair_valid pr₁ h1
            have hv2 := hpair_valid pr₂ h2
            simp only [hv1.2, hv2.2, getElem?_pos, Option.getD_some]
            exact hpool_disj hv1.1 hv2.1 hv1.2 hv2.2 hne
          obtain ⟨hcore1, hv_len1, he_len1, hslices1, hv_eq1, he_eq1, hs_sub1, hs_new1,
            hstar1, hpw1, hreach1⟩ := gcAddJoinedVertices_core_inv ih.core hgss_len' hgss_lt'
              hgss_virt' hgss_own' hrest_lt' hpw_all
          have hv_len1' : st1.vEdges.length = st.vEdges.length + gss.length := hv_len1
          have he_len1' : st.eFirst.length ≤ st1.eFirst.length := he_len1
          have hst'_graph : gcSimpleGraph st' = gcSimpleGraph st1 := by
            ext x y; simp only [gcSimpleGraph_adj_iff, st']
          have hst'_virt : ∀ e, gcIsVirtual st' e = gcIsVirtual st1 e := fun e ↦ by
            simp only [gcIsVirtual_def, st']
          refine ⟨howner'_eq ▸ gcStateCoreInv_with_slices hcore1, fun t' sl' hlook ↦ ?_⟩
          change gcLookupSlice st' t' = some sl' at hlook
          rw [gcLookupSlice_cons] at hlook
          by_cases htt' : t = t'
          · subst htt'
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
            subst hlook
            have hgss_length : gss.length = M' := by simp [gss]
            have hnewYs_get : ∀ α ∈ newSPrime,
                (newYs[α]?).getD [] = ((gcPool q p α).drop (Δ * M')).take M' := fun α hα ↦ by
              simp [newYs, hnewSPrime_lt α hα, hα]
            refine
              { sPrime_nodup := hnewSPrime_nodup, sPrime_lt := hnewSPrime_lt
                sPrime_len := by dsimp only [newSPrime]; simp; omega
                xs_len := by dsimp only [newXs, newSPrime]; simp [hM'_eq]
                xs_lt := fun x hx ↦ by
                  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
                  have hi' := List.mem_range.mp hi
                  exact ⟨by change st.vEdges.length + i < st1.vEdges.length; omega,
                    by rw [howner'_eq]; simp⟩
                ys_len := by simp [newYs]
                ys_bucket_len := fun α hα ↦ by
                  rw [hnewYs_get α hα, List.length_take, List.length_drop]
                  have hlen := hpool_len α hα
                  rw [hM'_eq] at hlen ⊢
                  have : (Δ + 1) * ((Δ + 1) * q) ^ (q - (sl.sPrime.length + 1)) =
                      Δ * ((Δ + 1) * q) ^ (q - (sl.sPrime.length + 1)) +
                        ((Δ + 1) * q) ^ (q - (sl.sPrime.length + 1)) := by ring
                  dsimp only [newSPrime]; simp only [List.length_cons]; omega
                ys_spec := fun α hα z hz ↦ by
                  rw [hnewYs_get α hα] at hz
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
                  have hkM : k < M' := by
                    rw [List.length_take] at hk; exact lt_of_lt_of_le hk (Nat.min_le_left _ _)
                  have hlen := hpool_len α hα
                  have hidx : Δ * M' + k < (gcPool q p α).length := by
                    have : (Δ + 1) * M' = Δ * M' + M' := by ring
                    omega
                  have hz_eq : (((gcPool q p α).drop (Δ * M')).take M')[k]'hk =
                      (gcPool q p α)[Δ * M' + k]'hidx := by
                    simp [List.getElem_take, List.getElem_drop]
                  rw [hz_eq]
                  obtain ⟨hzlt, hown, hinc, hvirt, hev⟩ :=
                    hpool_spec α hα _ (List.getElem_mem hidx)
                  have hzlt' : ((gcPool q p α)[Δ * M' + k]'hidx).1 < st'.vEdges.length := by
                    change _ < st1.vEdges.length; omega
                  refine ⟨hzlt', by rw [howner'_eq]; simp [hzlt, hown],
                    by rw [hv_eq1 _ hzlt hzlt']; exact hinc, ?_, hev⟩
                  rw [gcIsVirtual_eq_true_iff]
                  intro w hw
                  by_cases hw_old : (((gcPool q p α)[Δ * M' + k]'hidx).2, w) ∈ st.eSecond
                  · exact (gcIsVirtual_eq_true_iff st _).mp hvirt w hw_old
                  · obtain ⟨gs, hgs, hmem_gs⟩ := hs_new1 _ hw hw_old
                    simp only [gss, List.mem_map, List.mem_range] at hgs
                    rcases hgs with ⟨i, hi, rfl⟩
                    simp only [List.mem_map, List.mem_range] at hmem_gs
                    rcases hmem_gs with ⟨j, hj, he_eq⟩
                    have hval_u := hpair_valid _ (hused_mem i hi j hj)
                    have he_eq' : ((gcPool q p ((αs[j]?).getD 0))[j * M' + i]'hval_u.2).2 =
                        ((gcPool q p α)[Δ * M' + k]'hidx).2 := by simpa [hval_u.2] using he_eq
                    obtain ⟨_, hfe1⟩ := hpool_eFirst _ hval_u.1 _ (List.getElem_mem hval_u.2)
                    obtain ⟨_, hfe2⟩ := hpool_eFirst α hα _ (List.getElem_mem hidx)
                    have hv_eq_u : ((gcPool q p ((αs[j]?).getD 0))[j * M' + i]'hval_u.2).1 =
                        ((gcPool q p α)[Δ * M' + k]'hidx).1 := by rw [← hfe1, ← hfe2]; congr 1
                    have hne_pr : ((αs[j]?).getD 0, j * M' + i) ≠ (α, Δ * M' + k) := fun hpr ↦ by
                      have hjΔ : j + 1 ≤ Δ := by
                        change j < (badTab (subsetCode q newSPrime)).length at hj; omega
                      have h1' : (j + 1) * M' ≤ Δ * M' := Nat.mul_le_mul_right M' hjΔ
                      have h2' : (j + 1) * M' = j * M' + M' := by ring
                      have := (Prod.mk.inj hpr).2; omega
                    exact hpool_disj hval_u.1 hα hval_u.2 hidx hne_pr
                      (hv_eq_u ▸ SimpleGraph.Reachable.refl _)
                active_disj := by
                  rw [gcSliceActiveVerts_def, hst'_graph]
                  have hact_eq :
                      newXs ++ (newSPrime.flatMap fun α ↦ ((newYs[α]?).getD []).map Prod.fst) =
                      (List.range gss.length).map (st.vEdges.length + ·) ++ restVerts := by
                    congr 1
                    · simp [newXs, hgss_length]
                    · exact List.flatMap_congr fun α hα ↦ by rw [hnewYs_get α hα]
                  rw [hact_eq]; exact hpw1
                xs_star := fun x hx ↦ by
                  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
                  have hi' := List.mem_range.mp hi
                  have hi_gss : i < gss.length := by rw [hgss_length]; exact hi'
                  have hxv : st.vEdges.length + i < st'.vEdges.length := by
                    change st.vEdges.length + i < st1.vEdges.length; omega
                  refine ⟨hxv, fun hemp ↦ by simp [newSPrime] at hemp, fun _ ↦ ?_⟩
                  obtain ⟨hp1, hp2⟩ := hstar1 i hi_gss hxv
                  have hgsi_len : (gss[i]'hi_gss).length = αs.length := by simp [gss]
                  refine ⟨fun j hj ↦ ?_, fun j hj hge ↦ ?_⟩
                  · have hj_α : j < αs.length := hj
                    have hj_g : j < (gss[i]'hi_gss).length := by omega
                    obtain ⟨hjv, hval, hsec⟩ := hp1 j hj_g
                    have hg_eq : (gss[i]'hi_gss)[j]'hj_g =
                        (((gcPool q p ((αs[j]?).getD 0))[j * M' + i]?).getD (0, 0)).2 := by
                      simp [gss]
                    have hval_u := hpair_valid _ (hused_mem i hi' j hj_α)
                    have hα_get : (αs[j]?).getD 0 = αs[j]'hj_α := by simp [hj_α]
                    have hg_eq' : (st'.vEdges[st.vEdges.length + i]'hxv)[j]'hjv =
                        ((gcPool q p ((αs[j]?).getD 0))[j * M' + i]'hval_u.2).2 := by
                      rw [hval, hg_eq]; simp [hval_u.2]
                    obtain ⟨hg0, hfe0⟩ := hpool_eFirst _ hval_u.1 _ (List.getElem_mem hval_u.2)
                    dsimp only at hg0
                    have hg' : (st'.vEdges[st.vEdges.length + i]'hxv)[j]'hjv <
                        st'.eFirst.length := by
                      rw [hg_eq']; change _ < st1.eFirst.length; omega
                    refine ⟨hjv, hg', hval.symm ▸ hsec, ?_⟩
                    have hfe' : st'.eFirst[(st'.vEdges[st.vEdges.length + i]'hxv)[j]'hjv]'hg' =
                        ((gcPool q p ((αs[j]?).getD 0))[j * M' + i]'hval_u.2).1 := by
                      rw [he_eq1 _ (by rw [hg_eq']; exact hg0) hg']
                      simpa only [hg_eq'] using hfe0
                    rw [hfe', hg_eq']
                    have hev :=
                      (hpool_spec _ hval_u.1 _ (List.getElem_mem hval_u.2)).choose_spec.2.2.2
                    simpa only [hα_get] using hev
                  · rw [hst'_virt]
                    exact hp2 j hj (by change αs.length ≤ j at hge; omega) }
          · rw [beq_false_of_ne htt'] at hlook
            simp only [Bool.false_eq_true, ↓reduceIte] at hlook
            have hlook_old : gcLookupSlice st t' = some sl' := by
              rw [gcLookupSlice_def] at hlook ⊢; rwa [hslices1] at hlook
            exact gcSliceInv_lift_other ih.core (ih.slice_inv t' sl' hlook_old) (Ne.symm htt')
              (by change st.vEdges.length ≤ st1.vEdges.length; omega) he_len1
              (fun v hv ↦ hv_eq1 v hv _) (fun e he ↦ he_eq1 e he _) hs_sub1
              (fun p hp hnot ↦ by
                obtain ⟨gs, hgs, hg⟩ := hs_new1 p hp hnot
                exact ⟨hgss_lt' gs hgs p.1 hg, hgss_own' gs hgs p.1 hg⟩)
              howner_same (fun x y hx hy hox ↦ by rw [hst'_graph]; exact hreach1 x y hx hy hox)
        · simp only [htrig, Bool.false_eq_true, ↓reduceIte]
          exact gcStateInv_owner_congr ih howner_same


end Papers.arxiv_2208_06689
