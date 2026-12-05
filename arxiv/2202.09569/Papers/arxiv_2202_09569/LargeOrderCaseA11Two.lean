/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.LargeOrderStructure

/-!
# Theorem 1.5 (`n ≥ t + 2`): Elimination of `|A₁| ≥ 3, |A₁₁| = 2`

Proves Case 1 (`|A₁₁| = 2`) under `3 ≤ |A₁|` of Theorem 1.5 (`n ≥ t + 2`) in Zhang–Lou
(`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.false_of_card_nearApexA11_eq_two`

## Source correspondence

Corresponds to Case 1 (`|A₁₁| = 2`) of `thm::1.5` (`n ≥ t + 2`) in
`main.tex` (`main.tex:653-726`).

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section CaseA11EqTwo

/-- **Theorem 1.5 (`n ≥ t + 2`, Case 1 `|A₁₁| = 2`)** (`thm::1.5`, `main.tex:653-726`): if
`3 ≤ |A₁|`, then `|A₁₁| = 2` is impossible. -/
theorem false_of_card_nearApexA11_eq_two {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) (hA1_ge3 : 3 ≤ (nearApexA1 G t u).card)
    (hA11_eq2 : (nearApexA11 G t u).card = 2) :
    False := by
  classical
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  obtain ⟨h2_sec, _⟩ := two_le_card_secondNbrs ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
  obtain ⟨v₁, hv₁_11, v₂, hv₂_11, hv12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (nearApexA11 G t u).card)
  have hA11_eq : nearApexA11 G t u = {v₁, v₂} :=
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv₁_11
      · rw [Finset.mem_singleton.mp hy]; exact hv₂_11)
      (by rw [Finset.card_pair hv12, hA11_eq2])).symm
  have ⟨ht4, hv₁_deg⟩ := four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA hv₁_11
  have ⟨_, hv₂_deg⟩ := four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA hv₂_11
  have hv₁A1 : v₁ ∈ nearApexA1 G t u := (mem_nearApexA11.mp hv₁_11).1
  have hv₂A1 : v₂ ∈ nearApexA1 G t u := (mem_nearApexA11.mp hv₂_11).1
  have hv₁A : v₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₁).mpr (mem_nearApexA1.mp hv₁A1).1
  have hv₂A : v₂ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₂).mpr (mem_nearApexA1.mp hv₂A1).1
  have exists_nonNbr_A10 : ∀ {v : V}, v ∈ nearApexA11 G t u →
      ∃ v_o ∈ nearApexA10 G t u, ¬ G.Adj v v_o := by
    intro v hv
    by_contra! hall
    have hv_mem := mem_nearApexA11.mp hv
    have hvA : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv_mem.1).1
    have hsub : ((G.neighborFinset u).erase v) \ nearApexA11 G t u ⊆
        (G.neighborFinset u).filter (G.Adj v) := by
      intro y hy
      obtain ⟨hy_er, hy_not11⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hyv, hyA⟩ := Finset.mem_erase.mp hy_er
      refine Finset.mem_filter.mpr ⟨hyA, ?_⟩
      rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at hyA
      rcases hyA with hy0 | hy1
      · exact (adj_of_mem_nearApexA0 huA hy0 hvA hyv.symm).symm
      · rw [← nearApexA10_union_nearApexA11 G t u, Finset.mem_union] at hy1
        exact hall y (hy1.resolve_right hy_not11)
    have hcard_diff : (((G.neighborFinset u).erase v) \ nearApexA11 G t u).card ≥ t - 3 := by
      have h1 : (((G.neighborFinset u).erase v) ∩ nearApexA11 G t u).card ≤ 1 := by
        have hsub1 : ((G.neighborFinset u).erase v) ∩ nearApexA11 G t u ⊆
            (nearApexA11 G t u).erase v := fun y hy ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp hy).1).1,
            (Finset.mem_inter.mp hy).2⟩
        exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_erase_of_mem hv, hA11_eq2])
      have := Finset.card_sdiff_add_card_inter ((G.neighborFinset u).erase v) (nearApexA11 G t u)
      rw [Finset.card_erase_of_mem hvA, huA] at this
      omega
    have hle := Finset.card_le_card hsub
    have hle2 := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hv_mem.1
    exact hv_mem.2 (by omega)
  obtain ⟨v₁o, hv₁o_10, hnv₁⟩ := exists_nonNbr_A10 hv₁_11
  obtain ⟨v₂o, hv₂o_10, hnv₂⟩ := exists_nonNbr_A10 hv₂_11
  have hv₁₂o_ne : v₁o ≠ v₂o := fun h ↦ by
    subst h
    obtain ⟨h1, _⟩ := card_filter_not_adj_nearApexA11_eq_one ht hn hcard hconn hfree hmax
      hx_pos hx_eig hu_max hA1_ge3 hv₁o_10
    have h12 : ({v₁, v₂} : Finset V) ⊆ (nearApexA11 G t u).filter (fun y ↦ ¬ G.Adj v₁o y) :=
      fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_filter.mpr ⟨hv₁_11, fun h ↦ hnv₁ h.symm⟩
        · rw [Finset.mem_singleton.mp hy]
          exact Finset.mem_filter.mpr ⟨hv₂_11, fun h ↦ hnv₂ h.symm⟩
    have := Finset.card_le_card h12
    rw [Finset.card_pair hv12] at this
    omega
  have ht5 : 5 ≤ t := by
    have hsub4 : ({v₁, v₂, v₁o, v₂o} : Finset V) ⊆ G.neighborFinset u := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hv₁A
      · exact hv₂A
      · exact (G.mem_neighborFinset u _).mpr (mem_nearApexA1.mp (mem_nearApexA10.mp hv₁o_10).1).1
      · exact (G.mem_neighborFinset u _).mpr (mem_nearApexA1.mp (mem_nearApexA10.mp hv₂o_10).1).1
    have h1o_1 : v₁o ≠ v₁ := fun h ↦
      Finset.disjoint_left.mp (disjoint_nearApexA10_nearApexA11 G t u) hv₁o_10 (h ▸ hv₁_11)
    have h1o_2 : v₁o ≠ v₂ := fun h ↦
      Finset.disjoint_left.mp (disjoint_nearApexA10_nearApexA11 G t u) hv₁o_10 (h ▸ hv₂_11)
    have h2o_1 : v₂o ≠ v₁ := fun h ↦
      Finset.disjoint_left.mp (disjoint_nearApexA10_nearApexA11 G t u) hv₂o_10 (h ▸ hv₁_11)
    have h2o_2 : v₂o ≠ v₂ := fun h ↦
      Finset.disjoint_left.mp (disjoint_nearApexA10_nearApexA11 G t u) hv₂o_10 (h ▸ hv₂_11)
    have hcard4 : ({v₁, v₂, v₁o, v₂o} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv12, h1o_1.symm, h2o_1.symm]),
        Finset.card_insert_of_notMem (by simp [h1o_2.symm, h2o_2.symm]),
        Finset.card_pair hv₁₂o_ne]
    have := Finset.card_le_card hsub4
    omega
  have card_inter_A_le_sub_two : ∀ {w : V}, w ∈ outerVerts G u →
      (G.neighborFinset w ∩ G.neighborFinset u).card ≤ t - 2 := fun {w} hwB ↦ by
    obtain ⟨w', hw'_sec, hw'_ne⟩ := Finset.exists_mem_ne h2_sec w
    obtain ⟨hw'B, a', ha'A, ha'w'⟩ := mem_secondNbrs.mp hw'_sec
    have hnw_a' : ¬ G.Adj w a' := fun hwa' ↦ by
      have hsub2 : ({w, w'} : Finset V) ⊆ G.neighborFinset a' ∩ outerVerts G u := fun b hb ↦ by
        rcases Finset.mem_insert.mp hb with hbw | hb
        · rw [hbw]; exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset a' w).mpr hwa'.symm, hwB⟩
        · rw [Finset.mem_singleton.mp hb]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a' w').mpr ha'w', hw'B⟩
      have := (Finset.card_le_card hsub2).trans
        (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha'A)
      rw [Finset.card_pair hw'_ne.symm] at this
      omega
    have hsub : G.neighborFinset w ∩ G.neighborFinset u ⊆ (G.neighborFinset u).erase a' :=
      fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦
        hnw_a' (h ▸ (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hy).1),
        (Finset.mem_inter.mp hy).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha'A, huA] at hle
    exact hle
  obtain ⟨z, hz_max, hz_deg⟩ := exists_merrisMax_degree_eq ht (by omega) hcard hconn hfree hmax
  have hlt_mer := lt_merrisVertexBound_of_extremal ht hn hcard hconn hmax hz_max
  rcases mem_apex_trichotomy G u z with hzu | hzA | hzB
  · exact merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer hv12
      (hzu ▸ (G.mem_neighborFinset u v₁).mp hv₁A) (hzu ▸ (G.mem_neighborFinset u v₂).mp hv₂A)
      hv₁_deg hv₂_deg
  · by_cases hzA0 : z ∈ nearApexA0 G t u
    · have hz1 : v₁ ≠ z := fun h ↦ Finset.disjoint_left.mp
        (disjoint_nearApexA0_nearApexA1 G t u) hzA0 (h ▸ hv₁A1)
      have hz2 : v₂ ≠ z := fun h ↦ Finset.disjoint_left.mp
        (disjoint_nearApexA0_nearApexA1 G t u) hzA0 (h ▸ hv₂A1)
      exact merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer hv12
        (adj_of_mem_nearApexA0 huA hzA0 hv₁A hz1) (adj_of_mem_nearApexA0 huA hzA0 hv₂A hz2)
        hv₁_deg hv₂_deg
    · by_cases hz10 : z ∈ nearApexA10 G t u
      · obtain ⟨hz_dA, hz_dB⟩ :=
          degree_eq_sub_one_of_mem_A1 hfree huA (mem_nearApexA10.mp hz10).1 hz_deg
        obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hz_dB
        have hw₁_in : w₁ ∈ G.neighborFinset z ∩ outerVerts G u :=
          hw₁_eq ▸ Finset.mem_singleton_self w₁
        have hzw₁ : G.Adj z w₁ := (G.mem_neighborFinset z w₁).mp (Finset.mem_inter.mp hw₁_in).1
        have hw₁B : w₁ ∈ outerVerts G u := (Finset.mem_inter.mp hw₁_in).2
        have hw₁_sec : w₁ ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hw₁B, z, hzA, hzw₁⟩
        obtain ⟨h1_non, hfilt_z⟩ := card_filter_not_adj_nearApexA11_eq_one ht hn hcard hconn
          hfree hmax hx_pos hx_eig hu_max hA1_ge3 hz10
        obtain ⟨v_miss, hv_miss_mem⟩ := Finset.card_eq_one.mp h1_non
        have hv_miss_in : v_miss ∈ (nearApexA11 G t u).filter (fun y ↦ ¬ G.Adj z y) :=
          hv_miss_mem ▸ Finset.mem_singleton_self v_miss
        have hmiss_11 : v_miss ∈ nearApexA11 G t u := (Finset.mem_filter.mp hv_miss_in).1
        obtain ⟨v_hit, hv_hit_11, hhit_ne⟩ : ∃ v_hit ∈ nearApexA11 G t u, v_hit ≠ v_miss := by
          rw [hA11_eq, Finset.mem_insert, Finset.mem_singleton] at hmiss_11
          rcases hmiss_11 with rfl | rfl
          · exact ⟨v₂, hv₂_11, hv12.symm⟩
          · exact ⟨v₁, hv₁_11, hv12⟩
        have hhitA1 : v_hit ∈ nearApexA1 G t u := (mem_nearApexA11.mp hv_hit_11).1
        have hhitA : v_hit ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v_hit).mpr (mem_nearApexA1.mp hhitA1).1
        have hmissA : v_miss ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v_miss).mpr
            (mem_nearApexA1.mp (mem_nearApexA11.mp hmiss_11).1).1
        have hz_ne_hit : z ≠ v_hit := fun h ↦ by
          subst h
          exact Finset.disjoint_left.mp (disjoint_nearApexA10_nearApexA11 G t u) hz10 hv_hit_11
        have hzhit : G.Adj z v_hit := by
          have hmem : v_hit ∈ ((G.neighborFinset u).erase z).erase v_miss :=
            Finset.mem_erase.mpr ⟨hhit_ne, Finset.mem_erase.mpr ⟨hz_ne_hit.symm, hhitA⟩⟩
          rw [← hfilt_z v_miss hv_miss_in, Finset.mem_filter] at hmem; exact hmem.2
        have hv_hit_deg : G.degree v_hit ≤ t - 2 :=
          (four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA hv_hit_11).2
        have hw₁_deg : G.degree w₁ = t - 1 := by
          by_contra! hne
          have hle := degree_le_sub_one_of_isStarMinorFree hfree w₁
          exact merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer
            (ne_of_mem_outerVerts_of_mem_neighborFinset hhitA hw₁B) hzhit hzw₁
            hv_hit_deg (by omega)
        have hw₁_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hw₁B).2 hw₁_sec
        have hw₁_sub : G.neighborFinset w₁ ⊆
            (G.neighborFinset w₁ ∩ G.neighborFinset u) ∪ (G.neighborFinset w₁ ∩ outerVerts G u) :=
          fun y hy ↦ by
            rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
            · exact absurd (hyu ▸ (G.mem_neighborFinset w₁ y).mp hy).symm (mem_outerVerts.mp hw₁B).2
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
        have hw₁_un := (Finset.card_le_card hw₁_sub).trans (Finset.card_union_le _ _)
        rw [card_neighborFinset_eq_degree, hw₁_deg] at hw₁_un
        have hw₁_A_le := card_inter_A_le_sub_two hw₁B
        have hw₁_B_card : (G.neighborFinset w₁ ∩ outerVerts G u).card = 1 := by omega
        obtain ⟨w₁o, hw₁o_eq⟩ := Finset.card_eq_one.mp hw₁_B_card
        have hw₁o_in : w₁o ∈ G.neighborFinset w₁ ∩ outerVerts G u :=
          hw₁o_eq ▸ Finset.mem_singleton_self w₁o
        have hw₁w₁o : G.Adj w₁ w₁o :=
          (G.mem_neighborFinset w₁ w₁o).mp (Finset.mem_inter.mp hw₁o_in).1
        have hw₁oB : w₁o ∈ outerVerts G u := (Finset.mem_inter.mp hw₁o_in).2
        have hw₁o_ne : w₁ ≠ w₁o := G.ne_of_adj hw₁w₁o
        have hw₁_A_card : (G.neighborFinset w₁ ∩ G.neighborFinset u).card = t - 2 := by omega
        have hmiss_sdiff :
            (G.neighborFinset u \ (G.neighborFinset w₁ ∩ G.neighborFinset u)).card = 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, huA, hw₁_A_card]; omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hmiss_sdiff
        have hw₁_all : ∀ y ∈ (G.neighborFinset u).erase a, G.Adj w₁ y := fun y hy ↦ by
          by_contra hny
          have hyA := (Finset.mem_erase.mp hy).2
          have hy_in : y ∈ G.neighborFinset u \ (G.neighborFinset w₁ ∩ G.neighborFinset u) :=
            Finset.mem_sdiff.mpr ⟨hyA, fun h ↦ hny ((G.mem_neighborFinset w₁ y).mp
              (Finset.mem_inter.mp h).1)⟩
          rw [ha_eq, Finset.mem_singleton] at hy_in
          exact (Finset.mem_erase.mp hy).1 hy_in
        have ha_eq_miss : a = v_miss := by
          by_contra hne_am
          refine false_of_double_star_cover hfree huA ⟨z, hzA⟩ hw₁B hw₁oB hw₁o_ne hzw₁
            fun y hy ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
          rcases hy with hyu | hyw₁ | hyw₁o | hyA
          · rw [hyu]; exact Or.inl ((G.mem_neighborFinset u z).mp hzA).symm
          · rw [hyw₁]; exact Or.inl hzw₁
          · rw [hyw₁o]; exact Or.inr hw₁w₁o
          · by_cases hyz : y = z
            · rw [hyz]; exact Or.inr hzw₁.symm
            · by_cases hym : y = v_miss
              · rw [hym]
                exact Or.inr (hw₁_all v_miss (Finset.mem_erase.mpr ⟨Ne.symm hne_am, hmissA⟩))
              · have hmem : y ∈ ((G.neighborFinset u).erase z).erase v_miss :=
                  Finset.mem_erase.mpr ⟨hym, Finset.mem_erase.mpr
                    ⟨hyz, (G.mem_neighborFinset u y).mpr hyA⟩⟩
                rw [← hfilt_z v_miss hv_miss_in, Finset.mem_filter] at hmem
                exact Or.inl hmem.2
        subst a
        obtain ⟨vo_hit, hvo_hit_10, hnvo⟩ := exists_nonNbr_A10 hv_hit_11
        have hvo_A1 : vo_hit ∈ nearApexA1 G t u := (mem_nearApexA10.mp hvo_hit_10).1
        have hvo_A : vo_hit ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u vo_hit).mpr (mem_nearApexA1.mp hvo_A1).1
        have hvo_ne_miss : vo_hit ≠ v_miss := fun h ↦ by
          subst h; exact Finset.disjoint_left.mp (disjoint_nearApexA10_nearApexA11 G t u)
            hvo_hit_10 hmiss_11
        have hvo_w1 : G.Adj vo_hit w₁ := (hw₁_all vo_hit
          (Finset.mem_erase.mpr ⟨hvo_ne_miss, hvo_A⟩)).symm
        obtain ⟨_, hfilt_vo⟩ := card_filter_not_adj_nearApexA11_eq_one ht hn hcard hconn
          hfree hmax hx_pos hx_eig hu_max hA1_ge3 hvo_hit_10
        have hvo_miss : v_hit ∈ (nearApexA11 G t u).filter (fun y ↦ ¬ G.Adj vo_hit y) :=
          Finset.mem_filter.mpr ⟨hv_hit_11, fun h ↦ hnvo h.symm⟩
        refine false_of_double_star_cover hfree huA ⟨vo_hit, hvo_A⟩ hw₁B hw₁oB hw₁o_ne hvo_w1
          fun y hy ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
        rcases hy with hyu | hyw₁ | hyw₁o | hyA
        · rw [hyu]; exact Or.inl ((G.mem_neighborFinset u vo_hit).mp hvo_A).symm
        · rw [hyw₁]; exact Or.inl hvo_w1
        · rw [hyw₁o]; exact Or.inr hw₁w₁o
        · by_cases hyvo : y = vo_hit
          · rw [hyvo]; exact Or.inr hvo_w1.symm
          · by_cases hyhit : y = v_hit
            · rw [hyhit]; exact Or.inr (hw₁_all v_hit (Finset.mem_erase.mpr ⟨hhit_ne, hhitA⟩))
            · have hmem : y ∈ ((G.neighborFinset u).erase vo_hit).erase v_hit :=
                Finset.mem_erase.mpr ⟨hyhit, Finset.mem_erase.mpr
                  ⟨hyvo, (G.mem_neighborFinset u y).mpr hyA⟩⟩
              rw [← hfilt_vo v_hit hvo_miss, Finset.mem_filter] at hmem
              exact Or.inl hmem.2
      · have hz11 : z ∈ nearApexA11 G t u := by
          rw [mem_nearApexA11]
          refine ⟨by rw [nearApexA1_def, Finset.mem_sdiff]; exact ⟨hzA, hzA0⟩, fun h ↦ hz10 ?_⟩
          rw [mem_nearApexA10]
          exact ⟨by rw [nearApexA1_def, Finset.mem_sdiff]; exact ⟨hzA, hzA0⟩, h⟩
        have := (four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA hz11).2
        omega
  · have hz_sec : z ∈ secondNbrs G u := by
      by_contra hz_not
      have := degree_outerVert_le_two_of_notMem_secondNbrs hconn hfree huA hzB hz_not
      omega
    have hz_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hzB).2 hz_sec
    have hz_sub : G.neighborFinset z ⊆
        (G.neighborFinset z ∩ G.neighborFinset u) ∪ (G.neighborFinset z ∩ outerVerts G u) := by
      intro y hy
      rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
      · exact absurd (hyu ▸ (G.mem_neighborFinset z y).mp hy).symm (mem_outerVerts.mp hzB).2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
    have hcard_un := (Finset.card_le_card hz_sub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree, hz_deg] at hcard_un
    have hz_A_le := card_inter_A_le_sub_two hzB
    have hz_B_eq1 : (G.neighborFinset z ∩ outerVerts G u).card = 1 := by omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hz_B_eq1
    have hw_in : w ∈ G.neighborFinset z ∩ outerVerts G u := hw_eq ▸ Finset.mem_singleton_self w
    have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw_in).1
    have hwB : w ∈ outerVerts G u := (Finset.mem_inter.mp hw_in).2
    have hw_deg_le : G.degree w ≤ 2 := by
      by_cases hw_sec : w ∈ secondNbrs G u
      · have hw_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hwB).2 hw_sec
        have hz_A_card : (G.neighborFinset z ∩ G.neighborFinset u).card = t - 2 := by omega
        have hw_sub : G.neighborFinset w ⊆
            (G.neighborFinset w ∩ G.neighborFinset u) ∪ (G.neighborFinset w ∩ outerVerts G u) := by
          intro y hy
          rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
          · exact absurd (hyu ▸ (G.mem_neighborFinset w y).mp hy).symm (mem_outerVerts.mp hwB).2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
        have hw_A_sub : G.neighborFinset w ∩ G.neighborFinset u ⊆
            G.neighborFinset u \ (G.neighborFinset z ∩ G.neighborFinset u) := fun y hy ↦ by
          rw [Finset.mem_inter, mem_neighborFinset] at hy
          refine Finset.mem_sdiff.mpr ⟨hy.2, fun h ↦ ?_⟩
          have hyz : G.Adj y z := ((G.mem_neighborFinset z y).mp (Finset.mem_inter.mp h).1).symm
          have hsub2 : ({w, z} : Finset V) ⊆ G.neighborFinset y ∩ outerVerts G u := fun b hb ↦ by
            rcases Finset.mem_insert.mp hb with hbw | hb
            · rw [hbw]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y w).mpr hy.1.symm, hwB⟩
            · rw [Finset.mem_singleton.mp hb]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz, hzB⟩
          have := (Finset.card_le_card hsub2).trans
            (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA hy.2)
          rw [Finset.card_pair (G.ne_of_adj hzw).symm] at this
          omega
        have hw_A_card : (G.neighborFinset w ∩ G.neighborFinset u).card ≤ 1 := by
          have := Finset.card_le_card hw_A_sub
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, huA, hz_A_card] at this
          omega
        have := (Finset.card_le_card hw_sub).trans (Finset.card_union_le _ _)
        rw [card_neighborFinset_eq_degree] at this
        omega
      · exact degree_outerVert_le_two_of_notMem_secondNbrs hconn hfree huA hwB hw_sec
    have hz_hit_11 : ∃ v ∈ nearApexA11 G t u, G.Adj z v := by
      by_contra! hnot
      have hsub_sdiff : ({v₁, v₂} : Finset V) ⊆
          G.neighborFinset u \ (G.neighborFinset z ∩ G.neighborFinset u) := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with hy1 | hy
        · rw [hy1]; exact Finset.mem_sdiff.mpr ⟨hv₁A, fun h ↦
            hnot v₁ hv₁_11 ((G.mem_neighborFinset z v₁).mp (Finset.mem_inter.mp h).1)⟩
        · rw [Finset.mem_singleton.mp hy]
          exact Finset.mem_sdiff.mpr ⟨hv₂A, fun h ↦
            hnot v₂ hv₂_11 ((G.mem_neighborFinset z v₂).mp (Finset.mem_inter.mp h).1)⟩
      have hcard_sdiff := Finset.card_le_card hsub_sdiff
      rw [Finset.card_pair hv12, Finset.card_sdiff_of_subset Finset.inter_subset_right,
        huA] at hcard_sdiff
      omega
    obtain ⟨v_hit, hv_hit_11, hzhit⟩ := hz_hit_11
    have hv_hitA : v_hit ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v_hit).mpr (mem_nearApexA1.mp (mem_nearApexA11.mp hv_hit_11).1).1
    exact merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer
      (ne_of_mem_outerVerts_of_mem_neighborFinset hv_hitA hwB) hzhit hzw
      (four_le_and_degree_le_sub_two_of_mem_nearApexA11 hfree huA hv_hit_11).2 (by omega)

end CaseA11EqTwo

end Papers.arxiv_2202_09569
