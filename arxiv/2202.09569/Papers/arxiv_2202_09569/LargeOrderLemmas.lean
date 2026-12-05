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

public import Papers.arxiv_2202_09569.Lemma35Prime
public import Papers.arxiv_2202_09569.Lemma36Cases

/-!
# Lemma 3.6: Unique Outer Neighbor for Vertices in `A₁`

This module completes **Lemma 3.6** (`lem::3.6`) of Zhang–Lou (`arXiv:2202.09569`) under
standard Lean axioms: for `t ≥ 3`, `n ≥ t + 2`, any connected `n`-vertex `K_{1,t}`-minor-free
Q-index maximizer `G`, any Perron-maximum vertex `u*`, and every `v ∈ A₁`, `d_B(v) = 1`.

## Main declarations

- `Papers.arxiv_2202_09569.card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1`
  (**Lemma 3.6**, `lem::3.6`)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `lem::3.6` (`main.tex:461-548`):
  `card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1`.

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section Lemma36

/-- **Lemma 3.6** (`lem::3.6`, `main.tex:461-548`): for `t ≥ 3`, `n ≥ t + 2`, any connected
`n`-vertex `K_{1,t}`-minor-free Q-index maximizer `G`, any Perron-maximum vertex `u*`, and every
`v ∈ nearApexA1 G t u*`, `(G.neighborFinset v ∩ outerVerts G u*).card = 1`. -/
theorem card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1 {V : Type*} [Fintype V]
    [DecidableEq V] {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hn : t + 2 ≤ n) (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) {v : V} (hv : v ∈ nearApexA1 G t u) :
    (G.neighborFinset v ∩ outerVerts G u).card = 1 := by
  classical
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  have hvA : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv).1
  have hle1 := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA hvA
  by_contra! hne1
  have hv₀_not_B : (G.neighborFinset v ∩ outerVerts G u).card = 0 := by omega
  obtain ⟨h2_sec, _⟩ := two_le_card_secondNbrs ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
  by_cases ht3 : t = 3
  · have hle_er := card_secondNbrs_le_card_nearApexA1_erase hfree huA hv₀_not_B
    have hsub_A : nearApexA1 G t u ⊆ G.neighborFinset u := fun y hy ↦
      (G.mem_neighborFinset u y).mpr (mem_nearApexA1.mp hy).1
    have hcard_A1 : (nearApexA1 G t u).card ≤ 2 := by
      have := Finset.card_le_card hsub_A; omega
    rw [Finset.card_erase_of_mem hv] at hle_er
    omega
  · have ht4 : 4 ≤ t := by omega
    let B := outerVerts G u
    have hB_deg : ∀ w ∈ B, G.degree w ≤ t - 2 := fun w hw ↦ by
      by_cases hw2 : w ∈ secondNbrs G u
      · by_contra! hgt
        have hw_deg : G.degree w = t - 1 := by
          have := degree_le_sub_one_of_isStarMinorFree hfree w; omega
        have hw_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hw).2 hw2
        have hw_sub : G.neighborFinset w ⊆
            (G.neighborFinset w ∩ G.neighborFinset u) ∪ (G.neighborFinset w ∩ B) := fun y hy ↦ by
          rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
          · exact absurd (hyu ▸ (G.mem_neighborFinset w y).mp hy).symm (mem_outerVerts.mp hw).2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
        have hcard_un := (Finset.card_le_card hw_sub).trans (Finset.card_union_le _ _)
        rw [card_neighborFinset_eq_degree, hw_deg] at hcard_un
        dsimp only [B] at hcard_un
        have hnwv : v ∉ G.neighborFinset w := fun h ↦ by
          have : w ∈ G.neighborFinset v ∩ B := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp h).symm, hw⟩
          rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
        have hsub_er : G.neighborFinset w ∩ G.neighborFinset u ⊆ (G.neighborFinset u).erase v :=
          fun y hy ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hnwv (h ▸ (Finset.mem_inter.mp hy).1), (Finset.mem_inter.mp hy).2⟩
        have hcard_er : ((G.neighborFinset u).erase v).card = t - 2 := by
          rw [Finset.card_erase_of_mem hvA, huA]; omega
        have heq_er : G.neighborFinset w ∩ G.neighborFinset u = (G.neighborFinset u).erase v :=
          Finset.eq_of_subset_of_card_le hsub_er (by omega)
        obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := Finset.exists_mem_ne h2_sec w
        obtain ⟨hw₂B, a, haA, haw₂⟩ := mem_secondNbrs.mp hw₂_mem
        have hav : a ≠ v := fun h ↦ by
          have : w₂ ∈ G.neighborFinset v ∩ B := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v w₂).mpr (h ▸ haw₂), hw₂B⟩
          rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
        have ha_mem : a ∈ G.neighborFinset w ∩ G.neighborFinset u := by
          rw [heq_er]; exact Finset.mem_erase.mpr ⟨hav, haA⟩
        have haw : G.Adj a w := ((G.mem_neighborFinset w a).mp (Finset.mem_inter.mp ha_mem).1).symm
        have hsub2 : ({w, w₂} : Finset V) ⊆ G.neighborFinset a ∩ B := fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with hyw | hy
          · rw [hyw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr haw, hw⟩
          · rw [Finset.mem_singleton.mp hy]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w₂).mpr haw₂, hw₂B⟩
        have hle_a1 := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA haA
        have := (Finset.card_le_card hsub2).trans hle_a1
        rw [Finset.card_pair hw₂_ne.symm] at this
        omega
      · exact (degree_outerVert_le_two_of_notMem_secondNbrs hconn hfree huA hw hw2).trans
          (by omega)
    have hv_deg_le : G.degree v ≤ t - 2 :=
      degree_le_sub_two_of_mem_A1_inter_empty huA hv hv₀_not_B
    obtain ⟨z, hz_max, hz_deg⟩ := exists_merrisMax_degree_eq ht (by omega) hcard hconn hfree hmax
    have hlt_mer := lt_merrisVertexBound_of_extremal ht hn hcard hconn hmax hz_max
    have case1_or_u : (∀ y ∈ G.neighborFinset u, y ∈ nearApexA1 G t u → G.Adj z y) → False :=
      fun hz_adj ↦ by
        have hz_v : G.Adj z v := hz_adj v hvA hv
        have hv_deg : G.degree v = t - 2 := by
          by_contra! hlt
          exact merrisVertexBound_lt_contradiction_one ht hfree hz_deg hlt_mer hz_v (by omega)
        have hv_dA : ((G.neighborFinset u).filter (G.Adj v)).card = t - 3 := by
          have := degree_mem_A_eq hvA; omega
        have hv_non_card :
            ((G.neighborFinset u).erase v \ (G.neighborFinset u).filter (G.Adj v)).card = 1 := by
          have hsub :
              (G.neighborFinset u).filter (G.Adj v) ⊆ (G.neighborFinset u).erase v := fun y hy ↦
            Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm,
              (Finset.mem_filter.mp hy).1⟩
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hvA, huA, hv_dA]; omega
        obtain ⟨v₁, hv₁_mem⟩ := Finset.card_eq_one.mp hv_non_card
        have hv₁_in : v₁ ∈ (G.neighborFinset u).erase v \ (G.neighborFinset u).filter (G.Adj v) :=
          hv₁_mem ▸ Finset.mem_singleton_self v₁
        have hv₁_ne_v : v₁ ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv₁_in).1).1
        have hv₁A : v₁ ∈ G.neighborFinset u :=
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv₁_in).1).2
        have hnv₁ : ¬ G.Adj v v₁ := fun h ↦
          (Finset.mem_sdiff.mp hv₁_in).2 (Finset.mem_filter.mpr ⟨hv₁A, h⟩)
        have hv₁A1 := mem_A1_of_nonadj_in_A huA hv₁A hvA hv₁_ne_v (fun h ↦ hnv₁ h.symm)
        have hv₁_deg : G.degree v₁ = t - 1 := by
          by_contra! hne
          have := degree_le_sub_one_of_isStarMinorFree hfree v₁
          exact merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer hv₁_ne_v.symm
            hz_v (hz_adj v₁ hv₁A hv₁A1) hv_deg_le (by omega)
        obtain ⟨hv₁_dA, hv₁_dB⟩ := degree_eq_sub_one_of_mem_A1 hfree huA hv₁A1 hv₁_deg
        obtain ⟨w₁, hw₁_mem⟩ := Finset.card_eq_one.mp hv₁_dB
        have hw₁_in : w₁ ∈ G.neighborFinset v₁ ∩ B := hw₁_mem ▸ Finset.mem_singleton_self w₁
        have hw₁B : w₁ ∈ B := (Finset.mem_inter.mp hw₁_in).2
        have hv₁w₁ : G.Adj v₁ w₁ := (G.mem_neighborFinset v₁ w₁).mp (Finset.mem_inter.mp hw₁_in).1
        obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := Finset.exists_mem_ne h2_sec w₁
        obtain ⟨hw₂B, v₂, hv₂A, hv₂w₂⟩ := mem_secondNbrs.mp hw₂_mem
        have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ by
          have : w₂ ∈ G.neighborFinset v₁ ∩ B := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v₁ w₂).mpr (h ▸ hv₂w₂), hw₂B⟩
          rw [hw₁_mem, Finset.mem_singleton] at this; exact hw₂_ne this
        have hv₂_ne_v : v₂ ≠ v := fun h ↦ by
          have : w₂ ∈ G.neighborFinset v ∩ B := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v w₂).mpr (h ▸ hv₂w₂), hw₂B⟩
          rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
        have hfv₁ := adj_all_erase_of_filter_card_eq_sub_three huA hv₁A hvA hv₁_ne_v.symm
          (fun h ↦ hnv₁ h.symm) hv₁_dA
        have hfv := adj_all_erase_of_filter_card_eq_sub_three huA hvA hv₁A hv₁_ne_v hnv₁ hv_dA
        have hv₁v₂ : G.Adj v₁ v₂ := by
          have hmem : v₂ ∈ ((G.neighborFinset u).erase v₁).erase v :=
            Finset.mem_erase.mpr ⟨hv₂_ne_v, Finset.mem_erase.mpr ⟨hv₂_ne_v₁, hv₂A⟩⟩
          rw [← hfv₁, Finset.mem_filter] at hmem; exact hmem.2
        have hvv₂ : G.Adj v v₂ := by
          have hmem : v₂ ∈ ((G.neighborFinset u).erase v).erase v₁ :=
            Finset.mem_erase.mpr ⟨hv₂_ne_v₁, Finset.mem_erase.mpr ⟨hv₂_ne_v, hv₂A⟩⟩
          rw [← hfv, Finset.mem_filter] at hmem; exact hmem.2
        refine false_of_double_star_cover hfree huA ⟨v, hvA⟩ hw₁B hw₂B hw₂_ne.symm hv₁v₂
          fun y hy ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
        rcases hy with hyu | hyw₁ | hyw₂ | hyA
        · rw [hyu]; exact Or.inl ((G.mem_neighborFinset u v₁).mp hv₁A).symm
        · rw [hyw₁]; exact Or.inl hv₁w₁
        · rw [hyw₂]; exact Or.inr hv₂w₂
        · by_cases hyv : y = v
          · rw [hyv]; exact Or.inr hvv₂.symm
          · by_cases hyv₁ : y = v₁
            · rw [hyv₁]; exact Or.inr hv₁v₂.symm
            · have hmem : y ∈ ((G.neighborFinset u).erase v₁).erase v :=
                Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyv₁,
                  (G.mem_neighborFinset u y).mpr hyA⟩⟩
              rw [← hfv₁, Finset.mem_filter] at hmem; exact Or.inl hmem.2
    rcases mem_apex_trichotomy G u z with rfl | hzA | hzB
    · exact case1_or_u fun y hy _ ↦ (G.mem_neighborFinset z y).mp hy
    · by_cases hzA0 : z ∈ nearApexA0 G t u
      · exact case1_or_u fun y hy hy1 ↦ adj_of_mem_nearApexA0 huA hzA0 hy fun heq ↦
          Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) hzA0 (heq ▸ hy1)
      · have hzA1 : z ∈ nearApexA1 G t u := by
          rw [nearApexA1_def, Finset.mem_sdiff]; exact ⟨hzA, hzA0⟩
        have hz_ne_v : z ≠ v := fun h ↦ by subst h; omega
        obtain ⟨hz_dA, hz_dB⟩ := degree_eq_sub_one_of_mem_A1 hfree huA hzA1 hz_deg
        obtain ⟨w₁, hw₁_mem⟩ := Finset.card_eq_one.mp hz_dB
        have hw₁_in : w₁ ∈ G.neighborFinset z ∩ B := hw₁_mem ▸ Finset.mem_singleton_self w₁
        have hw₁B : w₁ ∈ B := (Finset.mem_inter.mp hw₁_in).2
        have hzw₁ : G.Adj z w₁ := (G.mem_neighborFinset z w₁).mp (Finset.mem_inter.mp hw₁_in).1
        have hw₁_sec : w₁ ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hw₁B, z, hzA, hzw₁⟩
        have hw₁_deg : G.degree w₁ = t - 2 := by
          have hle := hB_deg w₁ hw₁B
          by_contra! hlt
          exact merrisVertexBound_lt_contradiction_one ht hfree hz_deg hlt_mer hzw₁ (by omega)
        have hnvz : ¬ G.Adj v z := fun h ↦ merrisVertexBound_lt_contradiction_two ht hfree hz_deg
          hlt_mer (ne_of_mem_outerVerts_of_mem_neighborFinset hvA hw₁B).symm hzw₁ h.symm
          (hB_deg w₁ hw₁B) hv_deg_le
        have hfilter_z := adj_all_erase_of_filter_card_eq_sub_three huA hzA hvA hz_ne_v.symm
          (fun h ↦ hnvz h.symm) hz_dA
        obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := Finset.exists_mem_ne h2_sec w₁
        obtain ⟨hw₂B, v₂, hv₂A, hv₂w₂⟩ := mem_secondNbrs.mp hw₂_mem
        have hv₂_ne_z : v₂ ≠ z := fun h ↦ by
          have : w₂ ∈ G.neighborFinset z ∩ B := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset z w₂).mpr (h ▸ hv₂w₂), hw₂B⟩
          rw [hw₁_mem, Finset.mem_singleton] at this; exact hw₂_ne this
        have hv₂_ne_v : v₂ ≠ v := fun h ↦ by
          have : w₂ ∈ G.neighborFinset v ∩ B := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v w₂).mpr (h ▸ hv₂w₂), hw₂B⟩
          rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
        have hv₂_inter_B : G.neighborFinset v₂ ∩ B = {w₂} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ w₂).mpr hv₂w₂, hw₂B⟩))
            (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA hv₂A)).symm
        have hw₁_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hw₁B).2 hw₁_sec
        have hw₁_sub : G.neighborFinset w₁ ⊆
            (G.neighborFinset w₁ ∩ G.neighborFinset u) ∪ (G.neighborFinset w₁ ∩ B) := fun y hy ↦ by
          rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
          · exact absurd (hyu ▸ (G.mem_neighborFinset w₁ y).mp hy).symm (mem_outerVerts.mp hw₁B).2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
        have hcard_un := (Finset.card_le_card hw₁_sub).trans (Finset.card_union_le _ _)
        rw [card_neighborFinset_eq_degree, hw₁_deg] at hcard_un
        dsimp only [B] at hcard_un
        have hw₁_sub_A : G.neighborFinset w₁ ∩ G.neighborFinset u ⊆
            ((G.neighborFinset u).erase v).erase v₂ := fun y hy ↦ by
          rw [Finset.mem_inter, mem_neighborFinset] at hy
          refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_, hy.2⟩⟩
          · subst h
            have : w₁ ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset y w₁).mpr hy.1.symm, hw₁B⟩
            rw [hv₂_inter_B, Finset.mem_singleton] at this; exact hw₂_ne this.symm
          · subst h
            have : w₁ ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset y w₁).mpr hy.1.symm, hw₁B⟩
            rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
        have hcard_er : (((G.neighborFinset u).erase v).erase v₂).card = t - 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₂_ne_v, hv₂A⟩),
            Finset.card_erase_of_mem hvA, huA]; omega
        have hw₁_inter_A : G.neighborFinset w₁ ∩ G.neighborFinset u =
            ((G.neighborFinset u).erase v).erase v₂ :=
          Finset.eq_of_subset_of_card_le hw₁_sub_A (by omega)
        have hw₂_inter_A : G.neighborFinset w₂ ∩ G.neighborFinset u = {v₂} := by
          refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₂ v₂).mpr hv₂w₂.symm, hv₂A⟩)) ?_).symm
          rw [Finset.card_singleton, Finset.card_le_one]
          intro a ha b hb
          have ha_v₂ : a = v₂ := by
            by_contra ha2
            have haA := (Finset.mem_inter.mp ha).2
            have haw₂ := ((G.mem_neighborFinset w₂ a).mp (Finset.mem_inter.mp ha).1).symm
            have ha_v : a ≠ v := fun h ↦ by
              have : w₂ ∈ G.neighborFinset v ∩ B :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w₂).mpr (h ▸ haw₂), hw₂B⟩
              rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
            have ha_mem : a ∈ ((G.neighborFinset u).erase v).erase v₂ :=
              Finset.mem_erase.mpr ⟨ha2, Finset.mem_erase.mpr ⟨ha_v, haA⟩⟩
            rw [← hw₁_inter_A, Finset.mem_inter, mem_neighborFinset] at ha_mem
            have hle_a := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA haA
            exact hw₂_ne (Finset.card_le_one.mp hle_a w₂
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w₂).mpr haw₂, hw₂B⟩) w₁
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w₁).mpr ha_mem.1.symm, hw₁B⟩))
          have hb_v₂ : b = v₂ := by
            by_contra hb2
            have hbA := (Finset.mem_inter.mp hb).2
            have hbw₂ := ((G.mem_neighborFinset w₂ b).mp (Finset.mem_inter.mp hb).1).symm
            have hb_v : b ≠ v := fun h ↦ by
              have : w₂ ∈ G.neighborFinset v ∩ B :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w₂).mpr (h ▸ hbw₂), hw₂B⟩
              rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
            have hb_mem : b ∈ ((G.neighborFinset u).erase v).erase v₂ :=
              Finset.mem_erase.mpr ⟨hb2, Finset.mem_erase.mpr ⟨hb_v, hbA⟩⟩
            rw [← hw₁_inter_A, Finset.mem_inter, mem_neighborFinset] at hb_mem
            have hle_b := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA hbA
            exact hw₂_ne (Finset.card_le_one.mp hle_b w₂
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w₂).mpr hbw₂, hw₂B⟩) w₁
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w₁).mpr hb_mem.1.symm, hw₁B⟩))
          exact ha_v₂.trans hb_v₂.symm
        have hsec_eq : secondNbrs G u = {w₁, w₂} := by
          refine Finset.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
          · obtain ⟨hwB, a, haA, haw⟩ := mem_secondNbrs.mp hw
            have ha_v : a ≠ v := fun h ↦ by
              have : w ∈ G.neighborFinset v ∩ B :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr (h ▸ haw), hwB⟩
              rw [Finset.card_eq_zero.mp hv₀_not_B] at this; exact Finset.notMem_empty _ this
            have hle_a := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA haA
            by_cases ha2 : a = v₂
            · subst ha2
              have : w = w₂ := Finset.card_le_one.mp hle_a w
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr haw, hwB⟩) w₂
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w₂).mpr hv₂w₂, hw₂B⟩)
              subst this; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · have ha_mem : a ∈ ((G.neighborFinset u).erase v).erase v₂ :=
                Finset.mem_erase.mpr ⟨ha2, Finset.mem_erase.mpr ⟨ha_v, haA⟩⟩
              rw [← hw₁_inter_A, Finset.mem_inter, mem_neighborFinset] at ha_mem
              have : w = w₁ := Finset.card_le_one.mp hle_a w
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr haw, hwB⟩) w₁
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w₁).mpr ha_mem.1.symm, hw₁B⟩)
              subst this; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hw₁_sec
            · rw [Finset.mem_singleton.mp hw]; exact hw₂_mem
        have hzv₂ : G.Adj z v₂ := by
          have hmem : v₂ ∈ ((G.neighborFinset u).erase z).erase v :=
            Finset.mem_erase.mpr ⟨hv₂_ne_v, Finset.mem_erase.mpr ⟨hv₂_ne_z, hv₂A⟩⟩
          rw [← hfilter_z, Finset.mem_filter] at hmem; exact hmem.2
        have hnvv₂ : ¬ G.Adj v v₂ := fun hvv₂ ↦ by
          refine false_of_double_star_cover hfree huA ⟨z, hzA⟩ hw₁B hw₂B hw₂_ne.symm hzv₂
            fun y hy ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
          rcases hy with hyu | hyw₁ | hyw₂ | hyA
          · rw [hyu]; exact Or.inl ((G.mem_neighborFinset u z).mp hzA).symm
          · rw [hyw₁]; exact Or.inl hzw₁
          · rw [hyw₂]; exact Or.inr hv₂w₂
          · by_cases hyz : y = z
            · rw [hyz]; exact Or.inr hzv₂.symm
            · by_cases hyv : y = v
              · rw [hyv]; exact Or.inr hvv₂.symm
              · have hmem : y ∈ ((G.neighborFinset u).erase z).erase v :=
                  Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyz,
                    (G.mem_neighborFinset u y).mpr hyA⟩⟩
                rw [← hfilter_z, Finset.mem_filter] at hmem; exact Or.inl hmem.2
        have hq_lt := rotateEdges_mem_A1_spectral_lt ht (by omega) hcard hconn hmax hx_pos hx_eig
          hu_max huA hzA hz_deg hw₁B hzw₁ hw₁_mem hvA hz_ne_v.symm hnvz hz_dA
        by_cases ht_eq4 : t = 4
        · subst ht_eq4
          exact lemma36_t_eq_four (by omega) hcard hconn hfree hmax huA hzA hvA hv₂A
            hz_ne_v hv₂_ne_v hv₂_ne_z hw₁B hw₂B hw₂_ne.symm hsec_eq hzw₁
            hnvz hnvv₂ hv₀_not_B hv₂_inter_B hw₁_mem hq_lt
        · exact lemma36_ge_five (by omega) hconn hfree hmax huA hzA hvA hv₂A
            hz_ne_v hv₂_ne_v hv₂_ne_z hw₁B hw₂B hw₂_ne.symm hsec_eq hzw₁
            hnvz hv₀_not_B hv_deg_le hv₂_inter_B hw₁_mem hw₁_inter_A
            hw₂_inter_A hq_lt
    · have := hB_deg z hzB; omega

end Lemma36

end Papers.arxiv_2202_09569
