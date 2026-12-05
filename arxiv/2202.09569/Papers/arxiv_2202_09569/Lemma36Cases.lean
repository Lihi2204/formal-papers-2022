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

public import Papers.arxiv_2202_09569.OuterPathHelpers

/-!
# Lemma 3.6 Edge-Rotation Contradiction Cases (`t = 4` and `t ≥ 5`)

Isolates the two edge-rotation contradiction cases (`t = 4` and `t ≥ 5`) used in **Lemma 3.6**
(`lem::3.6`) of Zhang–Lou (`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.lemma36_t_eq_four`
- `Papers.arxiv_2202_09569.lemma36_ge_five`

## Source correspondence

Corresponds to the `G' = G - zw₁ + zv₀` contradiction branches of `lem::3.6` in
`main.tex` (`main.tex:461-548`).

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section Lemma36Cases

/-- In the `t = 4` case (`n ≥ 6`), rotating `{z, w₁}` to `{z, v₀}` embeds `G'` injectively into
`subdividedCompleteGraph 4 n`, contradicting extremality when `q₁(G) < q₁(G')`. -/
lemma lemma36_t_eq_four {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ n) (hcard : Fintype.card V = n)
    (hconn : G.Connected) (hfree : IsStarMinorFree 4 G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree 4 H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {u z v₀ v₂ w₁ w₂ : V} (huA : (G.neighborFinset u).card = 3)
    (hzA : z ∈ G.neighborFinset u) (hv₀A : v₀ ∈ G.neighborFinset u)
    (hv₂A : v₂ ∈ G.neighborFinset u)
    (hz_ne_v₀ : z ≠ v₀) (hv₂_ne_v₀ : v₂ ≠ v₀) (hv₂_ne_z : v₂ ≠ z)
    (hw₁B : w₁ ∈ outerVerts G u) (hw₂B : w₂ ∈ outerVerts G u) (hw12 : w₁ ≠ w₂)
    (hsec : secondNbrs G u = {w₁, w₂})
    (hzw₁ : G.Adj z w₁) (hnv₀z : ¬ G.Adj v₀ z) (hnv₀v₂ : ¬ G.Adj v₀ v₂)
    (hv₀_not_B : (G.neighborFinset v₀ ∩ outerVerts G u).card = 0)
    (hv₂_inter_B : G.neighborFinset v₂ ∩ outerVerts G u = {w₂})
    (hz_inter_B : G.neighborFinset z ∩ outerVerts G u = {w₁})
    [DecidableRel (G.rotateEdges v₀ w₁ {z}).Adj]
    (hq_lt : G.signlessLapSpectralRadius < (G.rotateEdges v₀ w₁ {z}).signlessLapSpectralRadius) :
    False := by
  let B := outerVerts G u
  let G' := G.rotateEdges v₀ w₁ {z}
  have hG'_adj_iff := fun x y ↦ rotateEdges_singleton_adj_iff hzw₁.symm hz_ne_v₀
    hnv₀z (x := x) (y := y)
  have hB_card : B.card = n - 4 := card_outerVerts_eq hcard huA (by omega)
  have hA_eq : G.neighborFinset u = {v₂, v₀, z} :=
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hv₂_ne_v₀, hv₂_ne_z]),
        Finset.card_pair hz_ne_v₀.symm, huA])).symm
  have hv₀_not_B' : ∀ b ∈ B, ¬ G.Adj v₀ b := fun b hb h ↦ by
    have hmem : b ∈ G.neighborFinset v₀ ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hb⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hv₀_not_B
    exact hv₀_not_B b hmem
  have hG'_AB : ∀ {a b : V}, a ∈ insert u (G.neighborFinset u) → b ∈ B →
      G'.Adj a b → a = v₂ ∧ b = w₂ := fun {a b} ha hb hab ↦ by
    have hGa : G.Adj a b := by
      rcases (hG'_adj_iff a b).mp hab with ⟨hg, _⟩ | ⟨_, hbz⟩ | ⟨hbv, _⟩
      · exact hg
      · exact absurd ((G.mem_neighborFinset u z).mp hzA) (mem_outerVerts.mp (hbz ▸ hb)).2
      · exact absurd ((G.mem_neighborFinset u v₀).mp hv₀A) (mem_outerVerts.mp (hbv ▸ hb)).2
    rcases Finset.mem_insert.mp ha with rfl | haA
    · exact absurd hGa (mem_outerVerts.mp hb).2
    · rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with ha2 | ha0 | haz
      · rw [ha2] at hGa
        have hb_mem : b ∈ G.neighborFinset v₂ ∩ B :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ b).mpr hGa, hb⟩
        rw [hv₂_inter_B, Finset.mem_singleton] at hb_mem; exact ⟨ha2, hb_mem⟩
      · rw [ha0] at hGa; exact absurd hGa (hv₀_not_B' b hb)
      · rw [haz] at hGa hab
        have hb_mem : b ∈ G.neighborFinset z ∩ B :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr hGa, hb⟩
        rw [hz_inter_B, Finset.mem_singleton] at hb_mem; rw [hb_mem] at hab
        rcases (hG'_adj_iff z w₁).mp hab with ⟨_, hnd⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (Or.inr ⟨rfl, rfl⟩) hnd
        · exact absurd h1 hz_ne_v₀
        · exact absurd h1.symm (ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hw₁B)
  have hG'_adj_B_eq : ∀ {a b : V}, a ∈ B → b ∈ B → (G'.Adj a b ↔ G.Adj a b) :=
    fun {a b} ha hb ↦ by
      rw [hG'_adj_iff a b]
      refine ⟨?_, fun hg ↦ Or.inl ⟨hg, by
        rintro (⟨_, hbz⟩ | ⟨_, haz⟩)
        · exact (mem_outerVerts.mp (hbz ▸ hb)).2 ((G.mem_neighborFinset u z).mp hzA)
        · exact (mem_outerVerts.mp (haz ▸ ha)).2 ((G.mem_neighborFinset u z).mp hzA)⟩⟩
      rintro (⟨hg, _⟩ | ⟨hav, _⟩ | ⟨_, haz⟩)
      · exact hg
      · exact absurd ((G.mem_neighborFinset u v₀).mp hv₀A) (mem_outerVerts.mp (hav ▸ ha)).2
      · exact absurd ((G.mem_neighborFinset u z).mp hzA) (mem_outerVerts.mp (haz ▸ ha)).2
  have finish_with_idx : ∀ (idx : B → Fin (n - 4)),
      Function.Injective idx →
      (∀ x y : B, G.Adj x.1 y.1 →
        (idx x).val + 1 = (idx y).val ∨ (idx y).val + 1 = (idx x).val) →
      (idx ⟨w₂, hw₂B⟩).val = 0 → False := by
    intro idx hidx_inj hidx_adj hidx_w2
    let f : V → Fin 4 ⊕ Fin (n - 4) := fun y ↦
      if y = v₂ then .inl 0
      else if y = v₀ then .inl 1
      else if y = u then .inl 2
      else if y = z then .inl 3
      else if hyB : y ∈ B then .inr (idx ⟨y, hyB⟩)
      else .inl 0
    have hmem_P_B : ∀ y : V, (y = v₂ ∨ y = v₀ ∨ y = u ∨ y = z) ∨ y ∈ B := fun y ↦ by
      rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr hyB
    have hu_v2 := ((G.mem_neighborFinset u v₂).mp hv₂A).ne
    have hu_v0 := ((G.mem_neighborFinset u v₀).mp hv₀A).ne
    have hu_z := ((G.mem_neighborFinset u z).mp hzA).ne
    have hf_v2 : f v₂ = .inl 0 := by simp [f]
    have hf_v0 : f v₀ = .inl 1 := by simp [f, hv₂_ne_v₀.symm]
    have hf_u : f u = .inl 2 := by simp [f, hu_v2, hu_v0]
    have hf_z : f z = .inl 3 := by simp [f, hv₂_ne_z.symm, hz_ne_v₀, hu_z.symm]
    have hf_B : ∀ {y} (hy : y ∈ B), f y = .inr (idx ⟨y, hy⟩) := fun {y} hy ↦ by
      have hy2 := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₂A hy).symm
      have hy0 := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hy).symm
      have hyu := (mem_outerVerts.mp hy).1
      have hyz := (ne_of_mem_outerVerts_of_mem_neighborFinset hzA hy).symm
      simp [f, hy2, hy0, hyu, hyz, hy]
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      rcases hmem_P_B a with haP | haB <;> rcases hmem_P_B b with hbP | hbB
      · rcases haP with rfl | rfl | rfl | rfl <;> rcases hbP with rfl | rfl | rfl | rfl <;>
          simp [hf_v2, hf_v0, hf_u, hf_z] at hab ⊢
      · exfalso
        rcases haP with rfl | rfl | rfl | rfl <;> simp [hf_v2, hf_v0, hf_u, hf_z, hf_B hbB] at hab
      · exfalso
        rcases hbP with rfl | rfl | rfl | rfl <;> simp [hf_v2, hf_v0, hf_u, hf_z, hf_B haB] at hab
      · simp only [hf_B haB, hf_B hbB, Sum.inr.injEq] at hab
        exact congrArg Subtype.val (hidx_inj hab)
    have hP_B_map : ∀ {a b : V}, (a = v₂ ∨ a = v₀ ∨ a = u ∨ a = z) → b ∈ B →
        G'.Adj a b → (subdividedCompleteGraph 4 n).Adj (f a) (f b) :=
      fun {a b} haP hbB hab ↦ by
        have ha_ins : a ∈ insert u (G.neighborFinset u) := by
          rcases haP with rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_of_mem hv₂A
          · exact Finset.mem_insert_of_mem hv₀A
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hzA
        obtain ⟨rfl, rfl⟩ := hG'_AB ha_ins hbB hab
        rw [hf_v2, hf_B hbB, subdividedCompleteGraph_adj_inl_inr]
        exact Or.inl ⟨rfl, hidx_w2⟩
    let hhom : G' →g subdividedCompleteGraph 4 n :=
      { toFun := f
        map_rel' := fun {a b} hab ↦ by
          have hne : f a ≠ f b := hf_inj.ne (G'.ne_of_adj hab)
          rcases hmem_P_B a with haP | haB <;> rcases hmem_P_B b with hbP | hbB
          · rcases haP with rfl | rfl | rfl | rfl <;>
              rcases hbP with rfl | rfl | rfl | rfl
            all_goals
              first
              | (simp [hf_v2, hf_v0, hf_u, hf_z, completeMinusEdge_adj] at hne ⊢; done)
              | (exfalso
                 rcases (hG'_adj_iff _ _).mp hab with ⟨hg, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                 · exact hnv₀v₂ (by first | exact hg | exact hg.symm)
                 · first | exact hv₂_ne_v₀ h1 | exact hv₂_ne_z h2
                 · first | exact hv₂_ne_z h2 | exact hv₂_ne_v₀ h1)
          · exact hP_B_map haP hbB hab
          · exact (hP_B_map hbP haB hab.symm).symm
          · rw [hf_B haB, hf_B hbB, subdividedCompleteGraph_adj_inr_inr]
            exact hidx_adj ⟨a, haB⟩ ⟨b, hbB⟩ ((hG'_adj_B_eq haB hbB).mp hab) }
    have hle1 := hhom.signlessLapSpectralRadius_le_of_injective hf_inj
    have hle2 := subdividedCompleteGraph_signlessLapSpectralRadius_le (t := 4) (n := n)
      (by decide) (by omega) hcard hmax
    linarith
  have hC_deg2 : ∀ (C₀ : Finset V), C₀ ⊆ B → ∀ x : (C₀ : Set V),
      (G.induce (C₀ : Set V)).degree x ≤ 2 := fun C₀ hC₀ x ↦
    (induce_degree_le_inter hC₀ x).trans
      (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hC₀ x.2)).1
  have hC_w_deg1 : ∀ (C₀ : Finset V), C₀ ⊆ B → ∀ {w : V} (hw : w ∈ C₀), w ∈ secondNbrs G u →
      (G.induce (C₀ : Set V)).degree ⟨w, hw⟩ ≤ 1 := fun C₀ hC₀ {w} hw hw2 ↦
    (induce_degree_le_inter hC₀ ⟨w, hw⟩).trans
      ((card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hC₀ hw)).2 hw2)
  by_cases hB_conn : (G.induce (B : Set V)).Connected
  · have hcard_B : Fintype.card (B : Set V) = n - 4 := (Fintype.card_coe B).trans hB_card
    obtain ⟨e, he0⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one (n - 4)
      (G.induce (B : Set V)) hcard_B hB_conn (hC_deg2 B Finset.Subset.rfl) ⟨w₂, hw₂B⟩
      (hC_w_deg1 B Finset.Subset.rfl hw₂B
        (hsec ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)))
    exact finish_with_idx e e.injective
      (fun x y hxy ↦ pathGraph_adj.mp (e.map_rel_iff.mpr hxy)) he0
  · let H_B := G.induce (B : Set V)
    let C₁ := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w₂, hw₂B⟩ ⟨b, hb⟩
    let C₂ := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w₁, hw₁B⟩ ⟨b, hb⟩
    have hC12_disj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hb1
      obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp hb2
      have hw12_reach : H_B.Reachable ⟨w₂, hw₂B⟩ ⟨w₁, hw₁B⟩ := hr2.trans hr1.symm
      apply hB_conn
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨w₂, hw₂B⟩⟩⟩
      have hreach : ∀ z : B, H_B.Reachable ⟨w₂, hw₂B⟩ z := fun z ↦ by
        obtain ⟨w, _, hw_sec, hr⟩ := exists_secondNbr_reachable_in_outerVerts hconn z.2
        rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw_sec
        rcases hw_sec with rfl | rfl
        · exact hw12_reach.trans hr
        · exact hr
      exact (hreach x).symm.trans (hreach y)
    have hC12_union : C₁ ∪ C₂ = B := by
      ext b
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · rcases Finset.mem_union.mp hb with h | h <;> exact (Finset.mem_filter.mp h).1
      · obtain ⟨w, _, hw_sec, hr⟩ := exists_secondNbr_reachable_in_outerVerts hconn hb
        rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw_sec
        rcases hw_sec with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hb, hr⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hb, hr⟩)
    have hC1_conn : (G.induce (C₁ : Set V)).Connected :=
      reachComp_connected hw₂B fun b ↦ Finset.mem_filter.trans
        ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
    have hC2_conn : (G.induce (C₂ : Set V)).Connected :=
      reachComp_connected hw₁B fun b ↦ Finset.mem_filter.trans
        ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
    have hw₂_C1 : w₂ ∈ C₁ := Finset.mem_filter.mpr ⟨hw₂B, hw₂B, .refl _⟩
    have hw₁_C2 : w₁ ∈ C₂ := Finset.mem_filter.mpr ⟨hw₁B, hw₁B, .refl _⟩
    have hcard12 : C₁.card + C₂.card = n - 4 := by
      rw [← Finset.card_union_of_disjoint hC12_disj, hC12_union, hB_card]
    have hc₁_card : Fintype.card (C₁ : Set V) = C₁.card := Fintype.card_coe C₁
    have hc₂_card : Fintype.card (C₂ : Set V) = C₂.card := Fintype.card_coe C₂
    obtain ⟨e₁, he₁⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C₁.card
      (G.induce (C₁ : Set V)) hc₁_card hC1_conn (hC_deg2 C₁ (Finset.filter_subset _ _))
      ⟨w₂, hw₂_C1⟩ (hC_w_deg1 C₁ (Finset.filter_subset _ _) hw₂_C1
        (hsec ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)))
    obtain ⟨e₂, he₂⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C₂.card
      (G.induce (C₂ : Set V)) hc₂_card hC2_conn (hC_deg2 C₂ (Finset.filter_subset _ _))
      ⟨w₁, hw₁_C2⟩ (hC_w_deg1 C₂ (Finset.filter_subset _ _) hw₁_C2
        (hsec ▸ Finset.mem_insert_self _ _))
    have hmem_C2 : ∀ {b : V}, b ∈ B → b ∉ C₁ → b ∈ C₂ := fun {b} hb hb1 ↦ by
      have : b ∈ C₁ ∪ C₂ := hC12_union.symm ▸ hb
      exact (Finset.mem_union.mp this).resolve_left hb1
    let idx : B → Fin (n - 4) := fun b ↦
      if hb1 : b.1 ∈ C₁ then ⟨(e₁ ⟨b.1, hb1⟩).val, by have := (e₁ ⟨b.1, hb1⟩).isLt; omega⟩
      else ⟨C₁.card + (e₂ ⟨b.1, hmem_C2 b.2 hb1⟩).val,
        by have := (e₂ ⟨b.1, hmem_C2 b.2 hb1⟩).isLt; omega⟩
    refine finish_with_idx idx (fun a b hab ↦ ?_) (fun x y hxy ↦ ?_)
      (by simp [idx, hw₂_C1, he₁])
    · dsimp only [idx] at hab
      by_cases ha1 : a.1 ∈ C₁ <;> by_cases hb1 : b.1 ∈ C₁
      · simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab
        have h₁ : (⟨a.1, ha1⟩ : (C₁ : Set V)) = ⟨b.1, hb1⟩ := e₁.injective (Fin.ext hab)
        exact Subtype.ext (congrArg (fun x : (C₁ : Set V) ↦ x.1) h₁)
      · have := (e₁ ⟨a.1, ha1⟩).isLt
        simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab; omega
      · have := (e₁ ⟨b.1, hb1⟩).isLt
        simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab; omega
      · simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab
        have hab' : (e₂ ⟨a.1, hmem_C2 a.2 ha1⟩).val = (e₂ ⟨b.1, hmem_C2 b.2 hb1⟩).val := by omega
        have h₂ : (⟨a.1, hmem_C2 a.2 ha1⟩ : (C₂ : Set V)) = ⟨b.1, hmem_C2 b.2 hb1⟩ :=
          e₂.injective (Fin.ext hab')
        exact Subtype.ext (congrArg (fun x : (C₂ : Set V) ↦ x.1) h₂)
    · dsimp only [idx]
      have hxy_same : x.1 ∈ C₁ ↔ y.1 ∈ C₁ := by
        have hHB : H_B.Adj x y := hxy
        refine ⟨fun hx1 ↦ ?_, fun hy1 ↦ ?_⟩
        · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hx1
          exact Finset.mem_filter.mpr ⟨y.2, y.2, hr.trans hHB.reachable⟩
        · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hy1
          exact Finset.mem_filter.mpr ⟨x.2, x.2, hr.trans hHB.symm.reachable⟩
      by_cases hx1 : x.1 ∈ C₁
      · have hy1 : y.1 ∈ C₁ := hxy_same.mp hx1
        simp only [hx1, hy1, ↓reduceDIte]
        exact pathGraph_adj.mp (e₁.map_rel_iff.mpr
          (show (G.induce (C₁ : Set V)).Adj ⟨x.1, hx1⟩ ⟨y.1, hy1⟩ from hxy))
      · have hy1 : y.1 ∉ C₁ := mt hxy_same.mpr hx1
        simp only [hx1, hy1, ↓reduceDIte]
        have hadj2 := pathGraph_adj.mp (e₂.map_rel_iff.mpr
          (show (G.induce (C₂ : Set V)).Adj ⟨x.1, hmem_C2 x.2 hx1⟩
            ⟨y.1, hmem_C2 y.2 hy1⟩ from hxy))
        omega

/-- In the `t ≥ 5` case of Lemma 3.6, rotating `{z, w₁}` to `{z, v₀}` preserves
connectedness and `K_{1,t}`-minor freeness, contradicting extremality when `q₁(G) < q₁(G')`. -/
lemma lemma36_ge_five {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 5 ≤ t)
    (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {u z v₀ v₂ w₁ w₂ : V} (huA : (G.neighborFinset u).card = t - 1)
    (hzA : z ∈ G.neighborFinset u) (hv₀A : v₀ ∈ G.neighborFinset u)
    (hv₂A : v₂ ∈ G.neighborFinset u)
    (hz_ne_v₀ : z ≠ v₀) (hv₂_ne_v₀ : v₂ ≠ v₀) (hv₂_ne_z : v₂ ≠ z)
    (hw₁B : w₁ ∈ outerVerts G u) (hw₂B : w₂ ∈ outerVerts G u) (hw12 : w₁ ≠ w₂)
    (hsec : secondNbrs G u = {w₁, w₂})
    (hzw₁ : G.Adj z w₁) (hnv₀z : ¬ G.Adj v₀ z)
    (hv₀_not_B : (G.neighborFinset v₀ ∩ outerVerts G u).card = 0)
    (hv₀_deg_le : G.degree v₀ ≤ t - 2)
    (hv₂_inter_B : G.neighborFinset v₂ ∩ outerVerts G u = {w₂})
    (hz_inter_B : G.neighborFinset z ∩ outerVerts G u = {w₁})
    (hw₁_inter_A : G.neighborFinset w₁ ∩ G.neighborFinset u =
      ((G.neighborFinset u).erase v₀).erase v₂)
    (hw₂_inter_A : G.neighborFinset w₂ ∩ G.neighborFinset u = {v₂})
    [DecidableRel (G.rotateEdges v₀ w₁ {z}).Adj]
    (hq_lt : G.signlessLapSpectralRadius < (G.rotateEdges v₀ w₁ {z}).signlessLapSpectralRadius) :
    False := by
  let B := outerVerts G u
  let G' := G.rotateEdges v₀ w₁ {z}
  have hG'_adj_iff := fun x y ↦ rotateEdges_singleton_adj_iff hzw₁.symm hz_ne_v₀
    hnv₀z (x := x) (y := y)
  have hB_edge : ∀ {x y : V}, x ∈ B → G'.Adj x y → G.Adj x y := fun {x y} hx hxy ↦ by
    rcases (hG'_adj_iff x y).mp hxy with ⟨hg, _⟩ | ⟨hxv, _⟩ | ⟨_, hxz⟩
    · exact hg
    · exact absurd ((G.mem_neighborFinset u v₀).mp hv₀A) (mem_outerVerts.mp (hxv ▸ hx)).2
    · exact absurd ((G.mem_neighborFinset u z).mp hzA) (mem_outerVerts.mp (hxz ▸ hx)).2
  have hv₀_not_B' : ∀ w ∈ B, ¬ G'.Adj v₀ w := fun w hw hadj ↦ by
    have hG : G.Adj v₀ w := (hB_edge hw hadj.symm).symm
    have hmem : w ∈ G.neighborFinset v₀ ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hG, hw⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hv₀_not_B
    exact hv₀_not_B w hmem
  have hz_not_B' : ∀ w ∈ B, ¬ G'.Adj z w := fun w hw hadj ↦ by
    rcases (hG'_adj_iff z w).mp hadj with ⟨hg, hnd⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · have hw_mem : w ∈ G.neighborFinset z ∩ B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hg, hw⟩
      rw [hz_inter_B, Finset.mem_singleton] at hw_mem
      subst hw_mem
      exact hnd (Or.inr ⟨rfl, rfl⟩)
    · exact hz_ne_v₀ h1
    · exact (mem_outerVerts.mp (h1 ▸ hw)).2 ((G.mem_neighborFinset u v₀).mp hv₀A)
  have hG'_conn : G'.Connected := by
    have hA_reach : ∀ a ∈ G.neighborFinset u, G'.Reachable u a := fun a ha ↦
      Adj.reachable ((hG'_adj_iff u a).mpr (Or.inl ⟨(G.mem_neighborFinset u a).mp ha, by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact (mem_outerVerts.mp hw₁B).1 h1.symm
        · exact (mem_outerVerts.mp hw₁B).2 ((G.mem_neighborFinset u w₁).mp (h1 ▸ ha))⟩))
    have hw₁_reach : G'.Reachable u w₁ := by
      let S₁ := (((G.neighborFinset u).erase v₀).erase v₂).erase z
      have hz_in : z ∈ ((G.neighborFinset u).erase v₀).erase v₂ :=
        Finset.mem_erase.mpr ⟨hv₂_ne_z.symm, Finset.mem_erase.mpr ⟨hz_ne_v₀, hzA⟩⟩
      have hv₂_in : v₂ ∈ (G.neighborFinset u).erase v₀ :=
        Finset.mem_erase.mpr ⟨hv₂_ne_v₀, hv₂A⟩
      have hS₁_card : S₁.card = t - 4 := by
        rw [Finset.card_erase_of_mem hz_in, Finset.card_erase_of_mem hv₂_in,
          Finset.card_erase_of_mem hv₀A, huA]
        omega
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
      have ha₁_z : a₁ ≠ z := (Finset.mem_erase.mp ha₁).1
      have ha₁_mem : a₁ ∈ ((G.neighborFinset u).erase v₀).erase v₂ := (Finset.mem_erase.mp ha₁).2
      rw [← hw₁_inter_A, Finset.mem_inter, mem_neighborFinset] at ha₁_mem
      have ha₁_A := ha₁_mem.2
      have hG'_a₁ : G'.Adj a₁ w₁ := (hG'_adj_iff a₁ w₁).mpr (Or.inl ⟨ha₁_mem.1.symm, by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact (ne_of_mem_outerVerts_of_mem_neighborFinset ha₁_A hw₁B) h1
        · exact ha₁_z h2⟩)
      exact (hA_reach a₁ ha₁_A).trans (Adj.reachable hG'_a₁)
    have hw₂_reach : G'.Reachable u w₂ := by
      have hv₂w₂ : G.Adj v₂ w₂ := (G.mem_neighborFinset v₂ w₂).mp
        (Finset.mem_inter.mp (hv₂_inter_B ▸ Finset.mem_singleton_self w₂)).1
      have hG'_v₂ : G'.Adj v₂ w₂ := (hG'_adj_iff v₂ w₂).mpr (Or.inl ⟨hv₂w₂, by
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact ne_of_mem_outerVerts_of_mem_neighborFinset hv₂A hw₁B h1
        · exact hw12.symm h1⟩)
      exact (hA_reach v₂ hv₂A).trans (Adj.reachable hG'_v₂)
    have hwalk_B : ∀ {a b : (B : Set V)},
        (G.induce (B : Set V)).Walk a b → G'.Reachable a.1 b.1 := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a₁ b₁ _ hab _ ih =>
        have hG'_ab : G'.Adj a₁.1 b₁.1 :=
          (hG'_adj_iff a₁.1 b₁.1).mpr (Or.inl ⟨hab, by
            rintro (⟨_, hbz⟩ | ⟨_, haz⟩)
            · exact (mem_outerVerts.mp (hbz ▸ b₁.2)).2 ((G.mem_neighborFinset u z).mp hzA)
            · exact (mem_outerVerts.mp (haz ▸ a₁.2)).2 ((G.mem_neighborFinset u z).mp hzA)⟩)
        exact (Adj.reachable hG'_ab).trans ih
    have hto_u : ∀ y : V, G'.Reachable y u := fun y ↦ by
      rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
      · exact .refl _
      · exact (hA_reach y hyA).symm
      · obtain ⟨w', _, hw'_sec, ⟨p⟩⟩ := exists_secondNbr_reachable_in_outerVerts hconn hyB
        have hr' : G'.Reachable w' y := hwalk_B p
        rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw'_sec
        rcases hw'_sec with rfl | rfl
        · exact hr'.symm.trans hw₁_reach.symm
        · exact hr'.symm.trans hw₂_reach.symm
    rw [connected_iff]
    exact ⟨fun a b ↦ (hto_u a).trans (hto_u b).symm, ⟨u⟩⟩
  have hG'_deg_le := rotateEdges_singleton_degree_le
    (degree_le_sub_one_of_isStarMinorFree hfree) hzw₁.symm hz_ne_v₀ hnv₀z hv₀_deg_le
  have hG'_free : IsStarMinorFree t G' := by
    rw [isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt]
    intro C hCne hCconn
    let Cfin : Finset V := (Set.toFinite C).toFinset
    have hCfin_coe : (Cfin : Set V) = C := Set.Finite.coe_toFinset (Set.toFinite C)
    have hmem_Cfin : ∀ {y : V}, y ∈ Cfin ↔ y ∈ C := Set.Finite.mem_toFinset (Set.toFinite C)
    let C_A := Cfin ∩ insert u (G.neighborFinset u)
    let C_B := Cfin ∩ B
    have havoid_of_disj : v₀ ∉ C_A → z ∉ C_A →
        (neighborBoundary G' C).ncard < t := fun hv₀_nCA hz_nCA ↦
      ncard_neighborBoundary_lt_of_avoid_added hfree hzw₁.symm hz_ne_v₀ hnv₀z hCne hCconn
        (fun h ↦ hv₀_nCA (Finset.mem_inter.mpr ⟨hmem_Cfin.mpr h, Finset.mem_insert_of_mem hv₀A⟩))
        (fun h ↦ hz_nCA (Finset.mem_inter.mpr ⟨hmem_Cfin.mpr h, Finset.mem_insert_of_mem hzA⟩))
    by_cases hCA0 : C_A.card = 0
    · rw [Finset.card_eq_zero] at hCA0
      exact havoid_of_disj (by rw [hCA0]; exact Finset.notMem_empty _)
        (by rw [hCA0]; exact Finset.notMem_empty _)
    · by_cases hCA1 : C_A.card = 1
      · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hCA1
        by_cases hcvz : c = v₀ ∨ c = z
        · have hCB_empty : C_B = ∅ := by
            by_contra hCB_ne
            obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hCB_ne
            have hCconn_fin : (G'.induce (Cfin : Set V)).Connected := by rwa [hCfin_coe]
            have hc_CA : c ∈ C_A := hc_eq ▸ Finset.mem_singleton_self c
            obtain ⟨w, hwCB, _, ⟨c', hc', hc'w⟩, _⟩ :=
              exists_secondNbr_reach_from_C_B hB_edge hCconn_fin ⟨c, hc_CA⟩ hb
            have hc'_CA : c' ∈ C_A := hc'
            rw [hc_eq, Finset.mem_singleton] at hc'_CA
            subst hc'_CA
            have hwB : w ∈ B := (Finset.mem_inter.mp hwCB).2
            rcases hcvz with rfl | rfl
            · exact hv₀_not_B' w hwB hc'w
            · exact hz_not_B' w hwB hc'w
          have hC_sing : C = {c} := by
            ext y
            refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
            · have hy_fin : y ∈ Cfin := hmem_Cfin.mpr hy
              rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
              · have hu_CA : u ∈ C_A :=
                  Finset.mem_inter.mpr ⟨hyu ▸ hy_fin, Finset.mem_insert_self _ _⟩
                rw [hc_eq, Finset.mem_singleton] at hu_CA
                exact hyu.trans hu_CA
              · have : y ∈ C_A := Finset.mem_inter.mpr ⟨hy_fin, Finset.mem_insert_of_mem hyA⟩
                rwa [hc_eq, Finset.mem_singleton] at this
              · have : y ∈ C_B := Finset.mem_inter.mpr ⟨hy_fin, hyB⟩
                rw [hCB_empty] at this; exact absurd this (Finset.notMem_empty _)
            · rw [Set.mem_singleton_iff.mp hy]
              have hc_mem : c ∈ C_A := hc_eq ▸ Finset.mem_singleton_self c
              exact hmem_Cfin.mp (Finset.mem_inter.mp hc_mem).1
          subst hC_sing
          rw [neighborBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
            card_neighborFinset_eq_degree]
          exact Nat.lt_of_le_of_lt (hG'_deg_le c) (by omega)
        · push Not at hcvz
          exact havoid_of_disj (fun h ↦ hcvz.1 (Finset.mem_singleton.mp (hc_eq ▸ h)).symm)
            (fun h ↦ hcvz.2 (Finset.mem_singleton.mp (hc_eq ▸ h)).symm)
      · have hCA2 : 2 ≤ C_A.card := by omega
        have hCconn_fin : (G'.induce (Cfin : Set V)).Connected := by rwa [hCfin_coe]
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < C_A.card)
        obtain ⟨hbnd_le2, hbnd_eq2⟩ :=
          card_inter_outerVerts_le_two_of_secondNbrs_pair hconn hfree huA hB_edge hsec hw12
            hCconn_fin ⟨a₀, ha₀⟩
        let Bnd_A := insert u (G.neighborFinset u) \ C_A
        let Bnd_B := (outerVerts G u \ Cfin).filter fun y ↦ ∃ c ∈ Cfin, G'.Adj c y
        have hBnd_B_le : Bnd_B.card ≤ 2 := hbnd_le2
        have hsub_bnd : neighborBoundary G' C ⊆ ((Bnd_A ∪ Bnd_B : Finset V) : Set V) := by
          intro y hy
          obtain ⟨hyC, c, hcC, hcy⟩ := mem_neighborBoundary_iff.mp hy
          have hynfin : y ∉ Cfin := fun h ↦ hyC (hmem_Cfin.mp h)
          have hcfin : c ∈ Cfin := hmem_Cfin.mpr hcC
          rw [Finset.mem_coe, Finset.mem_union]
          rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hyu ▸ Finset.mem_insert_self _ _,
              fun h ↦ hynfin (hyu ▸ (Finset.mem_inter.mp h).1)⟩)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hyA,
              fun h ↦ hynfin (Finset.mem_inter.mp h).1⟩)
          · exact Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hyB, hynfin⟩, c, hcfin, hcy⟩)
        have hBnd_A_card : Bnd_A.card = t - C_A.card := by
          have hins_card : (insert u (G.neighborFinset u)).card = t := by
            rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), huA]; omega
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hins_card]
        have hnc_le : (neighborBoundary G' C).ncard ≤ Bnd_A.card + Bnd_B.card :=
          (Set.ncard_le_ncard hsub_bnd (Set.toFinite _)).trans
            (by rw [Set.ncard_coe_finset]; exact Finset.card_union_le Bnd_A Bnd_B)
        by_cases hCA3 : 3 ≤ C_A.card
        · omega
        · have hCA_eq2 : C_A.card = 2 := by omega
          by_cases hBnd_le1 : Bnd_B.card ≤ 1
          · omega
          · have hBnd_ge2 : 2 ≤ Bnd_B.card := by omega
            obtain ⟨hw1_S, hw2_S⟩ := hbnd_eq2 hBnd_ge2
            obtain ⟨_, c₁, hc₁, hc₁w₁⟩ := Finset.mem_filter.mp hw1_S
            obtain ⟨_, c₂, hc₂, hc₂w₂⟩ := Finset.mem_filter.mp hw2_S
            have hc₁_G : G.Adj c₁ w₁ := (hB_edge hw₁B hc₁w₁.symm).symm
            have hc₁_A : c₁ ∈ G.neighborFinset u := by
              rcases Finset.mem_insert.mp (Finset.mem_inter.mp hc₁).2 with rfl | hA
              · exact absurd hc₁_G (mem_outerVerts.mp hw₁B).2
              · exact hA
            have hc₁_mem : c₁ ∈ G.neighborFinset w₁ ∩ G.neighborFinset u :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₁ c₁).mpr hc₁_G.symm, hc₁_A⟩
            rw [hw₁_inter_A, Finset.mem_erase, Finset.mem_erase] at hc₁_mem
            have hc₁_ne_z : c₁ ≠ z := fun h ↦ by subst h; exact hz_not_B' w₁ hw₁B hc₁w₁
            have hc₂_G : G.Adj c₂ w₂ := (hB_edge hw₂B hc₂w₂.symm).symm
            have hc₂_A : c₂ ∈ G.neighborFinset u := by
              rcases Finset.mem_insert.mp (Finset.mem_inter.mp hc₂).2 with rfl | hA
              · exact absurd hc₂_G (mem_outerVerts.mp hw₂B).2
              · exact hA
            have hc₂_mem : c₂ ∈ G.neighborFinset w₂ ∩ G.neighborFinset u :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₂ c₂).mpr hc₂_G.symm, hc₂_A⟩
            rw [hw₂_inter_A, Finset.mem_singleton] at hc₂_mem
            subst hc₂_mem
            have hCA_eq : C_A = {c₁, c₂} :=
              (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
                rcases Finset.mem_insert.mp hy with rfl | hy
                · exact hc₁
                · rw [Finset.mem_singleton.mp hy]; exact hc₂)
                (by rw [Finset.card_pair hc₁_mem.1, hCA_eq2])).symm
            exact havoid_of_disj
              (by rw [hCA_eq, Finset.mem_insert, Finset.mem_singleton]; push Not
                  exact ⟨hc₁_mem.2.1.symm, hv₂_ne_v₀.symm⟩)
              (by rw [hCA_eq, Finset.mem_insert, Finset.mem_singleton]; push Not
                  exact ⟨hc₁_ne_z.symm, hv₂_ne_z.symm⟩)
  have hq_le := hmax G' hG'_conn hG'_free
  linarith

end Lemma36Cases

end Papers.arxiv_2202_09569
