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
# Theorem 1.5 (`n ≥ t + 2`): Elimination of `|A₁| ≥ 3, |A₁₁| ≤ 1`

Proves Case 2 (`|A₁₁| ≤ 1`) under `3 ≤ |A₁|` of Theorem 1.5 (`n ≥ t + 2`) in Zhang–Lou
(`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.false_of_card_nearApexA11_le_one`

## Source correspondence

Corresponds to Case 2 (`|A₁₁| ≤ 1`) of `thm::1.5` (`n ≥ t + 2`) in
`main.tex` (`main.tex:728-760`).

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section CaseA11LeOne

private lemma path_end_of_deg1_a11 {W : Type*} [Fintype W] (k : ℕ) (hk : 2 ≤ k)
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : H ≃g pathGraph k) {p₁ p₂ : W}
    (hp12 : p₁ ≠ p₂) (he1 : (e p₁).val = 0) (hp2_deg : H.degree p₂ ≤ 1) :
    (e p₂).val = k - 1 := by
  have hdeg_path : (pathGraph k).degree (e p₂) ≤ 1 := by
    have hle : ((pathGraph k).neighborFinset (e p₂)).card ≤ (H.neighborFinset p₂).card :=
      Finset.card_le_card_of_injOn (fun j ↦ e.symm j)
        (fun j hj ↦ by
          rw [Finset.mem_coe, mem_neighborFinset] at hj ⊢
          simpa using e.symm.map_rel_iff.mpr hj)
        (fun _ _ _ _ h ↦ e.symm.injective h)
    rw [← card_neighborFinset_eq_degree]
    rw [card_neighborFinset_eq_degree] at hle
    exact hle.trans hp2_deg
  rcases (degree_pathGraph_le_one_iff (by omega) (e p₂)).mp hdeg_path with h0 | htop
  · exact absurd (e.injective (Fin.ext (h0.trans he1.symm))) hp12.symm
  · exact htop

private lemma walk_mem_of_closed_outer {V : Type*} {G : SimpleGraph V} {B D₀ : Finset V}
    (hcl : ∀ x ∈ D₀, ∀ y ∈ B, G.Adj x y → y ∈ D₀)
    {a b : (B : Set V)} (p : (G.induce (B : Set V)).Walk a b) (ha : a.1 ∈ D₀) :
    b.1 ∈ D₀ := by
  induction p with
  | nil => exact ha
  | @cons x y _ hxy _ ih => exact ih (hcl x.1 ha y.1 y.2 hxy)

private lemma exists_inj_idx_of_closed_outer {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : IsStarMinorFree t G) {u : V} (huA : (G.neighborFinset u).card = t - 1) :
    ∀ (m : ℕ) (D : Finset V), D.card = m → D ⊆ outerVerts G u →
      (∀ x ∈ D, ∀ y ∈ outerVerts G u, G.Adj x y → y ∈ D) →
      ∃ idx : D → Fin D.card, Function.Injective idx ∧
        ∀ x y : D, G.Adj x.1 y.1 →
          (idx x).val + 1 = (idx y).val ∨ (idx y).val + 1 = (idx x).val := by
  classical
  let B := outerVerts G u
  let H_B := G.induce (B : Set V)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro D hm hDB hD_closed
    rcases m with _ | m'
    · have hD_emp : D = ∅ := Finset.card_eq_zero.mp hm
      have hEmpty : IsEmpty D := ⟨fun x ↦ Finset.notMem_empty x.1 (hD_emp ▸ x.2)⟩
      exact ⟨isEmptyElim, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
    · obtain ⟨d, hdD⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      obtain ⟨w, hwB, hw_sec, hr_wd⟩ := exists_secondNbr_reachable_in_outerVerts hconn (hDB hdD)
      have hwD : w ∈ D := by
        obtain ⟨p⟩ := hr_wd.symm
        exact walk_mem_of_closed_outer hD_closed p hdD
      let C := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w, hwB⟩ ⟨b, hb⟩
      have hCD : C ⊆ D := fun b hb ↦ by
        obtain ⟨_, _, ⟨p⟩⟩ := Finset.mem_filter.mp hb
        exact walk_mem_of_closed_outer hD_closed p hwD
      have hwC : w ∈ C := Finset.mem_filter.mpr ⟨hwB, hwB, .refl _⟩
      have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨w, hwC⟩
      have hC_conn : (G.induce (C : Set V)).Connected :=
        reachComp_connected hwB fun b ↦ Finset.mem_filter.trans
          ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
      have hC_deg2 : ∀ x : (C : Set V), (G.induce (C : Set V)).degree x ≤ 2 := fun x ↦
        (induce_degree_le_inter (Finset.filter_subset _ _) x).trans
          (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hDB (hCD x.2))).1
      have hw_deg1 : (G.induce (C : Set V)).degree ⟨w, hwC⟩ ≤ 1 :=
        (induce_degree_le_inter (Finset.filter_subset _ _) ⟨w, hwC⟩).trans
          ((card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hwB).2 hw_sec)
      obtain ⟨eC, _⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C.card
        (G.induce (C : Set V)) (Fintype.card_coe C) hC_conn hC_deg2 ⟨w, hwC⟩ hw_deg1
      let D' := D \ C
      have hD'B : D' ⊆ B := Finset.sdiff_subset.trans hDB
      have hD'_closed : ∀ x ∈ D', ∀ y ∈ B, G.Adj x y → y ∈ D' := fun x hx y hy hxy ↦ by
        obtain ⟨hxD, hxC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hD_closed x hxD y hy hxy, fun hyC ↦ hxC ?_⟩
        obtain ⟨_, _, hry⟩ := Finset.mem_filter.mp hyC
        have hadj : H_B.Adj ⟨y, hy⟩ ⟨x, hDB hxD⟩ := hxy.symm
        exact Finset.mem_filter.mpr ⟨hDB hxD, hDB hxD, hry.trans hadj.reachable⟩
      have hcard_sum : C.card + D'.card = D.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card hCD
      obtain ⟨idx', hidx'_inj, hidx'_adj⟩ :=
        ih D'.card (by omega) D' rfl hD'B hD'_closed
      let idx : D → Fin D.card := fun x ↦
        if hxC : x.1 ∈ C then ⟨(eC ⟨x.1, hxC⟩).val, by have := (eC ⟨x.1, hxC⟩).isLt; omega⟩
        else ⟨C.card + (idx' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxC⟩⟩).val,
          by have := (idx' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxC⟩⟩).isLt; omega⟩
      refine ⟨idx, fun a b hab ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [idx] at hab
        by_cases haC : a.1 ∈ C <;> by_cases hbC : b.1 ∈ C
        · simp only [haC, hbC, ↓reduceDIte, Fin.ext_iff] at hab
          exact Subtype.ext
            (congrArg (fun z : (C : Set V) ↦ z.1) (eC.injective (Fin.ext hab)))
        · have := (eC ⟨a.1, haC⟩).isLt
          simp only [haC, hbC, ↓reduceDIte, Fin.ext_iff] at hab; omega
        · have := (eC ⟨b.1, hbC⟩).isLt
          simp only [haC, hbC, ↓reduceDIte, Fin.ext_iff] at hab; omega
        · simp only [haC, hbC, ↓reduceDIte, Fin.ext_iff] at hab
          have heq := hidx'_inj (Fin.ext (by omega :
            (idx' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haC⟩⟩).val =
              (idx' ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hbC⟩⟩).val))
          exact Subtype.ext (congrArg (fun z : (D' : Set V) ↦ z.1) heq)
      · have hxy_same : x.1 ∈ C ↔ y.1 ∈ C := by
          refine ⟨fun hxC ↦ ?_, fun hyC ↦ ?_⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hxC
            have hadj : H_B.Adj ⟨x.1, hDB x.2⟩ ⟨y.1, hDB y.2⟩ := hxy
            exact Finset.mem_filter.mpr ⟨hDB y.2, hDB y.2, hr.trans hadj.reachable⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hyC
            have hadj : H_B.Adj ⟨y.1, hDB y.2⟩ ⟨x.1, hDB x.2⟩ := hxy.symm
            exact Finset.mem_filter.mpr ⟨hDB x.2, hDB x.2, hr.trans hadj.reachable⟩
        dsimp only [idx]
        by_cases hxC : x.1 ∈ C
        · have hyC := hxy_same.mp hxC
          simp only [hxC, hyC, ↓reduceDIte]
          exact pathGraph_adj.mp (eC.map_rel_iff.mpr
            (show (G.induce (C : Set V)).Adj ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ from hxy))
        · have hyC := mt hxy_same.mpr hxC
          simp only [hxC, hyC, ↓reduceDIte]
          have := hidx'_adj ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxC⟩⟩
            ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyC⟩⟩ hxy
          omega

private lemma exists_inj_hom_of_switched {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G G' : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) {u v₀ v_k w₀ w_k : V}
    (huA : (G.neighborFinset u).card = t - 1)
    (hv₀A : v₀ ∈ G.neighborFinset u) (hv_kA : v_k ∈ G.neighborFinset u) (hv₀_ne_k : v₀ ≠ v_k)
    (hw₀B : w₀ ∈ outerVerts G u) (hw_kB : w_k ∈ outerVerts G u)
    (idx : outerVerts G u → Fin (n - t)) (hidx_inj : Function.Injective idx)
    (hidx_w0 : (idx ⟨w₀, hw₀B⟩).val = 0) (hidx_wk : (idx ⟨w_k, hw_kB⟩).val = n - t - 1)
    (hG'_AB : ∀ {a b : V}, a ∈ insert u (G.neighborFinset u) → b ∈ outerVerts G u →
      G'.Adj a b → (a = v₀ ∧ b = w₀) ∨ (a = v_k ∧ b = w_k))
    (hG'_no_v0vk : ¬ G'.Adj v₀ v_k)
    (hG'_B : ∀ {x y : V} (hx : x ∈ outerVerts G u) (hy : y ∈ outerVerts G u), G'.Adj x y →
      (idx ⟨x, hx⟩).val + 1 = (idx ⟨y, hy⟩).val ∨ (idx ⟨y, hy⟩).val + 1 = (idx ⟨x, hx⟩).val) :
    ∃ f : G' →g subdividedCompleteGraph t n, Function.Injective f := by
  classical
  let B := outerVerts G u
  let R := ((G.neighborFinset u).erase v₀).erase v_k
  have hv_k_er : v_k ∈ (G.neighborFinset u).erase v₀ := Finset.mem_erase.mpr ⟨hv₀_ne_k.symm, hv_kA⟩
  have hR_card : R.card = t - 3 := by
    rw [Finset.card_erase_of_mem hv_k_er, Finset.card_erase_of_mem hv₀A, huA]; omega
  let gR : (R : Set V) ≃ Fin (t - 3) := Fintype.equivFinOfCardEq (by simp [hR_card])
  have hu_v0 : u ≠ v₀ := ((G.mem_neighborFinset u v₀).mp hv₀A).ne
  have hu_vk : u ≠ v_k := ((G.mem_neighborFinset u v_k).mp hv_kA).ne
  let toInl : V → Fin t := fun y ↦
    if y = v₀ then ⟨0, by omega⟩
    else if y = v_k then ⟨1, by omega⟩
    else if y = u then ⟨2, by omega⟩
    else if hyR : y ∈ R then ⟨(gR ⟨y, hyR⟩).val + 3, by omega⟩
    else ⟨0, by omega⟩
  let toSum : V → Fin t ⊕ Fin (n - t) := fun y ↦
    if hyB : y ∈ B then .inr (idx ⟨y, hyB⟩) else .inl (toInl y)
  have hpart_nonB : ∀ {y : V}, y ∉ B → y = v₀ ∨ y = v_k ∨ y = u ∨ y ∈ R := fun {y} hyB ↦ by
    rcases mem_apex_trichotomy G u y with hyu | hyA | hyB'
    · exact Or.inr (Or.inr (Or.inl hyu))
    · by_cases h0 : y = v₀
      · exact Or.inl h0
      · by_cases hk : y = v_k
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr
            ⟨hk, Finset.mem_erase.mpr ⟨h0, hyA⟩⟩)))
    · exact absurd hyB' hyB
  have hto_v0 : toInl v₀ = ⟨0, by omega⟩ := by simp [toInl]
  have hto_vk : toInl v_k = ⟨1, by omega⟩ := by simp [toInl, hv₀_ne_k.symm]
  have hto_u : toInl u = ⟨2, by omega⟩ := by simp [toInl, hu_v0, hu_vk]
  have hto_R : ∀ {y} (hy : y ∈ R), toInl y = ⟨(gR ⟨y, hy⟩).val + 3, by omega⟩ :=
    fun {y} hy ↦ by
      have hy_vk : y ≠ v_k := (Finset.mem_erase.mp hy).1
      have hy_v0 : y ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hy_u : y ≠ u :=
        ((G.mem_neighborFinset u y).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).ne'
      simp [toInl, hy_v0, hy_vk, hy_u, hy]
  have hto_inj : ∀ {a b : V}, a ∉ B → b ∉ B → toInl a = toInl b → a = b :=
    fun {a b} haB hbB hab ↦ by
      have hval : (toInl a).val = (toInl b).val := congrArg Fin.val hab
      rcases hpart_nonB haB with ha | ha | ha | haR <;>
        rcases hpart_nonB hbB with hb | hb | hb | hbR
      all_goals
        (try rw [ha] at hval); (try rw [hb] at hval)
        (try rw [hto_v0] at hval); (try rw [hto_vk] at hval)
        (try rw [hto_u] at hval)
        (try rw [hto_R haR] at hval); (try rw [hto_R hbR] at hval)
        simp only at hval
        first
        | exact ha.trans hb.symm
        | omega
        | exact congrArg Subtype.val
            (gR.injective (a₁ := ⟨a, haR⟩) (a₂ := ⟨b, hbR⟩) (Fin.ext (by omega)))
  have hinj : Function.Injective toSum := fun a b hab ↦ by
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · simp only [toSum, haB, hbB, ↓reduceDIte, Sum.inr.injEq] at hab
      exact congrArg Subtype.val (hidx_inj hab)
    · simp only [toSum, haB, hbB, ↓reduceDIte] at hab; cases hab
    · simp only [toSum, haB, hbB, ↓reduceDIte] at hab; cases hab
    · simp only [toSum, haB, hbB, ↓reduceDIte, Sum.inl.injEq] at hab
      exact hto_inj haB hbB hab
  have map_AB : ∀ {a b : V}, a ∉ B → b ∈ B → G'.Adj a b →
      (subdividedCompleteGraph t n).Adj (toSum a) (toSum b) := fun {a b} haB hbB hab ↦ by
    have ha_ins : a ∈ insert u (G.neighborFinset u) := by
      rcases mem_apex_trichotomy G u a with rfl | haA | haB'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem haA
      · exact absurd haB' haB
    simp only [toSum, haB, hbB, ↓reduceDIte, subdividedCompleteGraph_adj_inl_inr]
    rcases hG'_AB ha_ins hbB hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨congrArg Fin.val hto_v0, hidx_w0⟩
    · exact Or.inr ⟨congrArg Fin.val hto_vk, by have := (idx ⟨b, hbB⟩).isLt; omega⟩
  refine ⟨⟨toSum, fun {a b} hab ↦ ?_⟩, hinj⟩
  have hne : toSum a ≠ toSum b := hinj.ne (G'.ne_of_adj hab)
  by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
  · simp only [toSum, haB, hbB, ↓reduceDIte, subdividedCompleteGraph_adj_inr_inr]
    exact hG'_B haB hbB hab
  · exact (map_AB hbB haB hab.symm).symm
  · exact map_AB haB hbB hab
  · simp only [toSum, haB, hbB, ↓reduceDIte, subdividedCompleteGraph_adj_inl_inl,
      completeMinusEdge_adj]
    refine ⟨fun h ↦ hne (by simp [toSum, haB, hbB, h]), ?_⟩
    have h01 : ∀ {z : V}, z ∉ B → ((toInl z).val = 0 → z = v₀) ∧ ((toInl z).val = 1 → z = v_k) :=
      fun {z} hzB ↦ by
        rcases hpart_nonB hzB with hz | hz | hz | hzR
        · rw [hz, hto_v0]; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
        · rw [hz, hto_vk]; exact ⟨fun h ↦ by simp at h, fun _ ↦ rfl⟩
        · rw [hz, hto_u]; exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
        · rw [hto_R hzR]; simp only; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
    · exact hG'_no_v0vk (((h01 haB).1 h0) ▸ ((h01 hbB).2 h1) ▸ hab)
    · exact hG'_no_v0vk (((h01 hbB).1 h0) ▸ ((h01 haB).2 h1) ▸ hab.symm)

private lemma card_sdiff_image_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {T : Finset V}
    {u₀ : V} {wOf : V → V}
    (h_added : G'.edgeFinset \ G.edgeFinset = T.image (fun v ↦ s(u₀, v)))
    (h_deleted : G.edgeFinset \ G'.edgeFinset = T.image (fun v ↦ s(v, wOf v)))
    (hinj_add : Set.InjOn (fun v ↦ s(u₀, v)) (T : Set V))
    (hinj_del : Set.InjOn (fun v ↦ s(v, wOf v)) (T : Set V)) (x : V → ℝ) :
    x ⬝ᵥ ((G'.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
      ∑ v ∈ T, ((x u₀ + x v) ^ 2 - (x v + x (wOf v)) ^ 2) := by
  rw [dotProduct_signlessLapMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset,
    h_added, h_deleted, Finset.sum_image (fun a ha b hb h ↦ hinj_add ha hb h),
    Finset.sum_image (fun a ha b hb h ↦ hinj_del ha hb h), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by simp

/-- **Theorem 1.5 (`n ≥ t + 2`, Case 2 `|A₁₁| ≤ 1`)** (`thm::1.5`, `main.tex:728-760`): if
`3 ≤ |A₁|`, then `|A₁₁| ≤ 1` is impossible. -/
theorem false_of_card_nearApexA11_le_one {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) (hA1_ge3 : 3 ≤ (nearApexA1 G t u).card)
    (hA11_le1 : (nearApexA11 G t u).card ≤ 1) :
    False := by
  classical
  let B := outerVerts G u
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  obtain ⟨h2_sec, _⟩ := two_le_card_secondNbrs ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
  have hB_card : B.card = n - t := card_outerVerts_eq hcard huA (by omega)
  have hA1_sum := card_nearApexA10_add_card_nearApexA11 G t u
  have hA10_ge2 : 2 ≤ (nearApexA10 G t u).card := by omega
  obtain ⟨v_any, hv_any⟩ := Finset.card_pos.mp (by omega : 0 < (nearApexA10 G t u).card)
  obtain ⟨h1_non_any, _⟩ := card_filter_not_adj_nearApexA11_eq_one ht hn hcard hconn hfree hmax
    hx_pos hx_eig hu_max hA1_ge3 hv_any
  have hA11_pos : 0 < (nearApexA11 G t u).card := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun y ↦ ¬ G.Adj v_any y)
      (nearApexA11 G t u))
    omega
  have hA11_card : (nearApexA11 G t u).card = 1 := by omega
  obtain ⟨v₀, hA11_eq⟩ := Finset.card_eq_one.mp hA11_card
  have hv₀_11 : v₀ ∈ nearApexA11 G t u := hA11_eq ▸ Finset.mem_singleton_self v₀
  have hv₀_A1 : v₀ ∈ nearApexA1 G t u := (mem_nearApexA11.mp hv₀_11).1
  have hv₀A : v₀ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u v₀).mpr (mem_nearApexA1.mp hv₀_A1).1
  have hv₀_dB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
    ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hv₀_A1
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hv₀_dB
  have hw₀_in : w₀ ∈ G.neighborFinset v₀ ∩ B := hw₀_eq ▸ Finset.mem_singleton_self w₀
  have hv₀w₀ : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp (Finset.mem_inter.mp hw₀_in).1
  have hw₀B : w₀ ∈ B := (Finset.mem_inter.mp hw₀_in).2
  have hw₀_sec : w₀ ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hw₀B, v₀, hv₀A, hv₀w₀⟩
  have hnot_v0_A10 : ∀ v ∈ nearApexA10 G t u, v ≠ v₀ ∧ ¬ G.Adj v₀ v := fun v hv ↦ by
    have hne : v ≠ v₀ := fun h ↦ Finset.disjoint_left.mp
      (disjoint_nearApexA10_nearApexA11 G t u) hv (h ▸ hv₀_11)
    obtain ⟨h1_non, _⟩ := card_filter_not_adj_nearApexA11_eq_one ht hn hcard hconn hfree hmax
      hx_pos hx_eig hu_max hA1_ge3 hv
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1_non
    have hy_in : y ∈ (nearApexA11 G t u).filter (fun z ↦ ¬ G.Adj v z) :=
      hy_eq ▸ Finset.mem_singleton_self y
    have hy_11 := (Finset.mem_filter.mp hy_in).1
    rw [hA11_eq, Finset.mem_singleton] at hy_11
    have hnv : ¬ G.Adj v y := (Finset.mem_filter.mp hy_in).2
    rw [hy_11] at hnv
    exact ⟨hne, fun h ↦ hnv h.symm⟩
  let H_B := G.induce (B : Set V)
  let C₀ := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w₀, hw₀B⟩ ⟨b, hb⟩
  have hw₀_C0 : w₀ ∈ C₀ := Finset.mem_filter.mpr ⟨hw₀B, hw₀B, .refl _⟩
  have hC0_conn : (G.induce (C₀ : Set V)).Connected :=
    reachComp_connected hw₀B fun b ↦ Finset.mem_filter.trans
      ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
  have hwk_ex : ∃ w_k ∈ secondNbrs G u, w_k ≠ w₀ ∧ (3 ≤ (secondNbrs G u).card → w_k ∉ C₀) := by
    by_cases h3 : 3 ≤ (secondNbrs G u).card
    · have hC0_sec := card_inter_secondNbrs_le_two_of_connected hconn hfree huA ⟨w₀, hw₀_C0⟩
        (Finset.filter_subset _ _) hC0_conn
      have hsub_diff : 0 < (secondNbrs G u \ C₀).card := by
        have h1 := Finset.card_sdiff_add_card_inter (secondNbrs G u) C₀
        rw [Finset.inter_comm] at h1
        omega
      obtain ⟨w_k, hwk_in⟩ := Finset.card_pos.mp hsub_diff
      obtain ⟨hwk_sec, hwk_notC0⟩ := Finset.mem_sdiff.mp hwk_in
      exact ⟨w_k, hwk_sec, fun h ↦ hwk_notC0 (h ▸ hw₀_C0), fun _ ↦ hwk_notC0⟩
    · obtain ⟨w_k, hwk_sec, hwk_ne⟩ := Finset.exists_mem_ne h2_sec w₀
      exact ⟨w_k, hwk_sec, hwk_ne, fun h ↦ absurd h h3⟩
  obtain ⟨w_k, hwk_sec, hw0k_ne, hwk_notC0⟩ := hwk_ex
  have hwk_ne_w0 : w₀ ≠ w_k := hw0k_ne.symm
  obtain ⟨hwk_B, v_k, hvk_A, hvk_wk⟩ := mem_secondNbrs.mp hwk_sec
  have hvk_A1 : v_k ∈ nearApexA1 G t u :=
    secondNbr_adj_mem_nearApexA1 hfree hvk_A hwk_B hvk_wk
  have hvk_ne_v0 : v_k ≠ v₀ := fun h ↦ by
    have : w_k ∈ G.neighborFinset v₀ ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ w_k).mpr (h ▸ hvk_wk), hwk_B⟩
    rw [hw₀_eq, Finset.mem_singleton] at this
    exact hw0k_ne this
  have hvk_10 : v_k ∈ nearApexA10 G t u := by
    rw [← nearApexA10_union_nearApexA11 G t u, Finset.mem_union] at hvk_A1
    refine hvk_A1.resolve_right fun h ↦ hvk_ne_v0 ?_
    rw [hA11_eq, Finset.mem_singleton] at h; exact h
  have hvk_dB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
    ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hvk_A1
  have hvk_B_eq : G.neighborFinset v_k ∩ B = {w_k} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v_k w_k).mpr hvk_wk, hwk_B⟩))
      (by rw [hvk_dB, Finset.card_singleton])).symm
  let T := (nearApexA10 G t u).erase v_k
  have hT_pos : 0 < T.card := by rw [Finset.card_erase_of_mem hvk_10]; omega
  obtain ⟨v_wit, hv_wit⟩ := Finset.card_pos.mp hT_pos
  let wOf : V → V := fun v ↦ if h : ∃ w ∈ B, G.Adj v w then h.choose else w₀
  have hwOf_spec : ∀ v ∈ nearApexA10 G t u,
      wOf v ∈ B ∧ G.Adj v (wOf v) ∧ G.neighborFinset v ∩ B = {wOf v} := fun v hv ↦ by
    have hvA1 := (mem_nearApexA10.mp hv).1
    have hdB := card_neighborFinset_inter_outerVerts_eq_one_of_mem_nearApexA1
      ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max hvA1
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdB
    have hw_in : w ∈ G.neighborFinset v ∩ B := hw_eq ▸ Finset.mem_singleton_self w
    have hex : ∃ w' ∈ B, G.Adj v w' :=
      ⟨w, (Finset.mem_inter.mp hw_in).2,
        (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw_in).1⟩
    have hw_eq' : wOf v ∈ G.neighborFinset v ∩ B := by
      simp only [wOf, hex, ↓reduceDIte]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hex.choose_spec.2,
        hex.choose_spec.1⟩
    have heq : G.neighborFinset v ∩ B = {wOf v} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw_eq')
        (by rw [hdB, Finset.card_singleton])).symm
    exact ⟨(Finset.mem_inter.mp hw_eq').2,
      (G.mem_neighborFinset v _).mp (Finset.mem_inter.mp hw_eq').1, heq⟩
  have hT_x_le : ∀ v ∈ T, x (wOf v) ≤ x v₀ := fun v hv ↦ by
    have hv10 : v ∈ nearApexA10 G t u := (Finset.mem_erase.mp hv).2
    obtain ⟨hwB, hvw, _⟩ := hwOf_spec v hv10
    obtain ⟨hne, hnv⟩ := hnot_v0_A10 v hv10
    exact le_eigenvector_unique_nonNbr_of_mem_nearApexA10 ht hn hcard hconn hfree hmax
      hx_pos hx_eig hu_max hv10 hwB hvw hv₀A hne.symm (fun h ↦ hnv h.symm)
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦
        (G.Adj a b ∧ ¬ ∃ v ∈ T, (a = v ∧ b = wOf v) ∨ (b = v ∧ a = wOf v)) ∨
          (a = v₀ ∧ b ∈ T) ∨ (b = v₀ ∧ a ∈ T)
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨hab, hnd⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
        · refine Or.inl ⟨hab.symm, fun ⟨v, hv, h'⟩ ↦ hnd ⟨v, hv, ?_⟩⟩
          rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, hb⟩)
        · exact Or.inr (Or.inl ⟨rfl, ha⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨haa, _⟩ | ⟨h1, ha⟩ | ⟨h1, ha⟩
        · exact G.loopless.irrefl a haa
        · exact (hnot_v0_A10 _ (Finset.mem_erase.mp ha).2).1 h1
        · exact (hnot_v0_A10 _ (Finset.mem_erase.mp ha).2).1 h1⟩ }
  have hG'_adj_iff : ∀ {a b : V}, G'.Adj a b ↔
      (G.Adj a b ∧ ¬ ∃ v ∈ T, (a = v ∧ b = wOf v) ∨ (b = v ∧ a = wOf v)) ∨
        (a = v₀ ∧ b ∈ T) ∨ (b = v₀ ∧ a ∈ T) := Iff.rfl
  have hT_A : ∀ {v : V}, v ∈ T → v ∈ G.neighborFinset u := fun {v} hv ↦
    (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp (mem_nearApexA10.mp
      (Finset.mem_erase.mp hv).2).1).1
  have h_added : G'.edgeFinset \ G.edgeFinset = T.image (fun v ↦ s(v₀, v)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, hG'_adj_iff, Finset.mem_image,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨(⟨hab, _⟩ | ⟨rfl, hbT⟩ | ⟨rfl, haT⟩), hnab⟩
        · exact absurd hab hnab
        · exact ⟨b, hbT, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, haT, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨v, hvT, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, hvT⟩),
            (hnot_v0_A10 v (Finset.mem_erase.mp hvT).2).2⟩
        · exact ⟨Or.inr (Or.inr ⟨rfl, hvT⟩),
            fun h ↦ (hnot_v0_A10 v (Finset.mem_erase.mp hvT).2).2 h.symm⟩
  have h_deleted : G.edgeFinset \ G'.edgeFinset = T.image (fun v ↦ s(v, wOf v)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, hG'_adj_iff, Finset.mem_image,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨hab, hn⟩
        push Not at hn
        obtain ⟨v, hvT, hv_eq⟩ := hn.1 hab
        rcases hv_eq with ⟨hav, hbw⟩ | ⟨hbv, haw⟩
        · exact ⟨v, hvT, Or.inl ⟨hav.symm, hbw.symm⟩⟩
        · exact ⟨v, hvT, Or.inr ⟨hbv.symm, haw.symm⟩⟩
      · rintro ⟨v, hvT, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · obtain ⟨hwB, hvw, _⟩ := hwOf_spec v (Finset.mem_erase.mp hvT).2
          have hv_nv0 := (hnot_v0_A10 v (Finset.mem_erase.mp hvT).2).1
          have hw_nv0 := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hwB).symm
          refine ⟨hvw, ?_⟩
          rintro (⟨_, hnd⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hnd ⟨v, hvT, Or.inl ⟨rfl, rfl⟩⟩
          · exact hv_nv0 h1
          · exact hw_nv0 h1
        · obtain ⟨hwB, hvw, _⟩ := hwOf_spec v (Finset.mem_erase.mp hvT).2
          have hv_nv0 := (hnot_v0_A10 v (Finset.mem_erase.mp hvT).2).1
          have hw_nv0 := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hwB).symm
          refine ⟨hvw.symm, ?_⟩
          rintro (⟨_, hnd⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hnd ⟨v, hvT, Or.inr ⟨rfl, rfl⟩⟩
          · exact hw_nv0 h1
          · exact hv_nv0 h1
  have hinj_add : Set.InjOn (fun v ↦ s(v₀, v)) (T : Set V) := fun a ha b hb h ↦ by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, h2⟩
    · rfl
    · exact absurd h2 (hnot_v0_A10 a (Finset.mem_erase.mp ha).2).1
  have hinj_del : Set.InjOn (fun v ↦ s(v, wOf v)) (T : Set V) := fun a ha b hb h ↦ by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨rfl, _⟩ | ⟨h1, _⟩
    · rfl
    · have hbB := (hwOf_spec b (Finset.mem_erase.mp hb).2).1
      exact absurd h1 (ne_of_mem_outerVerts_of_mem_neighborFinset (hT_A ha) hbB)
  have hquad_nn : 0 ≤ x ⬝ᵥ ((G'.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) := by
    rw [card_sdiff_image_edgeFinset_eq h_added h_deleted hinj_add hinj_del]
    refine Finset.sum_nonneg fun v hv ↦ ?_
    have hxv := hT_x_le v hv
    have hx_v : 0 < x v := hx_pos v
    have hx_w : 0 < x (wOf v) := hx_pos (wOf v)
    nlinarith
  have hv₀_nbr : G'.neighborFinset v₀ = G.neighborFinset v₀ ∪ T := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_union, hG'_adj_iff]
    constructor
    · rintro (⟨hG, _⟩ | ⟨_, hyT⟩ | ⟨_, hvT⟩)
      · exact Or.inl hG
      · exact Or.inr hyT
      · exact absurd rfl (hnot_v0_A10 v₀ (Finset.mem_erase.mp hvT).2).1
    · rintro (hG | hyT)
      · refine Or.inl ⟨hG, fun ⟨v, hvT, h⟩ ↦ ?_⟩
        have hv_nv0 := (hnot_v0_A10 v (Finset.mem_erase.mp hvT).2).1
        have hw_nv0 := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A
          (hwOf_spec v (Finset.mem_erase.mp hvT).2).1).symm
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hv_nv0 h1.symm
        · exact hw_nv0 h2.symm
      · exact Or.inr (Or.inl ⟨by simp, hyT⟩)
  have hdisj_v0 : Disjoint (G.neighborFinset v₀) T := by
    rw [Finset.disjoint_left]
    intro y hyG hyT
    exact (hnot_v0_A10 y (Finset.mem_erase.mp hyT).2).2 ((G.mem_neighborFinset v₀ y).mp hyG)
  have hdeg_v0 : G'.degree v₀ = G.degree v₀ + T.card := by
    rw [← card_neighborFinset_eq_degree, hv₀_nbr, Finset.card_union_of_disjoint hdisj_v0,
      card_neighborFinset_eq_degree]
  have hrow_lt : (G.signlessLapMatrix ℝ *ᵥ x) v₀ < (G'.signlessLapMatrix ℝ *ᵥ x) v₀ := by
    rw [signlessLapMatrix_mulVec_apply, signlessLapMatrix_mulVec_apply, hv₀_nbr,
      Finset.sum_union hdisj_v0, hdeg_v0, Nat.cast_add]
    have h1 : 0 < (T.card : ℝ) * x v₀ := mul_pos (Nat.cast_pos.mpr hT_pos) (hx_pos v₀)
    have h2 : 0 < ∑ v ∈ T, x v :=
      lt_of_lt_of_le (hx_pos v_wit) (Finset.single_le_sum (fun v _ ↦ (hx_pos v).le) hv_wit)
    linarith
  have : Nonempty V := hconn.nonempty
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx_pos u).ne' (congrFun h0 u)
  have hq_lt := signlessLapSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt
    hx_ne hx_eig hquad_nn hrow_lt
  have hG'_AB : ∀ {a b : V}, a ∈ insert u (G.neighborFinset u) → b ∈ B →
      G'.Adj a b → (a = v₀ ∧ b = w₀) ∨ (a = v_k ∧ b = w_k) := fun {a b} ha hb hab ↦ by
    have ha_notT_B : ∀ {a : V}, a ∈ insert u (G.neighborFinset u) →
        (a = v₀ ∧ b ∈ T) ∨ (b = v₀ ∧ a ∈ T) → False := fun _ h ↦ by
      rcases h with ⟨_, hbT⟩ | ⟨hbv0, _⟩
      · exact (mem_outerVerts.mp hb).2 ((G.mem_neighborFinset u b).mp (hT_A hbT))
      · subst hbv0
        exact (mem_outerVerts.mp hb).2 ((G.mem_neighborFinset u b).mp hv₀A)
    rcases hab with ⟨hGab, hnd⟩ | h | h
    · rcases Finset.mem_insert.mp ha with rfl | haA
      · exact absurd hGab (mem_outerVerts.mp hb).2
      · rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at haA
        rcases haA with ha0 | ha1
        · exact absurd hGab (not_adj_of_mem_A0_of_mem_outerVerts hfree ha0 hb)
        · rw [← nearApexA10_union_nearApexA11 G t u, Finset.mem_union] at ha1
          rcases ha1 with ha10 | ha11
          · by_cases ha_vk : a = v_k
            · subst ha_vk
              have hb_in : b ∈ G.neighborFinset a ∩ B :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hGab, hb⟩
              rw [hvk_B_eq, Finset.mem_singleton] at hb_in
              exact Or.inr ⟨rfl, hb_in⟩
            · exfalso
              have haT : a ∈ T := Finset.mem_erase.mpr ⟨ha_vk, ha10⟩
              have hb_in : b ∈ G.neighborFinset a ∩ B :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hGab, hb⟩
              rw [(hwOf_spec a ha10).2.2, Finset.mem_singleton] at hb_in
              exact hnd ⟨a, haT, Or.inl ⟨rfl, hb_in⟩⟩
          · rw [hA11_eq, Finset.mem_singleton] at ha11
            subst ha11
            have hb_in : b ∈ G.neighborFinset a ∩ B :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hGab, hb⟩
            rw [hw₀_eq, Finset.mem_singleton] at hb_in
            exact Or.inl ⟨rfl, hb_in⟩
    · exact False.elim (ha_notT_B ha (Or.inl h))
    · exact False.elim (ha_notT_B ha (Or.inr h))
  have hG'_no_v0vk : ¬ G'.Adj v₀ v_k := by
    rintro (⟨hG, _⟩ | ⟨_, hvkT⟩ | ⟨hv0_vk, _⟩)
    · exact (hnot_v0_A10 v_k hvk_10).2 hG
    · exact (Finset.mem_erase.mp hvkT).1 rfl
    · exact hvk_ne_v0 hv0_vk
  have hG'_B_iff : ∀ {x y : V}, x ∈ B → y ∈ B → (G'.Adj x y ↔ G.Adj x y) :=
    fun {x y} hx hy ↦ by
      rw [hG'_adj_iff]
      refine ⟨?_, fun hG ↦ Or.inl ⟨hG, fun ⟨v, hvT, h⟩ ↦ ?_⟩⟩
      · rintro (⟨hG, _⟩ | ⟨hx0, _⟩ | ⟨hy0, _⟩)
        · exact hG
        · exact absurd ((G.mem_neighborFinset u v₀).mp hv₀A) (hx0 ▸ (mem_outerVerts.mp hx).2)
        · exact absurd ((G.mem_neighborFinset u v₀).mp hv₀A) (hy0 ▸ (mem_outerVerts.mp hy).2)
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (ne_of_mem_outerVerts_of_mem_neighborFinset (hT_A hvT) hx).symm h1
        · exact (ne_of_mem_outerVerts_of_mem_neighborFinset (hT_A hvT) hy).symm h1
  have hC_deg2 : ∀ (C' : Finset V), C' ⊆ B → ∀ z : (C' : Set V),
      (G.induce (C' : Set V)).degree z ≤ 2 := fun C' hC' z ↦
    (induce_degree_le_inter hC' z).trans
      (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hC' z.2)).1
  have hC_w_deg1 : ∀ (C' : Finset V), C' ⊆ B → ∀ {w : V} (hw : w ∈ C'), w ∈ secondNbrs G u →
      (G.induce (C' : Set V)).degree ⟨w, hw⟩ ≤ 1 := fun C' hC' {w} hw hw2 ↦
    (induce_degree_le_inter hC' ⟨w, hw⟩).trans
      ((card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hC' hw)).2 hw2)
  have hidx_ex : ∃ idx : B → Fin (n - t), Function.Injective idx ∧
      (idx ⟨w₀, hw₀B⟩).val = 0 ∧ (idx ⟨w_k, hwk_B⟩).val = n - t - 1 ∧
      ∀ {x y : V} (hx : x ∈ B) (hy : y ∈ B), G.Adj x y →
        (idx ⟨x, hx⟩).val + 1 = (idx ⟨y, hy⟩).val ∨
          (idx ⟨y, hy⟩).val + 1 = (idx ⟨x, hx⟩).val := by
    by_cases hreach : H_B.Reachable ⟨w₀, hw₀B⟩ ⟨w_k, hwk_B⟩
    · have hsec_le2 : (secondNbrs G u).card ≤ 2 := by
        by_contra! h3
        exact hwk_notC0 h3 (Finset.mem_filter.mpr ⟨hwk_B, hwk_B, hreach⟩)
      have hsec_eq : secondNbrs G u = {w₀, w_k} :=
        (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hw₀_sec
          · rw [Finset.mem_singleton.mp hy]; exact hwk_sec)
          (by rw [Finset.card_pair hwk_ne_w0]; omega)).symm
      have hB_conn : (G.induce (B : Set V)).Connected := by
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨⟨w₀, hw₀B⟩⟩⟩
        have hto : ∀ z : B, H_B.Reachable ⟨w₀, hw₀B⟩ z := fun z ↦ by
          obtain ⟨w, _, hw2, hr⟩ := exists_secondNbr_reachable_in_outerVerts hconn z.2
          rw [hsec_eq, Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw2 with rfl | rfl
          · exact hr
          · exact hreach.trans hr
        exact (hto a).symm.trans (hto b)
      have hcard_B : Fintype.card (B : Set V) = n - t := (Fintype.card_coe B).trans hB_card
      obtain ⟨e, he0⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one (n - t)
        (G.induce (B : Set V)) hcard_B hB_conn (hC_deg2 B Finset.Subset.rfl) ⟨w₀, hw₀B⟩
        (hC_w_deg1 B Finset.Subset.rfl hw₀B hw₀_sec)
      have he_top := path_end_of_deg1_a11 (n - t) (by omega) e (Subtype.coe_ne_coe.mp hwk_ne_w0)
        he0 (hC_w_deg1 B Finset.Subset.rfl hwk_B hwk_sec)
      exact ⟨e, e.injective, he0, he_top, fun {x y} hx hy hxy ↦
        pathGraph_adj.mp (e.map_rel_iff.mpr
          (show (G.induce (B : Set V)).Adj ⟨_, hx⟩ ⟨_, hy⟩ from hxy))⟩
    · let C_k := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w_k, hwk_B⟩ ⟨b, hb⟩
      have hwk_Ck : w_k ∈ C_k := Finset.mem_filter.mpr ⟨hwk_B, hwk_B, .refl _⟩
      have hCk_conn : (G.induce (C_k : Set V)).Connected :=
        reachComp_connected hwk_B fun b ↦ Finset.mem_filter.trans
          ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
      have hC0_pos : 0 < C₀.card := Finset.card_pos.mpr ⟨w₀, hw₀_C0⟩
      have hCk_pos : 0 < C_k.card := Finset.card_pos.mpr ⟨w_k, hwk_Ck⟩
      have hC0Ck_disj : Disjoint C₀ C_k := by
        rw [Finset.disjoint_left]
        intro b hb0 hbk
        obtain ⟨_, _, hr0⟩ := Finset.mem_filter.mp hb0
        obtain ⟨_, _, hrk⟩ := Finset.mem_filter.mp hbk
        exact hreach (hr0.trans hrk.symm)
      let B_rest := (B \ C₀) \ C_k
      have hB_rest_sub : B_rest ⊆ B := Finset.sdiff_subset.trans Finset.sdiff_subset
      have hC0_sub : C₀ ⊆ B := Finset.filter_subset _ _
      have hCk_sub : C_k ⊆ B := Finset.filter_subset _ _
      have hB_rest_closed : ∀ x ∈ B_rest, ∀ y ∈ B, G.Adj x y → y ∈ B_rest := by
        intro x hx y hy hxy
        rw [Finset.mem_sdiff, Finset.mem_sdiff] at hx ⊢
        have hxB : x ∈ B := hx.1.1
        have hadj : H_B.Adj ⟨y, hy⟩ ⟨x, hxB⟩ := hxy.symm
        refine ⟨⟨hy, fun hy0 ↦ hx.1.2 ?_⟩, fun hyk ↦ hx.2 ?_⟩
        · obtain ⟨_, _, hr0⟩ := Finset.mem_filter.mp hy0
          exact Finset.mem_filter.mpr ⟨hxB, hxB, hr0.trans hadj.reachable⟩
        · obtain ⟨_, _, hrk⟩ := Finset.mem_filter.mp hyk
          exact Finset.mem_filter.mpr ⟨hxB, hxB, hrk.trans hadj.reachable⟩
      have hcard_split : C₀.card + B_rest.card + C_k.card = n - t := by
        have h1 : (B \ C₀).card + C₀.card = B.card := Finset.card_sdiff_add_card_eq_card hC0_sub
        have hCk_sub2 : C_k ⊆ B \ C₀ :=
          Finset.subset_sdiff.mpr ⟨hCk_sub, hC0Ck_disj.symm⟩
        have h2 : B_rest.card + C_k.card = (B \ C₀).card :=
          Finset.card_sdiff_add_card_eq_card hCk_sub2
        omega
      obtain ⟨e₀, he₀⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C₀.card
        (G.induce (C₀ : Set V)) (Fintype.card_coe C₀) hC0_conn (hC_deg2 C₀ hC0_sub) ⟨w₀, hw₀_C0⟩
        (hC_w_deg1 C₀ hC0_sub hw₀_C0 hw₀_sec)
      obtain ⟨e_k, he_k⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C_k.card
        (G.induce (C_k : Set V)) (Fintype.card_coe C_k) hCk_conn (hC_deg2 C_k hCk_sub) ⟨w_k, hwk_Ck⟩
        (hC_w_deg1 C_k hCk_sub hwk_Ck hwk_sec)
      obtain ⟨idxRest, hidxRest_inj, hidxRest_adj⟩ :=
        exists_inj_idx_of_closed_outer hconn hfree huA B_rest.card B_rest rfl hB_rest_sub
          hB_rest_closed
      have hmem_rest : ∀ {b : V}, b ∈ B → b ∉ C₀ → b ∉ C_k → b ∈ B_rest := fun hb h0 hk ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, h0⟩, hk⟩
      let idx : B → Fin (n - t) := fun b ↦
        if hb0 : b.1 ∈ C₀ then
          ⟨(e₀ ⟨b.1, hb0⟩).val, by have := (e₀ ⟨b.1, hb0⟩).isLt; omega⟩
        else if hbk : b.1 ∈ C_k then
          ⟨C₀.card + B_rest.card + (C_k.card - 1 - (e_k ⟨b.1, hbk⟩).val),
            by have := (e_k ⟨b.1, hbk⟩).isLt; omega⟩
        else
          ⟨C₀.card + (idxRest ⟨b.1, hmem_rest b.2 hb0 hbk⟩).val,
            by have := (idxRest ⟨b.1, hmem_rest b.2 hb0 hbk⟩).isLt; omega⟩
      have hwk_notC0' : w_k ∉ C₀ := fun h ↦ Finset.disjoint_left.mp hC0Ck_disj h hwk_Ck
      refine ⟨idx, fun a b hab ↦ ?_, ?_, ?_, fun {x y} hx hy hxy ↦ ?_⟩
      · dsimp only [idx] at hab
        by_cases ha0 : a.1 ∈ C₀ <;> by_cases hb0 : b.1 ∈ C₀
        · simp only [ha0, hb0, ↓reduceDIte, Fin.ext_iff] at hab
          have heq : (⟨a.1, ha0⟩ : (C₀ : Set V)) = ⟨b.1, hb0⟩ := e₀.injective (Fin.ext hab)
          exact Subtype.ext (congrArg (fun z : (C₀ : Set V) ↦ z.1) heq)
        · have := (e₀ ⟨a.1, ha0⟩).isLt
          simp only [ha0, hb0, ↓reduceDIte] at hab
          split_ifs at hab with hbk <;> simp only [Fin.ext_iff] at hab <;> omega
        · have := (e₀ ⟨b.1, hb0⟩).isLt
          simp only [ha0, hb0, ↓reduceDIte] at hab
          split_ifs at hab with hak <;> simp only [Fin.ext_iff] at hab <;> omega
        · by_cases hak : a.1 ∈ C_k <;> by_cases hbk : b.1 ∈ C_k
          · simp only [ha0, hb0, hak, hbk, ↓reduceDIte, Fin.ext_iff] at hab
            have := (e_k ⟨a.1, hak⟩).isLt
            have := (e_k ⟨b.1, hbk⟩).isLt
            have heq : (⟨a.1, hak⟩ : (C_k : Set V)) = ⟨b.1, hbk⟩ :=
              e_k.injective (Fin.ext (by omega))
            exact Subtype.ext (congrArg (fun z : (C_k : Set V) ↦ z.1) heq)
          · have := (e_k ⟨a.1, hak⟩).isLt
            have := (idxRest ⟨b.1, hmem_rest b.2 hb0 hbk⟩).isLt
            simp only [ha0, hb0, hak, hbk, ↓reduceDIte, Fin.ext_iff] at hab; omega
          · have := (e_k ⟨b.1, hbk⟩).isLt
            have := (idxRest ⟨a.1, hmem_rest a.2 ha0 hak⟩).isLt
            simp only [ha0, hb0, hak, hbk, ↓reduceDIte, Fin.ext_iff] at hab; omega
          · simp only [ha0, hb0, hak, hbk, ↓reduceDIte, Fin.ext_iff] at hab
            have heq : (⟨a.1, hmem_rest a.2 ha0 hak⟩ : (B_rest : Set V)) =
                ⟨b.1, hmem_rest b.2 hb0 hbk⟩ :=
              hidxRest_inj (Fin.ext (by omega :
                (idxRest ⟨a.1, hmem_rest a.2 ha0 hak⟩).val =
                  (idxRest ⟨b.1, hmem_rest b.2 hb0 hbk⟩).val))
            exact Subtype.ext (congrArg (fun z : (B_rest : Set V) ↦ z.1) heq)
      · dsimp only [idx]; simp only [hw₀_C0, ↓reduceDIte, he₀]
      · dsimp only [idx]; simp only [hwk_notC0', hwk_Ck, ↓reduceDIte, he_k]; omega
      · have hxy_C0 : x ∈ C₀ ↔ y ∈ C₀ := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr
              ⟨hy, hy, hr.trans (Adj.reachable (show H_B.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr
              ⟨hx, hx, hr.trans (Adj.reachable (show H_B.Adj ⟨y, hy⟩ ⟨x, hx⟩ from hxy.symm))⟩
        have hxy_Ck : x ∈ C_k ↔ y ∈ C_k := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr
              ⟨hy, hy, hr.trans (Adj.reachable (show H_B.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr
              ⟨hx, hx, hr.trans (Adj.reachable (show H_B.Adj ⟨y, hy⟩ ⟨x, hx⟩ from hxy.symm))⟩
        dsimp only [idx]
        by_cases hx0 : x ∈ C₀
        · have hy0 := hxy_C0.mp hx0
          simp only [hx0, hy0, ↓reduceDIte]
          exact pathGraph_adj.mp (e₀.map_rel_iff.mpr
            (show (G.induce (C₀ : Set V)).Adj ⟨x, hx0⟩ ⟨y, hy0⟩ from hxy))
        · have hy0 := mt hxy_C0.mpr hx0
          by_cases hxk : x ∈ C_k
          · have hyk := hxy_Ck.mp hxk
            simp only [hx0, hy0, hxk, hyk, ↓reduceDIte]
            have hadj := pathGraph_adj.mp (e_k.map_rel_iff.mpr
              (show (G.induce (C_k : Set V)).Adj ⟨x, hxk⟩ ⟨y, hyk⟩ from hxy))
            have h1 := (e_k ⟨x, hxk⟩).isLt
            have h2 := (e_k ⟨y, hyk⟩).isLt
            omega
          · have hyk := mt hxy_Ck.mpr hxk
            simp only [hx0, hy0, hxk, hyk, ↓reduceDIte]
            have hadj := hidxRest_adj ⟨x, hmem_rest hx hx0 hxk⟩ ⟨y, hmem_rest hy hy0 hyk⟩ hxy
            omega
  obtain ⟨idx, hidx_inj, hidx_w0, hidx_wk, hidx_adj⟩ := hidx_ex
  obtain ⟨f, hinj⟩ := exists_inj_hom_of_switched ht hn hcard huA hv₀A hvk_A hvk_ne_v0.symm
    hw₀B hwk_B idx hidx_inj hidx_w0 hidx_wk hG'_AB hG'_no_v0vk
    (fun hx hy hxy ↦ hidx_adj hx hy ((hG'_B_iff hx hy).mp hxy))
  exact false_of_lt_hom_subdividedCompleteGraph ht (by omega) hcard hmax hq_lt f hinj

end CaseA11LeOne

end Papers.arxiv_2202_09569
