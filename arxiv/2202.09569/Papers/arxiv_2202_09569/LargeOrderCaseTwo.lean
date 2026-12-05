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
# Theorem 1.5 (`n ≥ t + 2`): The `|A₁| = 2` Branch

Proves that any connected `n`-vertex `K_{1,t}`-minor-free Q-index maximizer (`t ≥ 3`, `n ≥ t + 2`)
with `|A₁| = 2` around a Perron-maximum vertex `u*` is isomorphic to `subdividedCompleteGraph t n`
(`S^{n-t}(K_t)`).

## Main declarations

- `Papers.arxiv_2202_09569.exists_iso_subdividedCompleteGraph_of_card_nearApexA1_eq_two`

## Source correspondence

Corresponds to the `|A₁| = 2` branch of `thm::1.5` (`n ≥ t + 2`) in
`main.tex` (`arXiv:2202.09569`, `main.tex:645-647`).

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section CaseA1EqTwo

private lemma path_hom_of_A1_pair {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G G₀ : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) {u a₁ a₂ w₁ w₂ : V}
    (huA : (G.neighborFinset u).card = t - 1) (hA1_eq : nearApexA1 G t u = {a₁, a₂})
    (ha12 : a₁ ≠ a₂) (hw₁B : w₁ ∈ outerVerts G u) (hw₂B : w₂ ∈ outerVerts G u)
    (idx : outerVerts G u → Fin (n - t))
    (hidx_inj : Function.Injective idx) (hidx_w1 : (idx ⟨w₁, hw₁B⟩).val = 0)
    (hidx_w2 : (idx ⟨w₂, hw₂B⟩).val = n - t - 1)
    (hG₀_AB : ∀ {a b : V}, a ∈ insert u (G.neighborFinset u) → b ∈ outerVerts G u → G₀.Adj a b →
      (a = a₁ ∧ b = w₁) ∨ (a = a₂ ∧ b = w₂))
    (hG₀_no_a12 : ¬ G₀.Adj a₁ a₂)
    (hG₀_B : ∀ {x y : V}, x ∈ outerVerts G u → y ∈ outerVerts G u → G₀.Adj x y →
      (∀ h1 : x ∈ outerVerts G u, ∀ h2 : y ∈ outerVerts G u,
        (idx ⟨x, h1⟩).val + 1 = (idx ⟨y, h2⟩).val ∨ (idx ⟨y, h2⟩).val + 1 = (idx ⟨x, h1⟩).val)) :
    ∃ f : G₀ →g subdividedCompleteGraph t n, Function.Injective f := by
  classical
  let B := outerVerts G u
  let A₀ := nearApexA0 G t u
  have hA₀_card : A₀.card = t - 3 := by
    have hsum := card_nearApexA0_add_card_nearApexA1 G t u
    rw [← card_neighborFinset_eq_degree, huA, hA1_eq, Finset.card_pair ha12] at hsum
    dsimp only [A₀]; omega
  let gA₀ : (A₀ : Set V) ≃ Fin (t - 3) := Fintype.equivFinOfCardEq (by simp [hA₀_card])
  have ha₁A1 : a₁ ∈ nearApexA1 G t u := hA1_eq ▸ Finset.mem_insert_self _ _
  have ha₂A1 : a₂ ∈ nearApexA1 G t u :=
    hA1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha₁A : a₁ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u a₁).mpr (mem_nearApexA1.mp ha₁A1).1
  have ha₂A : a₂ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u a₂).mpr (mem_nearApexA1.mp ha₂A1).1
  have hua₁ : u ≠ a₁ := ((G.mem_neighborFinset u a₁).mp ha₁A).ne
  have hua₂ : u ≠ a₂ := ((G.mem_neighborFinset u a₂).mp ha₂A).ne
  let toSum : V → Fin t ⊕ Fin (n - t) := fun y ↦
    if y = a₁ then .inl ⟨0, by omega⟩
    else if y = a₂ then .inl ⟨1, by omega⟩
    else if y = u then .inl ⟨2, by omega⟩
    else if hy0 : y ∈ A₀ then .inl ⟨(gA₀ ⟨y, hy0⟩).val + 3, by omega⟩
    else if hyB : y ∈ B then .inr (idx ⟨y, hyB⟩)
    else .inl ⟨0, by omega⟩
  have hpart : ∀ y : V, y = a₁ ∨ y = a₂ ∨ y = u ∨ y ∈ A₀ ∨ y ∈ B := fun y ↦ by
    rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
    · exact Or.inr (Or.inr (Or.inl hyu))
    · rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at hyA
      rcases hyA with hy0 | hy1
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy0)))
      · rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with hy1 | hy2
        · exact Or.inl hy1
        · exact Or.inr (Or.inl hy2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hyB)))
  have hto_a₁ : toSum a₁ = .inl ⟨0, by omega⟩ := by simp [toSum]
  have hto_a₂ : toSum a₂ = .inl ⟨1, by omega⟩ := by simp [toSum, ha12.symm]
  have hto_u : toSum u = .inl ⟨2, by omega⟩ := by simp [toSum, hua₁, hua₂]
  have hto_A₀ : ∀ {y} (hy : y ∈ A₀), toSum y = .inl ⟨(gA₀ ⟨y, hy⟩).val + 3, by omega⟩ :=
    fun {y} hy ↦ by
      have h1 : y ≠ a₁ := fun h ↦ Finset.disjoint_left.mp
        (disjoint_nearApexA0_nearApexA1 G t u) hy (h ▸ ha₁A1)
      have h2 : y ≠ a₂ := fun h ↦ Finset.disjoint_left.mp
        (disjoint_nearApexA0_nearApexA1 G t u) hy (h ▸ ha₂A1)
      have h3 : y ≠ u := fun h ↦ G.loopless.irrefl u (h ▸ (mem_nearApexA0.mp hy).1)
      simp [toSum, h1, h2, h3, hy]
  have hto_B : ∀ {y} (hy : y ∈ B), toSum y = .inr (idx ⟨y, hy⟩) := fun {y} hy ↦ by
    have h1 := (ne_of_mem_outerVerts_of_mem_neighborFinset ha₁A hy).symm
    have h2 := (ne_of_mem_outerVerts_of_mem_neighborFinset ha₂A hy).symm
    have h3 := (mem_outerVerts.mp hy).1
    have h4 : y ∉ A₀ := fun h ↦
      (mem_outerVerts.mp hy).2 (mem_nearApexA0.mp h).1
    simp [toSum, h1, h2, h3, h4, hy]
  have hval : ∀ z : V, (z = a₁ ∧ toSum z = .inl ⟨0, by omega⟩) ∨
      (z = a₂ ∧ toSum z = .inl ⟨1, by omega⟩) ∨
      (z = u ∧ toSum z = .inl ⟨2, by omega⟩) ∨
      (∃ hz : z ∈ A₀, toSum z = .inl ⟨(gA₀ ⟨z, hz⟩).val + 3, by omega⟩) ∨
      (∃ hz : z ∈ B, toSum z = .inr (idx ⟨z, hz⟩)) := fun z ↦ by
    rcases hpart z with hz | hz | hz | hz0 | hzB
    · exact Or.inl ⟨hz, hz ▸ hto_a₁⟩
    · exact Or.inr (Or.inl ⟨hz, hz ▸ hto_a₂⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hz, hz ▸ hto_u⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz0, hto_A₀ hz0⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hzB, hto_B hzB⟩)))
  have hinj : Function.Injective toSum := fun x y hxy ↦ by
    rcases hval x with ⟨hx_eq, hx⟩ | ⟨hx_eq, hx⟩ | ⟨hx_eq, hx⟩ | ⟨hx0, hx⟩ | ⟨hxB, hx⟩ <;>
      rcases hval y with ⟨hy_eq, hy⟩ | ⟨hy_eq, hy⟩ | ⟨hy_eq, hy⟩ | ⟨hy0, hy⟩ | ⟨hyB, hy⟩ <;>
      rw [hx, hy] at hxy
    all_goals try exact hx_eq.trans hy_eq.symm
    all_goals try (simp only [Sum.inl.injEq, Fin.ext_iff, reduceCtorEq] at hxy; try omega)
    · have : (gA₀ ⟨x, hx0⟩).val = (gA₀ ⟨y, hy0⟩).val := by omega
      exact congrArg Subtype.val (gA₀.injective (Fin.ext this))
    · exact congrArg Subtype.val (hidx_inj (Sum.inr.inj hxy))
  have map_AB : ∀ {a b : V}, (a = a₁ ∨ a = a₂ ∨ a = u ∨ a ∈ A₀) → b ∈ B → G₀.Adj a b →
      (subdividedCompleteGraph t n).Adj (toSum a) (toSum b) := fun {a b} ha hb hab ↦ by
    have ha_ins : a ∈ insert u (G.neighborFinset u) := by
      rcases ha with ha_eq | ha_eq | ha_eq | ha0
      · exact ha_eq ▸ Finset.mem_insert_of_mem ha₁A
      · exact ha_eq ▸ Finset.mem_insert_of_mem ha₂A
      · exact ha_eq ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset u a).mpr (mem_nearApexA0.mp ha0).1)
    rcases hG₀_AB ha_ins hb hab with ⟨ha1, hbw₁⟩ | ⟨ha2, hbw₂⟩
    · rw [ha1, hbw₁, hto_a₁, hto_B hw₁B, subdividedCompleteGraph_adj_inl_inr]
      exact Or.inl ⟨rfl, hidx_w1⟩
    · rw [ha2, hbw₂, hto_a₂, hto_B hw₂B, subdividedCompleteGraph_adj_inl_inr]
      exact Or.inr ⟨rfl, by have := (idx ⟨w₂, hw₂B⟩).isLt; omega⟩
  refine ⟨⟨toSum, fun {a b} hab ↦ ?_⟩, hinj⟩
  have hne : toSum a ≠ toSum b := hinj.ne (G₀.ne_of_adj hab)
  rcases hpart a with rfl | rfl | rfl | ha0 | haB <;>
    rcases hpart b with rfl | rfl | rfl | hb0 | hbB
  · exact absurd rfl (G₀.ne_of_adj hab)
  · exact absurd hab hG₀_no_a12
  · simp [hto_a₁, hto_u, completeMinusEdge_adj]
  · rw [hto_a₁, hto_A₀ hb0, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    simp [Fin.ext_iff]
  · exact map_AB (Or.inl rfl) hbB hab
  · exact absurd hab.symm hG₀_no_a12
  · exact absurd rfl (G₀.ne_of_adj hab)
  · simp [hto_a₂, hto_u, completeMinusEdge_adj]
  · rw [hto_a₂, hto_A₀ hb0, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    simp [Fin.ext_iff]
  · exact map_AB (Or.inr (Or.inl rfl)) hbB hab
  · simp [hto_u, hto_a₁, completeMinusEdge_adj]
  · simp [hto_u, hto_a₂, completeMinusEdge_adj]
  · exact absurd rfl (G₀.ne_of_adj hab)
  · rw [hto_u, hto_A₀ hb0, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    simp [Fin.ext_iff]
  · exact map_AB (Or.inr (Or.inr (Or.inl rfl))) hbB hab
  · rw [hto_A₀ ha0, hto_a₁, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    simp [Fin.ext_iff]
  · rw [hto_A₀ ha0, hto_a₂, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    simp [Fin.ext_iff]
  · rw [hto_A₀ ha0, hto_u, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    simp [Fin.ext_iff]
  · rw [hto_A₀ ha0, hto_A₀ hb0, subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj]
    rw [hto_A₀ ha0, hto_A₀ hb0] at hne
    simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff] at hne ⊢
    exact ⟨fun h ↦ hne (by rw [h]), by omega⟩
  · exact map_AB (Or.inr (Or.inr (Or.inr ha0))) hbB hab
  · exact (map_AB (Or.inl rfl) haB hab.symm).symm
  · exact (map_AB (Or.inr (Or.inl rfl)) haB hab.symm).symm
  · exact (map_AB (Or.inr (Or.inr (Or.inl rfl))) haB hab.symm).symm
  · exact (map_AB (Or.inr (Or.inr (Or.inr hb0))) haB hab.symm).symm
  · rw [hto_B haB, hto_B hbB, subdividedCompleteGraph_adj_inr_inr]
    exact hG₀_B haB hbB hab haB hbB

private lemma path_end_of_deg1 {W : Type*} [Fintype W] (k : ℕ) (hk : 2 ≤ k)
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

/-- **Theorem 1.5 (`n ≥ t + 2`, `|A₁| = 2` branch)** (`thm::1.5`, `main.tex:646-647`): if a
connected `n`-vertex `K_{1,t}`-minor-free maximizer `G` has `|A₁| = 2` around a Perron-maximum
vertex `u*`, then `G ≃g subdividedCompleteGraph t n`. -/
theorem exists_iso_subdividedCompleteGraph_of_card_nearApexA1_eq_two {V : Type*} [Fintype V]
    [DecidableEq V] {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hn : t + 2 ≤ n) (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) (hA1_eq2 : (nearApexA1 G t u).card = 2) :
    Nonempty (G ≃g subdividedCompleteGraph t n) := by
  classical
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  obtain ⟨h2_sec, _⟩ := two_le_card_secondNbrs ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
  have hsec_card : (secondNbrs G u).card = 2 := by
    have := card_secondNbrs_le_card_nearApexA1 hfree huA; omega
  obtain ⟨a₁, ha₁_A1, a₂, ha₂_A1, ha12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (nearApexA1 G t u).card)
  have hA1_eq : nearApexA1 G t u = {a₁, a₂} :=
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ha₁_A1
      · rw [Finset.mem_singleton.mp hy]; exact ha₂_A1)
      (by rw [Finset.card_pair ha12, hA1_eq2])).symm
  have ha₁A : a₁ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u a₁).mpr (mem_nearApexA1.mp ha₁_A1).1
  have ha₂A : a₂ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u a₂).mpr (mem_nearApexA1.mp ha₂_A1).1
  let B := outerVerts G u
  have hB_card : B.card = n - t := card_outerVerts_eq hcard huA (by omega)
  have hsec_sub : ∀ w ∈ secondNbrs G u, ∃ a ∈ nearApexA1 G t u, G.Adj a w := fun w hw ↦ by
    obtain ⟨hwB, a, haA, haw⟩ := mem_secondNbrs.mp hw
    exact ⟨a, secondNbr_adj_mem_nearApexA1 hfree haA hwB haw, haw⟩
  have hna12 : ¬ G.Adj a₁ a₂ := fun hadj ↦ by
    have hsub : (G.neighborFinset u).erase a₁ ⊆ (G.neighborFinset u).filter (G.Adj a₁) := by
      intro y hy
      obtain ⟨hya1, hyA⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_filter.mpr ⟨hyA, ?_⟩
      rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at hyA
      rcases hyA with hy0 | hy1
      · exact (adj_of_mem_nearApexA0 huA hy0 ha₁A hya1.symm).symm
      · rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with hy_eq | hy_eq
        · exact absurd hy_eq hya1
        · exact hy_eq ▸ hadj
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha₁A, huA] at hcard_le
    have := card_filter_adj_le_sub_two_of_mem_A huA ha₁A
    have hne := (mem_nearApexA1.mp ha₁_A1).2
    omega
  have ha₁_ex : ∃ w₁ ∈ secondNbrs G u, G.Adj a₁ w₁ := by
    by_contra! hnot
    have hsub : secondNbrs G u ⊆ G.neighborFinset a₂ ∩ B := fun w hw ↦ by
      obtain ⟨a, ha1, haw⟩ := hsec_sub w hw
      rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with ha_eq | ha_eq
      · exact absurd (ha_eq ▸ haw) (hnot w hw)
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a₂ w).mpr (ha_eq ▸ haw), (mem_secondNbrs.mp hw).1⟩
    have := (Finset.card_le_card hsub).trans
      (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha₂A)
    omega
  have ha₂_ex : ∃ w₂ ∈ secondNbrs G u, G.Adj a₂ w₂ := by
    by_contra! hnot
    have hsub : secondNbrs G u ⊆ G.neighborFinset a₁ ∩ B := fun w hw ↦ by
      obtain ⟨a, ha1, haw⟩ := hsec_sub w hw
      rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with ha_eq | ha_eq
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a₁ w).mpr (ha_eq ▸ haw), (mem_secondNbrs.mp hw).1⟩
      · exact absurd (ha_eq ▸ haw) (hnot w hw)
    have := (Finset.card_le_card hsub).trans
      (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha₁A)
    omega
  obtain ⟨w₁, hw₁_sec, ha₁w₁⟩ := ha₁_ex
  obtain ⟨w₂, hw₂_sec, ha₂w₂⟩ := ha₂_ex
  have hw₁B : w₁ ∈ B := (mem_secondNbrs.mp hw₁_sec).1
  have hw₂B : w₂ ∈ B := (mem_secondNbrs.mp hw₂_sec).1
  have hw12 : w₁ ≠ w₂ := by
    by_contra heq; subst heq
    have hsub : secondNbrs G u ⊆ {w₁} := fun w hw ↦ by
      obtain ⟨a, ha1, haw⟩ := hsec_sub w hw
      rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at ha1
      rcases ha1 with ha_eq | ha_eq
      · have hle := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha₁A
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hle w
          (Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset a₁ w).mpr (ha_eq ▸ haw), (mem_secondNbrs.mp hw).1⟩)
          w₁ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ w₁).mpr ha₁w₁, hw₁B⟩))
      · have hle := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha₂A
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hle w
          (Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset a₂ w).mpr (ha_eq ▸ haw), (mem_secondNbrs.mp hw).1⟩)
          w₁ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ w₁).mpr ha₂w₂, hw₁B⟩))
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  have hsec_eq : secondNbrs G u = {w₁, w₂} :=
    (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hw₁_sec
      · rw [Finset.mem_singleton.mp hw]; exact hw₂_sec)
      (by rw [Finset.card_pair hw12, hsec_card])).symm
  have ha₁_B : G.neighborFinset a₁ ∩ B = {w₁} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ w₁).mpr ha₁w₁, hw₁B⟩))
      (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha₁A)).symm
  have ha₂_B : G.neighborFinset a₂ ∩ B = {w₂} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ w₂).mpr ha₂w₂, hw₂B⟩))
      (card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA ha₂A)).symm
  have hG_AB : ∀ {a b : V}, a ∈ insert u (G.neighborFinset u) → b ∈ B → G.Adj a b →
      (a = a₁ ∧ b = w₁) ∨ (a = a₂ ∧ b = w₂) := fun {a b} ha hb hab ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haA
    · exact absurd hab (mem_outerVerts.mp hb).2
    · rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at haA
      rcases haA with ha0 | ha1
      · exact absurd hab (not_adj_of_mem_A0_of_mem_outerVerts hfree ha0 hb)
      · rw [hA1_eq, Finset.mem_insert, Finset.mem_singleton] at ha1
        rcases ha1 with ha_eq | ha_eq
        · have : b ∈ G.neighborFinset a₁ ∩ B :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ b).mpr (ha_eq ▸ hab), hb⟩
          rw [ha₁_B, Finset.mem_singleton] at this; exact Or.inl ⟨ha_eq, this⟩
        · have : b ∈ G.neighborFinset a₂ ∩ B :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ b).mpr (ha_eq ▸ hab), hb⟩
          rw [ha₂_B, Finset.mem_singleton] at this; exact Or.inr ⟨ha_eq, this⟩
  have hC_deg2 : ∀ (C₀ : Finset V), C₀ ⊆ B → ∀ y : (C₀ : Set V),
      (G.induce (C₀ : Set V)).degree y ≤ 2 := fun C₀ hC₀ y ↦
    (induce_degree_le_inter hC₀ y).trans
      (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hC₀ y.2)).1
  have hC_w_deg1 : ∀ (C₀ : Finset V), C₀ ⊆ B → ∀ {w : V} (hw : w ∈ C₀), w ∈ secondNbrs G u →
      (G.induce (C₀ : Set V)).degree ⟨w, hw⟩ ≤ 1 := fun C₀ hC₀ {w} hw hw2 ↦
    (induce_degree_le_inter hC₀ ⟨w, hw⟩).trans
      ((card_neighborFinset_inter_outerVerts_le_two hconn hfree huA (hC₀ hw)).2 hw2)
  by_cases hB_conn : (G.induce (B : Set V)).Connected
  · have hcard_B : Fintype.card (B : Set V) = n - t := (Fintype.card_coe B).trans hB_card
    obtain ⟨e, he0⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one (n - t)
      (G.induce (B : Set V)) hcard_B hB_conn (hC_deg2 B Finset.Subset.rfl)
      ⟨w₁, hw₁B⟩ (hC_w_deg1 B Finset.Subset.rfl hw₁B hw₁_sec)
    have he_top : (e ⟨w₂, hw₂B⟩).val = n - t - 1 := path_end_of_deg1 (n - t) (by omega) e
      (Subtype.coe_ne_coe.mp hw12) he0 (hC_w_deg1 B Finset.Subset.rfl hw₂B hw₂_sec)
    obtain ⟨f, hinj⟩ := path_hom_of_A1_pair ht hn hcard huA hA1_eq ha12 hw₁B hw₂B
      e e.injective he0 he_top hG_AB hna12
      (fun hxB hyB hab _ _ ↦ pathGraph_adj.mp (e.map_rel_iff.mpr (show (G.induce (B : Set V)).Adj
        ⟨_, hxB⟩ ⟨_, hyB⟩ from hab)))
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [hcard, Fintype.card_sum, Nat.add_sub_cancel' (by omega : t ≤ n)]⟩
    refine ⟨⟨Equiv.ofBijective f hbij, fun {a b} ↦ ⟨fun h ↦ ?_, fun h ↦ f.map_adj h⟩⟩⟩
    change (subdividedCompleteGraph t n).Adj (f a) (f b) at h
    by_contra hnab
    let G' := addSingleEdge G a b (fun heq ↦ by
      subst heq; exact (subdividedCompleteGraph t n).loopless.irrefl _ h)
    have hlt : G < G' := lt_addSingleEdge _ hnab
    have hq_lt := hconn.signlessLapSpectralRadius_lt_of_lt_left hlt
    let f' : G' →g subdividedCompleteGraph t n :=
      { toFun := f
        map_rel' := fun {x y} hxy ↦ by
          rw [addSingleEdge_adj] at hxy
          rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact f.map_adj hxy
          · exact h
          · exact h.symm }
    exact false_of_lt_hom_subdividedCompleteGraph ht (by omega) hcard hmax hq_lt f' hinj
  · exfalso
    let H_B := G.induce (B : Set V)
    let C₁ := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w₁, hw₁B⟩ ⟨b, hb⟩
    let C₂ := B.filter fun b ↦ ∃ hb : b ∈ B, H_B.Reachable ⟨w₂, hw₂B⟩ ⟨b, hb⟩
    have hC12_disj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp hb1
      obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hb2
      have hw12_reach : H_B.Reachable ⟨w₁, hw₁B⟩ ⟨w₂, hw₂B⟩ := hr1.trans hr2.symm
      apply hB_conn
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨w₁, hw₁B⟩⟩⟩
      have hreach : ∀ z : B, H_B.Reachable ⟨w₁, hw₁B⟩ z := fun z ↦ by
        obtain ⟨w, _, hw_sec, hr⟩ := exists_secondNbr_reachable_in_outerVerts hconn z.2
        rw [hsec_eq, Finset.mem_insert, Finset.mem_singleton] at hw_sec
        rcases hw_sec with rfl | rfl
        · exact hr
        · exact hw12_reach.trans hr
      exact (hreach x).symm.trans (hreach y)
    have hC12_union : C₁ ∪ C₂ = B := by
      ext b
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · rcases Finset.mem_union.mp hb with h | h <;> exact (Finset.mem_filter.mp h).1
      · obtain ⟨w, _, hw_sec, hr⟩ := exists_secondNbr_reachable_in_outerVerts hconn hb
        rw [hsec_eq, Finset.mem_insert, Finset.mem_singleton] at hw_sec
        rcases hw_sec with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hb, hr⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hb, hr⟩)
    have hC1_conn : (G.induce (C₁ : Set V)).Connected :=
      reachComp_connected hw₁B fun b ↦ Finset.mem_filter.trans
        ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
    have hC2_conn : (G.induce (C₂ : Set V)).Connected :=
      reachComp_connected hw₂B fun b ↦ Finset.mem_filter.trans
        ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
    have hw₁_C1 : w₁ ∈ C₁ := Finset.mem_filter.mpr ⟨hw₁B, hw₁B, .refl _⟩
    have hw₂_C2 : w₂ ∈ C₂ := Finset.mem_filter.mpr ⟨hw₂B, hw₂B, .refl _⟩
    have hcard12 : C₁.card + C₂.card = n - t := by
      rw [← Finset.card_union_of_disjoint hC12_disj, hC12_union, hB_card]
    have hC1_pos : 0 < C₁.card := Finset.card_pos.mpr ⟨w₁, hw₁_C1⟩
    have hC2_pos : 0 < C₂.card := Finset.card_pos.mpr ⟨w₂, hw₂_C2⟩
    obtain ⟨e₁, he₁⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C₁.card
      (G.induce (C₁ : Set V)) (Fintype.card_coe C₁) hC1_conn (hC_deg2 C₁ (Finset.filter_subset _ _))
      ⟨w₁, hw₁_C1⟩ (hC_w_deg1 C₁ (Finset.filter_subset _ _) hw₁_C1 hw₁_sec)
    obtain ⟨e₂, he₂⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one C₂.card
      (G.induce (C₂ : Set V)) (Fintype.card_coe C₂) hC2_conn (hC_deg2 C₂ (Finset.filter_subset _ _))
      ⟨w₂, hw₂_C2⟩ (hC_w_deg1 C₂ (Finset.filter_subset _ _) hw₂_C2 hw₂_sec)
    let p₁ : V := (e₁.symm ⟨C₁.card - 1, by omega⟩).1
    let p₂ : V := (e₂.symm ⟨C₂.card - 1, by omega⟩).1
    have hp₁_C1 : p₁ ∈ C₁ := (e₁.symm ⟨C₁.card - 1, by omega⟩).2
    have hp₂_C2 : p₂ ∈ C₂ := (e₂.symm ⟨C₂.card - 1, by omega⟩).2
    have hp₁_B : p₁ ∈ B := (Finset.mem_filter.mp hp₁_C1).1
    have hp₂_B : p₂ ∈ B := (Finset.mem_filter.mp hp₂_C2).1
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦
      Finset.disjoint_left.mp hC12_disj hp₁_C1 (h ▸ hp₂_C2)
    have hnp₁₂ : ¬ G.Adj p₁ p₂ := fun hadj ↦ by
      obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp hp₁_C1
      have hr12 : H_B.Reachable ⟨w₁, hw₁B⟩ ⟨p₂, hp₂_B⟩ :=
        hr1.trans (Adj.reachable (show H_B.Adj ⟨p₁, hp₁_B⟩ ⟨p₂, hp₂_B⟩ from hadj))
      exact Finset.disjoint_left.mp hC12_disj
        (Finset.mem_filter.mpr ⟨hp₂_B, hp₂_B, hr12⟩) hp₂_C2
    let G' := addSingleEdge G p₁ p₂ hp₁₂
    have hq_lt := hconn.signlessLapSpectralRadius_lt_of_lt_left (lt_addSingleEdge hp₁₂ hnp₁₂)
    have hmem_C2 : ∀ {b : V}, b ∈ B → b ∉ C₁ → b ∈ C₂ := fun {b} hb hb1 ↦
      (Finset.mem_union.mp (hC12_union.symm ▸ hb)).resolve_left hb1
    let idx : B → Fin (n - t) := fun b ↦
      if hb1 : b.1 ∈ C₁ then ⟨(e₁ ⟨b.1, hb1⟩).val, by have := (e₁ ⟨b.1, hb1⟩).isLt; omega⟩
      else ⟨C₁.card + (C₂.card - 1 - (e₂ ⟨b.1, hmem_C2 b.2 hb1⟩).val),
        by have := (e₂ ⟨b.1, hmem_C2 b.2 hb1⟩).isLt; omega⟩
    have hidx_inj : Function.Injective idx := fun a b hab ↦ by
      dsimp only [idx] at hab
      by_cases ha1 : a.1 ∈ C₁ <;> by_cases hb1 : b.1 ∈ C₁
      · simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab
        have h1 : (⟨a.1, ha1⟩ : (C₁ : Set V)) = ⟨b.1, hb1⟩ := e₁.injective (Fin.ext hab)
        exact Subtype.ext (congrArg (fun z : (C₁ : Set V) ↦ z.1) h1)
      · have := (e₁ ⟨a.1, ha1⟩).isLt
        simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab; omega
      · have := (e₁ ⟨b.1, hb1⟩).isLt
        simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab; omega
      · simp only [ha1, hb1, ↓reduceDIte, Fin.ext_iff] at hab
        have hlt_a := (e₂ ⟨a.1, hmem_C2 a.2 ha1⟩).isLt
        have hlt_b := (e₂ ⟨b.1, hmem_C2 b.2 hb1⟩).isLt
        have h2 : (⟨a.1, hmem_C2 a.2 ha1⟩ : (C₂ : Set V)) = ⟨b.1, hmem_C2 b.2 hb1⟩ :=
          e₂.injective (Fin.ext (by omega))
        exact Subtype.ext (congrArg (fun z : (C₂ : Set V) ↦ z.1) h2)
    have hidx_w1 : (idx ⟨w₁, hw₁B⟩).val = 0 := by simp [idx, hw₁_C1, he₁]
    have hidx_w2 : (idx ⟨w₂, hw₂B⟩).val = n - t - 1 := by
      have hw₂_not1 : w₂ ∉ C₁ := fun h ↦ Finset.disjoint_left.mp hC12_disj h hw₂_C2
      have he₂_eq : (e₂ ⟨w₂, hmem_C2 hw₂B hw₂_not1⟩).val = 0 := he₂
      simp [idx, hw₂_not1, he₂_eq]; omega
    have hG'_AB : ∀ {a b : V}, a ∈ insert u (G.neighborFinset u) → b ∈ B → G'.Adj a b →
        (a = a₁ ∧ b = w₁) ∨ (a = a₂ ∧ b = w₂) := fun {a b} ha hb hab ↦ by
      rw [addSingleEdge_adj] at hab
      rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hG_AB ha hb hab
      · exfalso
        rcases Finset.mem_insert.mp ha with hpu | hA
        · exact (mem_outerVerts.mp hp₁_B).1 hpu
        · exact (mem_outerVerts.mp hp₁_B).2 ((G.mem_neighborFinset u _).mp hA)
      · exfalso
        rcases Finset.mem_insert.mp ha with hpu | hA
        · exact (mem_outerVerts.mp hp₂_B).1 hpu
        · exact (mem_outerVerts.mp hp₂_B).2 ((G.mem_neighborFinset u _).mp hA)
    have hG'_no_a12 : ¬ G'.Adj a₁ a₂ := fun h ↦ by
      rw [addSingleEdge_adj] at h
      rcases h with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hna12 h
      · exact (mem_outerVerts.mp hp₁_B).2 ((G.mem_neighborFinset u _).mp ha₁A)
      · exact (mem_outerVerts.mp hp₂_B).2 ((G.mem_neighborFinset u _).mp ha₁A)
    have hG'_B : ∀ {x y : V}, x ∈ B → y ∈ B → G'.Adj x y →
        ∀ (hx : x ∈ B) (hy : y ∈ B),
          (idx ⟨x, hx⟩).val + 1 = (idx ⟨y, hy⟩).val ∨
            (idx ⟨y, hy⟩).val + 1 = (idx ⟨x, hx⟩).val := fun {x y} _ _ hxy hx hy ↦ by
      have hep₁ : (e₁ ⟨p₁, hp₁_C1⟩).val = C₁.card - 1 := congrArg Fin.val (e₁.apply_symm_apply _)
      have hep₂ : (e₂ ⟨p₂, hp₂_C2⟩).val = C₂.card - 1 := congrArg Fin.val (e₂.apply_symm_apply _)
      have hp₂_not1 : p₂ ∉ C₁ := fun h ↦ Finset.disjoint_left.mp hC12_disj h hp₂_C2
      rw [addSingleEdge_adj] at hxy
      rcases hxy with hGxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hxy_same : x ∈ C₁ ↔ y ∈ C₁ := by
          refine ⟨fun hx1 ↦ ?_, fun hy1 ↦ ?_⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hx1
            exact Finset.mem_filter.mpr
              ⟨hy, hy, hr.trans (Adj.reachable (show H_B.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hGxy))⟩
          · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hy1
            exact Finset.mem_filter.mpr
              ⟨hx, hx, hr.trans (Adj.reachable (show H_B.Adj ⟨y, hy⟩ ⟨x, hx⟩ from hGxy.symm))⟩
        by_cases hx1 : x ∈ C₁
        · have hy1 := hxy_same.mp hx1
          have hadj := pathGraph_adj.mp (e₁.map_rel_iff.mpr
            (show (G.induce (C₁ : Set V)).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ from hGxy))
          dsimp only [idx]; simp only [hx1, hy1, ↓reduceDIte]; omega
        · have hy1 := mt hxy_same.mpr hx1
          have hadj := pathGraph_adj.mp (e₂.map_rel_iff.mpr
            (show (G.induce (C₂ : Set V)).Adj ⟨x, hmem_C2 hx hx1⟩ ⟨y, hmem_C2 hy hy1⟩ from hGxy))
          have h1 := (e₂ ⟨x, hmem_C2 hx hx1⟩).isLt
          have h2 := (e₂ ⟨y, hmem_C2 hy hy1⟩).isLt
          dsimp only [idx]; simp only [hx1, hy1, ↓reduceDIte]; omega
      · dsimp only [idx]
        simp only [hp₁_C1, hp₂_not1, ↓reduceDIte, hep₁]
        have : (e₂ ⟨p₂, hmem_C2 hp₂_B hp₂_not1⟩).val = C₂.card - 1 := hep₂
        omega
      · dsimp only [idx]
        simp only [hp₁_C1, hp₂_not1, ↓reduceDIte, hep₁]
        have : (e₂ ⟨p₂, hmem_C2 hp₂_B hp₂_not1⟩).val = C₂.card - 1 := hep₂
        omega
    obtain ⟨f, hinj⟩ := path_hom_of_A1_pair ht hn hcard huA hA1_eq ha12 hw₁B hw₂B
      idx hidx_inj hidx_w1 hidx_w2 hG'_AB hG'_no_a12 hG'_B
    exact false_of_lt_hom_subdividedCompleteGraph ht (by omega) hcard hmax hq_lt f hinj

end CaseA1EqTwo

end Papers.arxiv_2202_09569
