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
# Lemma 3.5': Lower Bound on Second-Neighborhood Size

This module proves **Lemma 3.5'** (`lem-3.5'`) of Zhang–Lou (`arXiv:2202.09569`) under
standard Lean axioms: for `t ≥ 3`, `n ≥ t + 2`, any connected `n`-vertex `K_{1,t}`-minor-free
Q-index maximizer `G`, and any Perron-maximum vertex `u*`, `2 ≤ |N²(u*)| ≤ |A₁|`.

## Main declarations

- `Papers.arxiv_2202_09569.two_le_card_secondNbrs` (**Lemma 3.5'**, `lem-3.5'`)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `lem-3.5'` (`main.tex:374-459`): `two_le_card_secondNbrs`.

## Formalization Notes

None for the statements in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section Lemma35Prime

private lemma two_le_card_secondNbrs_deg_w0_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {u w₀ v₀ v₁ : V} (huA : (G.neighborFinset u).card = t - 1)
    (hsec : secondNbrs G u = {w₀}) (hw₀B : w₀ ∈ outerVerts G u)
    (e : G.induce (outerVerts G u : Set V) ≃g pathGraph (n - t))
    (he0 : (e ⟨w₀, hw₀B⟩).val = 0)
    (hv₀A : v₀ ∈ G.neighborFinset u) (hv₁A : v₁ ∈ G.neighborFinset u)
    (hv₁_ne : v₁ ≠ v₀) (hnv₁v₀ : ¬ G.Adj v₀ v₁)
    (hNA_w0 : G.neighborFinset w₀ ∩ G.neighborFinset u = {v₀}) :
    False := by
  classical
  let B := outerVerts G u
  let w_last : V := (e.symm ⟨n - t - 1, by omega⟩).1
  have hw_last_B : w_last ∈ B := (e.symm ⟨n - t - 1, by omega⟩).2
  have hv₁_not_B : ∀ b ∈ B, ¬ G.Adj v₁ b := fun b hb hadj ↦ by
    have hb_sec : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hb, v₁, hv₁A, hadj⟩
    rw [hsec, Finset.mem_singleton] at hb_sec
    have hv₁_mem : v₁ ∈ G.neighborFinset b ∩ G.neighborFinset u :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b v₁).mpr hadj.symm, hv₁A⟩
    rw [hb_sec, hNA_w0, Finset.mem_singleton] at hv₁_mem
    exact hv₁_ne hv₁_mem
  have hv₁_ne_wlast : v₁ ≠ w_last := ne_of_mem_outerVerts_of_mem_neighborFinset hv₁A hw_last_B
  let G' := addSingleEdge G v₁ w_last hv₁_ne_wlast
  have hltG : G < G' := lt_addSingleEdge hv₁_ne_wlast (hv₁_not_B w_last hw_last_B)
  let R := G.neighborFinset u \ {v₀, v₁}
  have hR_card : R.card = t - 3 := by
    have hsub : ({v₀, v₁} : Finset V) ⊆ G.neighborFinset u := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv₀A
      · rw [Finset.mem_singleton.mp hy]; exact hv₁A
    rw [Finset.card_sdiff_of_subset hsub, huA, Finset.card_pair hv₁_ne.symm]; omega
  let gR : (R : Set V) ≃ Fin (t - 3) := Fintype.equivFinOfCardEq (by simp [hR_card])
  let toInl : V → Fin t := fun y ↦
    if y = v₀ then ⟨0, by omega⟩
    else if y = v₁ then ⟨1, by omega⟩
    else if y = u then ⟨2, by omega⟩
    else if hyR : y ∈ R then ⟨(gR ⟨y, hyR⟩).val + 3, by omega⟩
    else ⟨0, by omega⟩
  let f : V → Fin t ⊕ Fin (n - t) := fun y ↦
    if hyB : y ∈ B then .inr (e ⟨y, hyB⟩) else .inl (toInl y)
  have hmem_nonB : ∀ {y}, y ∉ B → y = v₀ ∨ y = v₁ ∨ y = u ∨ y ∈ R := fun {y} hyB ↦ by
    rcases mem_apex_trichotomy G u y with hyu | hyA | hyB'
    · exact Or.inr (Or.inr (Or.inl hyu))
    · by_cases hy0 : y = v₀
      · exact Or.inl hy0
      · by_cases hy1 : y = v₁
        · exact Or.inr (Or.inl hy1)
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyA, by simp [hy0, hy1]⟩)))
    · exact absurd hyB' hyB
  have hu_ne_v0 : u ≠ v₀ := ((G.mem_neighborFinset u v₀).mp hv₀A).ne
  have hu_ne_v1 : u ≠ v₁ := ((G.mem_neighborFinset u v₁).mp hv₁A).ne
  have hto_v0 : toInl v₀ = ⟨0, by omega⟩ := by simp [toInl]
  have hto_v1 : toInl v₁ = ⟨1, by omega⟩ := by simp [toInl, hv₁_ne]
  have hto_u : toInl u = ⟨2, by omega⟩ := by simp [toInl, hu_ne_v0, hu_ne_v1]
  have hto_R : ∀ {y} (hy : y ∈ R), toInl y = ⟨(gR ⟨y, hy⟩).val + 3, by omega⟩ :=
    fun {y} hy ↦ by
      have hy01 : y ≠ v₀ ∧ y ≠ v₁ := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hy).2
      have hyu : y ≠ u := ((G.mem_neighborFinset u y).mp (Finset.mem_sdiff.mp hy).1).ne'
      simp [toInl, hy01.1, hy01.2, hyu, hy]
  have hto_inj : ∀ {a b}, a ∉ B → b ∉ B → toInl a = toInl b → a = b :=
    fun {a b} haB hbB hab ↦ by
      have hval : (toInl a).val = (toInl b).val := congrArg Fin.val hab
      rcases hmem_nonB haB with ha | ha | ha | haR <;>
        rcases hmem_nonB hbB with hb | hb | hb | hbR
      all_goals
        (try rw [ha] at hval); (try rw [hb] at hval)
        (try rw [hto_v0] at hval); (try rw [hto_v1] at hval)
        (try rw [hto_u] at hval)
        (try rw [hto_R haR] at hval); (try rw [hto_R hbR] at hval)
        simp only at hval
        first
        | exact ha.trans hb.symm
        | omega
        | exact congrArg Subtype.val
            (gR.injective (a₁ := ⟨a, haR⟩) (a₂ := ⟨b, hbR⟩) (Fin.ext (by omega)))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · simp only [f, haB, hbB, ↓reduceDIte, Sum.inr.injEq] at hab
      exact congrArg Subtype.val (e.injective hab)
    · simp only [f, haB, hbB, ↓reduceDIte] at hab; cases hab
    · simp only [f, haB, hbB, ↓reduceDIte] at hab; cases hab
    · simp only [f, haB, hbB, ↓reduceDIte, Sum.inl.injEq] at hab
      exact hto_inj haB hbB hab
  have hmap_nonB_B : ∀ {a b : V}, a ∉ B → b ∈ B → G'.Adj a b →
      (subdividedCompleteGraph t n).Adj (f a) (f b) := fun {a b} haB hbB hab ↦ by
    simp only [f, haB, hbB, ↓reduceDIte, subdividedCompleteGraph_adj_inl_inr]
    rw [addSingleEdge_adj] at hab
    rcases hab with hab | ⟨ha1, hbw⟩ | ⟨haw, _⟩
    · have haA : a ∈ G.neighborFinset u := by
        rcases mem_apex_trichotomy G u a with hau | haA | haB'
        · exact absurd (hau ▸ hab) (mem_outerVerts.mp hbB).2
        · exact haA
        · exact absurd haB' haB
      have hb_w0 : b = w₀ := by
        have : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hbB, a, haA, hab⟩
        rwa [hsec, Finset.mem_singleton] at this
      have ha_v0 : a = v₀ := by
        have : a ∈ G.neighborFinset b ∩ G.neighborFinset u :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haA⟩
        rwa [hb_w0, hNA_w0, Finset.mem_singleton] at this
      refine Or.inl ⟨by rw [ha_v0, hto_v0], ?_⟩
      have : (⟨b, hbB⟩ : B) = ⟨w₀, hw₀B⟩ := Subtype.ext hb_w0
      rwa [this]
    · have he_last : e ⟨w_last, hw_last_B⟩ = ⟨n - t - 1, by omega⟩ := e.apply_symm_apply _
      have he_b : (e ⟨b, hbB⟩).val = n - t - 1 := by
        rw [show (⟨b, hbB⟩ : B) = ⟨w_last, hw_last_B⟩ from Subtype.ext hbw, he_last]
      refine Or.inr ⟨by rw [ha1, hto_v1], ?_⟩; omega
    · exact absurd (haw ▸ hw_last_B) haB
  let hhom : G' →g subdividedCompleteGraph t n :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ by
        have hne : f a ≠ f b := hf_inj.ne (G'.ne_of_adj hab)
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · have hGab : G.Adj a b := by
            rw [addSingleEdge_adj] at hab
            rcases hab with h | ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact h
            · exact absurd haB fun h ↦
                (mem_outerVerts.mp h).2 ((G.mem_neighborFinset u _).mp hv₁A)
            · exact absurd hbB fun h ↦
                (mem_outerVerts.mp h).2 ((G.mem_neighborFinset u _).mp hv₁A)
          simp only [f, haB, hbB, ↓reduceDIte, subdividedCompleteGraph_adj_inr_inr]
          exact pathGraph_adj.mp (e.map_rel_iff.mpr
            (show (G.induce (B : Set V)).Adj ⟨a, haB⟩ ⟨b, hbB⟩ from hGab))
        · exact (hmap_nonB_B hbB haB hab.symm).symm
        · exact hmap_nonB_B haB hbB hab
        · have hGab : G.Adj a b := by
            rw [addSingleEdge_adj] at hab
            rcases hab with h | ⟨_, hbw⟩ | ⟨haw, _⟩
            · exact h
            · exact absurd (hbw ▸ hw_last_B) hbB
            · exact absurd (haw ▸ hw_last_B) haB
          simp only [f, haB, hbB, ↓reduceDIte, subdividedCompleteGraph_adj_inl_inl,
            completeMinusEdge_adj]
          refine ⟨fun h ↦ hne (by simp [f, haB, hbB, h]), ?_⟩
          have h01 : ∀ {x}, x ∉ B →
              ((toInl x).val = 0 → x = v₀) ∧ ((toInl x).val = 1 → x = v₁) :=
            fun {x} hxB ↦ by
              rcases hmem_nonB hxB with hx | hx | hx | hxR
              · rw [hx, hto_v0]; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
              · rw [hx, hto_v1]; exact ⟨fun h ↦ by simp at h, fun _ ↦ rfl⟩
              · rw [hx, hto_u]; exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
              · rw [hto_R hxR]; simp only; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
          · exact hnv₁v₀ (((h01 haB).1 h0) ▸ ((h01 hbB).2 h1) ▸ hGab)
          · exact hnv₁v₀ (((h01 hbB).1 h0) ▸ ((h01 haB).2 h1) ▸ hGab.symm) }
  exact false_of_lt_hom_subdividedCompleteGraph ht (by omega) hcard hmax
    (hconn.signlessLapSpectralRadius_lt_of_lt_left hltG) hhom hf_inj

private lemma two_le_card_secondNbrs_t_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree 4 G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree 4 H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {u w₀ w₁ v₀ v₁ v₂ : V} (huA : (G.neighborFinset u).card = 3)
    (hsec : secondNbrs G u = {w₀})
    (hw₀B : w₀ ∈ outerVerts G u) (hw₁B : w₁ ∈ outerVerts G u) (hw_ne : w₀ ≠ w₁)
    (hw₀₁ : G.Adj w₀ w₁)
    (e : G.induce (outerVerts G u : Set V) ≃g pathGraph (n - 4))
    (he0 : (e ⟨w₀, hw₀B⟩).val = 0)
    (hv₀A : v₀ ∈ G.neighborFinset u) (hv₁A : v₁ ∈ G.neighborFinset u)
    (hv₂A : v₂ ∈ G.neighborFinset u) (hv₁₀ : v₁ ≠ v₀) (hv₂₀ : v₂ ≠ v₀) (hv₁₂ : v₁ ≠ v₂)
    (hv₀w₀ : G.Adj v₀ w₀) (hv₂w₀ : G.Adj v₂ w₀)
    (hnv₁w₀ : ¬ G.Adj v₁ w₀) (hnv₁v₀ : ¬ G.Adj v₀ v₁) :
    False := by
  classical
  let B := outerVerts G u
  let w_last : V := (e.symm ⟨n - 4 - 1, by omega⟩).1
  have hw_last_B : w_last ∈ B := (e.symm ⟨n - 4 - 1, by omega⟩).2
  have hA_eq : G.neighborFinset u = {v₀, v₁, v₂} :=
    (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hv₁₀.symm, hv₂₀.symm]),
        Finset.card_pair hv₁₂, huA])).symm
  have hnv₁v₂ : ¬ G.Adj v₂ v₁ := fun hv₂₁ ↦
    false_of_double_star_cover hfree huA ⟨v₀, hv₀A⟩ hw₀B hw₁B hw_ne hv₂w₀ fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
      rcases hy with hy | hy | hy | hyA
      · rw [hy]; exact Or.inl ((G.mem_neighborFinset u v₂).mp hv₂A).symm
      · rw [hy]; exact Or.inl hv₂w₀
      · rw [hy]; exact Or.inr hw₀₁
      · rw [← mem_neighborFinset, hA_eq, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hyA
        rcases hyA with hyA | hyA | hyA
        · rw [hyA]; exact Or.inr hv₀w₀.symm
        · rw [hyA]; exact Or.inl hv₂₁
        · rw [hyA]; exact Or.inr hv₂w₀.symm
  have hv₁_not_B : ∀ b ∈ B, ¬ G.Adj v₁ b := fun b hb hadj ↦ by
    have hb_sec : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hb, v₁, hv₁A, hadj⟩
    rw [hsec, Finset.mem_singleton] at hb_sec; exact hnv₁w₀ (hb_sec ▸ hadj)
  have hv₁_ne_wlast : v₁ ≠ w_last := ne_of_mem_outerVerts_of_mem_neighborFinset hv₁A hw_last_B
  let G' := addSingleEdge G v₁ w_last hv₁_ne_wlast
  have hltG : G < G' := lt_addSingleEdge hv₁_ne_wlast (hv₁_not_B w_last hw_last_B)
  let rIdx (b : B) : Fin (n - 4) :=
    if h : (e b).val = 0 then ⟨0, by omega⟩
    else ⟨n - 4 - (e b).val, by have := (e b).isLt; omega⟩
  let f : V → Fin 4 ⊕ Fin (n - 4) := fun y ↦
    if y = u then .inl 0
    else if y = w₀ then .inl 1
    else if y = v₀ then .inl 2
    else if y = v₂ then .inl 3
    else if y = v₁ then .inr ⟨0, by omega⟩
    else if hyB : y ∈ B then .inr (rIdx ⟨y, hyB⟩)
    else .inl 0
  have hmem_P_Q : ∀ y : V, (y = u ∨ y = w₀ ∨ y = v₀ ∨ y = v₂) ∨ (y = v₁ ∨ y ∈ B ∧ y ≠ w₀) :=
    fun y ↦ by
      rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
      · exact Or.inl (Or.inl hyu)
      · rw [hA_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with hy0 | hy1 | hy2
        · exact Or.inl (Or.inr (Or.inr (Or.inl hy0)))
        · exact Or.inr (Or.inl hy1)
        · exact Or.inl (Or.inr (Or.inr (Or.inr hy2)))
      · by_cases hyw : y = w₀
        · exact Or.inl (Or.inr (Or.inl hyw))
        · exact Or.inr (Or.inr ⟨hyB, hyw⟩)
  have hv₀_ne_u := ((G.mem_neighborFinset u v₀).mp hv₀A).ne'
  have hv₁_ne_u := ((G.mem_neighborFinset u v₁).mp hv₁A).ne'
  have hv₂_ne_u := ((G.mem_neighborFinset u v₂).mp hv₂A).ne'
  have hw₀_ne_u := (mem_outerVerts.mp hw₀B).1
  have hv₀_ne_w₀ := ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hw₀B
  have hv₂_ne_w₀ := ne_of_mem_outerVerts_of_mem_neighborFinset hv₂A hw₀B
  have hv₁_ne_w₀ := ne_of_mem_outerVerts_of_mem_neighborFinset hv₁A hw₀B
  have hv₁_notB_mem : v₁ ∉ B := fun h ↦
    (mem_outerVerts.mp h).2 ((G.mem_neighborFinset u _).mp hv₁A)
  have hPv1 : ∀ {x}, (x = u ∨ x = w₀ ∨ x = v₀ ∨ x = v₂) → x ≠ v₁ := by
    rintro x (rfl | rfl | rfl | rfl)
    exacts [hv₁_ne_u.symm, hv₁_ne_w₀.symm, hv₁₀.symm, hv₁₂.symm]
  have hf_u : f u = .inl 0 := by simp [f]
  have hf_w0 : f w₀ = .inl 1 := by simp [f, hw₀_ne_u]
  have hf_v0 : f v₀ = .inl 2 := by simp [f, hv₀_ne_u, hv₀_ne_w₀]
  have hf_v2 : f v₂ = .inl 3 := by simp [f, hv₂_ne_u, hv₂_ne_w₀, hv₂₀]
  have hf_v1 : f v₁ = .inr ⟨0, by omega⟩ := by simp [f, hv₁_ne_u, hv₁_ne_w₀, hv₁₀, hv₁₂]
  have hf_B : ∀ {y} (hyB : y ∈ B), y ≠ w₀ → f y = .inr (rIdx ⟨y, hyB⟩) :=
    fun {y} hyB hyw ↦ by
      have hyu : y ≠ u := (mem_outerVerts.mp hyB).1
      have hy0 : y ≠ v₀ := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hyB).symm
      have hy2 : y ≠ v₂ := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₂A hyB).symm
      have hy1 : y ≠ v₁ := (ne_of_mem_outerVerts_of_mem_neighborFinset hv₁A hyB).symm
      simp [f, hyu, hyw, hy0, hy2, hy1, hyB]
  have hrIdx_val : ∀ {y} (hyB : y ∈ B), y ≠ w₀ →
      (rIdx ⟨y, hyB⟩).val = n - 4 - (e ⟨y, hyB⟩).val ∧ 1 ≤ (rIdx ⟨y, hyB⟩).val :=
    fun {y} hyB hyw ↦ by
      have hne0 : (e ⟨y, hyB⟩).val ≠ 0 := fun h0 ↦
        hyw (congrArg Subtype.val (e.injective (Fin.ext (h0.trans he0.symm))))
      have hlt := (e ⟨y, hyB⟩).isLt
      simp only [rIdx, hne0, ↓reduceDIte, Fin.val_mk, true_and]
      omega
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    rcases hmem_P_Q a with haP | haQ <;> rcases hmem_P_Q b with hbP | hbQ
    · rcases haP with ha | ha | ha | ha <;> rcases hbP with hb | hb | hb | hb
      all_goals
        rw [ha, hb] at hab
        simp only [hf_u, hf_w0, hf_v0, hf_v2, Sum.inl.injEq, Fin.ext_iff] at hab
        first | exact ha.trans hb.symm | contradiction
    · exfalso
      rcases haP with rfl | rfl | rfl | rfl <;>
      · (try rw [hf_u] at hab); (try rw [hf_w0] at hab)
        (try rw [hf_v0] at hab); (try rw [hf_v2] at hab)
        rcases hbQ with rfl | ⟨hbB, hbw⟩
        · rw [hf_v1] at hab; cases hab
        · rw [hf_B hbB hbw] at hab; cases hab
    · exfalso
      rcases hbP with rfl | rfl | rfl | rfl <;>
      · (try rw [hf_u] at hab); (try rw [hf_w0] at hab)
        (try rw [hf_v0] at hab); (try rw [hf_v2] at hab)
        rcases haQ with rfl | ⟨haB, haw⟩
        · rw [hf_v1] at hab; cases hab
        · rw [hf_B haB haw] at hab; cases hab
    · rcases haQ with rfl | ⟨haB, haw⟩ <;> rcases hbQ with rfl | ⟨hbB, hbw⟩
      · rfl
      · have h1 := (hrIdx_val hbB hbw).2
        simp only [hf_v1, hf_B hbB hbw, Sum.inr.injEq, Fin.ext_iff] at hab; omega
      · have h1 := (hrIdx_val haB haw).2
        simp only [hf_v1, hf_B haB haw, Sum.inr.injEq, Fin.ext_iff] at hab; omega
      · have hva := (hrIdx_val haB haw).1; have hvb := (hrIdx_val hbB hbw).1
        have hla := (e ⟨a, haB⟩).isLt; have hlb := (e ⟨b, hbB⟩).isLt
        simp only [hf_B haB haw, hf_B hbB hbw, Sum.inr.injEq, Fin.ext_iff] at hab
        exact congrArg Subtype.val
          (e.injective (a₁ := ⟨a, haB⟩) (a₂ := ⟨b, hbB⟩) (Fin.ext (by omega)))
  have hw_last_val : (e ⟨w_last, hw_last_B⟩).val = n - 4 - 1 :=
    congrArg Fin.val (e.apply_symm_apply _)
  have hw_last_ne : w_last ≠ w₀ := fun h ↦ by
    have : (e ⟨w_last, hw_last_B⟩).val = (e ⟨w₀, hw₀B⟩).val :=
      congrArg (fun z : B ↦ (e z).val) (Subtype.ext h)
    omega
  have hPwlast : ∀ {x}, (x = u ∨ x = w₀ ∨ x = v₀ ∨ x = v₂) → x ≠ w_last := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact (mem_outerVerts.mp hw_last_B).1.symm
    · exact hw_last_ne.symm
    · exact ne_of_mem_outerVerts_of_mem_neighborFinset hv₀A hw_last_B
    · exact ne_of_mem_outerVerts_of_mem_neighborFinset hv₂A hw_last_B
  have hP_Q_map : ∀ {a b : V}, (a = u ∨ a = w₀ ∨ a = v₀ ∨ a = v₂) →
      (b = v₁ ∨ (b ∈ B ∧ b ≠ w₀)) → G'.Adj a b →
      (subdividedCompleteGraph 4 n).Adj (f a) (f b) := fun {a b} haP hbQ hab ↦ by
    have hGab : G.Adj a b := by
      rw [addSingleEdge_adj] at hab
      rcases hab with h | ⟨ha1, _⟩ | ⟨haw, _⟩
      · exact h
      · exact absurd ha1 (hPv1 haP)
      · exact absurd haw (hPwlast haP)
    rcases hbQ with hb1 | ⟨hbB, hbw⟩
    · subst hb1
      rcases haP with ha | ha | ha | ha
      · rw [ha, hf_u, hf_v1, subdividedCompleteGraph_adj_inl_inr]; exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (ha ▸ hGab.symm) hnv₁w₀
      · exact absurd (ha ▸ hGab) hnv₁v₀
      · exact absurd (ha ▸ hGab) hnv₁v₂
    · rcases haP with ha | ha | ha | ha
      · exact absurd (ha ▸ hGab) (mem_outerVerts.mp hbB).2
      · have hadj_B : (pathGraph (n - 4)).Adj (e ⟨w₀, hw₀B⟩) (e ⟨b, hbB⟩) :=
          e.map_rel_iff.mpr (show (G.induce (B : Set V)).Adj ⟨w₀, hw₀B⟩ ⟨b, hbB⟩ from ha ▸ hGab)
        rw [pathGraph_adj, he0] at hadj_B
        have hv := (hrIdx_val hbB hbw).1
        rw [ha, hf_w0, hf_B hbB hbw, subdividedCompleteGraph_adj_inl_inr]
        refine Or.inr ⟨rfl, ?_⟩; omega
      · have : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hbB, v₀, hv₀A, ha ▸ hGab⟩
        rw [hsec, Finset.mem_singleton] at this; exact absurd this hbw
      · have : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hbB, v₂, hv₂A, ha ▸ hGab⟩
        rw [hsec, Finset.mem_singleton] at this; exact absurd this hbw
  let hhom : G' →g subdividedCompleteGraph 4 n :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ by
        have hne : f a ≠ f b := hf_inj.ne (G'.ne_of_adj hab)
        rcases hmem_P_Q a with haP | haQ <;> rcases hmem_P_Q b with hbP | hbQ
        · have hGab : G.Adj a b := by
            rw [addSingleEdge_adj] at hab
            rcases hab with h | ⟨ha1, _⟩ | ⟨_, hb1⟩
            · exact h
            · exact absurd ha1 (hPv1 haP)
            · exact absurd hb1 (hPv1 hbP)
          rcases haP with rfl | rfl | rfl | rfl <;> rcases hbP with rfl | rfl | rfl | rfl
          all_goals
            first
            | exact absurd hGab (G.loopless.irrefl _)
            | exact absurd hGab (mem_outerVerts.mp hw₀B).2
            | exact absurd hGab.symm (mem_outerVerts.mp hw₀B).2
            | ((try rw [hf_u] at hne ⊢); (try rw [hf_w0] at hne ⊢);
                (try rw [hf_v0] at hne ⊢); (try rw [hf_v2] at hne ⊢);
                rw [subdividedCompleteGraph_adj_inl_inl, completeMinusEdge_adj];
                exact ⟨fun h ↦ hne (congrArg Sum.inl h), by decide⟩)
        · exact hP_Q_map haP hbQ hab
        · exact (hP_Q_map hbP haQ hab.symm).symm
        · have hb_last : ∀ {x y}, x = v₁ → y ∈ B → y ≠ w₀ → G'.Adj x y →
              (subdividedCompleteGraph 4 n).Adj (f x) (f y) := fun {x y} hx1 hyB hyw hxy ↦ by
            have hy_last : y = w_last := by
              rw [addSingleEdge_adj] at hxy
              rcases hxy with h | ⟨_, rfl⟩ | ⟨hyw', _⟩
              · exact absurd (hx1 ▸ h) (hv₁_not_B y hyB)
              · rfl
              · exact absurd ((hx1.symm.trans hyw') ▸ hw_last_B) hv₁_notB_mem
            have he_y : (e ⟨y, hyB⟩).val = n - 4 - 1 := by
              rw [← hw_last_val]; congr 2; exact Subtype.ext hy_last
            have hv := (hrIdx_val hyB hyw).1
            rw [hx1, hf_v1, hf_B hyB hyw, subdividedCompleteGraph_adj_inr_inr]
            simp only; omega
          rcases haQ with ha1 | ⟨haB, haw⟩ <;> rcases hbQ with hb1 | ⟨hbB, hbw⟩
          · exact absurd (ha1.trans hb1.symm) (G'.ne_of_adj hab)
          · exact hb_last ha1 hbB hbw hab
          · exact (hb_last hb1 haB haw hab.symm).symm
          · have hGab : G.Adj a b := by
              rw [addSingleEdge_adj] at hab
              rcases hab with h | ⟨ha1, _⟩ | ⟨_, hb1⟩
              · exact h
              · exact absurd (ha1 ▸ haB) hv₁_notB_mem
              · exact absurd (hb1 ▸ hbB) hv₁_notB_mem
            have hadj_B := pathGraph_adj.mp (e.map_rel_iff.mpr
              (show (G.induce (B : Set V)).Adj ⟨a, haB⟩ ⟨b, hbB⟩ from hGab))
            have hva := (hrIdx_val haB haw).1; have hvb := (hrIdx_val hbB hbw).1
            have hla := (e ⟨a, haB⟩).isLt; have hlb := (e ⟨b, hbB⟩).isLt
            rw [hf_B haB haw, hf_B hbB hbw, subdividedCompleteGraph_adj_inr_inr]
            omega }
  exact false_of_lt_hom_subdividedCompleteGraph (by decide) (by omega) hcard hmax
    (hconn.signlessLapSpectralRadius_lt_of_lt_left hltG) hhom hf_inj

private lemma two_le_card_secondNbrs_ge_five_case2 {V : Type*} [Fintype V] [DecidableEq V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 5 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u z w₀ w₁ : V} (hu_max : ∀ v, x v ≤ x u)
    (huA : (G.neighborFinset u).card = t - 1)
    (hzA1 : z ∈ nearApexA1 G t u) (hz_deg : G.degree z = t - 1)
    (hlt_mer : 2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) < G.merrisVertexBound z)
    (hsec : secondNbrs G u = {w₀}) (hw₀B : w₀ ∈ outerVerts G u) (hw₁B : w₁ ∈ outerVerts G u)
    (hw_ne : w₀ ≠ w₁) (hw₀₁ : G.Adj w₀ w₁) :
    False := by
  classical
  let B := outerVerts G u
  obtain ⟨hz_dA, hz_dB⟩ := degree_eq_sub_one_of_mem_A1 hfree huA hzA1 hz_deg
  have hzA : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr (mem_nearApexA1.mp hzA1).1
  have hz_w0 : G.Adj z w₀ := by
    have hpos : 0 < (G.neighborFinset z ∩ outerVerts G u).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter, mem_neighborFinset] at hb
    have hb_sec : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hb.2, z, hzA, hb.1⟩
    rw [hsec, Finset.mem_singleton] at hb_sec
    exact hb_sec ▸ hb.1
  have hzw₀_inter : G.neighborFinset z ∩ B = {w₀} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w₀).mpr hz_w0, hw₀B⟩))
      (by rw [show (G.neighborFinset z ∩ B).card = 1 from hz_dB, Finset.card_singleton])).symm
  obtain ⟨v₁', hv₁'A, hnv₁'w₀, hnv₁'z⟩ :=
    exists_nonadj_in_A_of_double_star hfree huA hzA hw₀B hw₁B hw_ne hz_w0 hw₀₁
  have hv₁'_ne_z : v₁' ≠ z := fun h ↦ hnv₁'w₀ (h ▸ hz_w0)
  have hw₀_deg_ge : t - 2 ≤ G.degree w₀ := by
    by_contra! hlt
    exact merrisVertexBound_lt_contradiction_one (by omega) hfree hz_deg hlt_mer hz_w0 (by omega)
  let G' := G.rotateEdges v₁' w₀ {z}
  have hq_lt := rotateEdges_mem_A1_spectral_lt (by omega) (by omega) hcard hconn hmax
    hx_pos hx_eig hu_max huA hzA hz_deg hw₀B hz_w0 hzw₀_inter hv₁'A hv₁'_ne_z
    (fun h ↦ hnv₁'z h.symm) hz_dA
  have hG'_adj_iff := fun x y ↦ rotateEdges_singleton_adj_iff hz_w0.symm hv₁'_ne_z.symm
    (fun h ↦ hnv₁'z h.symm) (x := x) (y := y)
  have hB_edge : ∀ {x y : V}, x ∈ B → G'.Adj x y → G.Adj x y := fun {x y} hx hxy ↦ by
    rcases (hG'_adj_iff x y).mp hxy with ⟨hg, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hg
    · exact absurd hx (fun h ↦ (mem_outerVerts.mp h).2 ((G.mem_neighborFinset u _).mp hv₁'A))
    · exact absurd hx (fun h ↦ (mem_outerVerts.mp h).2 ((G.mem_neighborFinset u _).mp hzA))
  have hG'_conn : G'.Connected := by
    refine rotateEdges_connected_of_secondNbrs hconn (u := u)
      (fun {x y} hx hxy hy ↦ (hG'_adj_iff x y).mpr (Or.inl ⟨hxy, by
        rintro (⟨_, hyz⟩ | ⟨_, hxz⟩)
        · exact (mem_outerVerts.mp hy).2 (hyz ▸ (G.mem_neighborFinset u z).mp hzA)
        · exact (mem_outerVerts.mp hx).2 (hxz ▸ (G.mem_neighborFinset u z).mp hzA)⟩))
      (fun a ha ↦ Adj.reachable ((hG'_adj_iff u a).mpr
        (Or.inl ⟨(G.mem_neighborFinset u a).mp ha, by
          rintro (⟨huw, _⟩ | ⟨haw, _⟩)
          · exact (mem_outerVerts.mp hw₀B).1 huw.symm
          · exact (mem_outerVerts.mp hw₀B).2 (haw ▸ (G.mem_neighborFinset u a).mp ha)⟩)))
      (fun w hw ↦ ?_)
    rw [hsec, Finset.mem_singleton] at hw; subst w
    have hw₀_B1 := (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hw₀B).2
      (hsec ▸ Finset.mem_singleton_self w₀)
    have hw₀_sub : G.neighborFinset w₀ ⊆
        (G.neighborFinset w₀ ∩ G.neighborFinset u) ∪ (G.neighborFinset w₀ ∩ B) := fun y hy ↦ by
      rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
      · exact absurd (hyu ▸ (G.mem_neighborFinset w₀ y).mp hy).symm (mem_outerVerts.mp hw₀B).2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyB⟩)
    have hcard_un := (Finset.card_le_card hw₀_sub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at hcard_un; dsimp only [B] at hcard_un
    obtain ⟨a₀, ha₀, ha₀_z⟩ := Finset.exists_mem_ne (by omega :
      2 ≤ (G.neighborFinset w₀ ∩ G.neighborFinset u).card) z
    have ha₀A := (Finset.mem_inter.mp ha₀).2
    have hG'_ua₀ : G'.Adj u a₀ := (hG'_adj_iff u a₀).mpr
      (Or.inl ⟨(G.mem_neighborFinset u a₀).mp ha₀A, by
        rintro (⟨huw, _⟩ | ⟨haw, _⟩)
        · exact (mem_outerVerts.mp hw₀B).1 huw.symm
        · exact (mem_outerVerts.mp hw₀B).2 (haw ▸ (G.mem_neighborFinset u a₀).mp ha₀A)⟩)
    have hG'_a₀w : G'.Adj a₀ w₀ := (hG'_adj_iff a₀ w₀).mpr (Or.inl
      ⟨((G.mem_neighborFinset w₀ a₀).mp (Finset.mem_inter.mp ha₀).1).symm, by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact ne_of_mem_outerVerts_of_mem_neighborFinset ha₀A hw₀B h1
        · exact ha₀_z h2⟩)
    exact hG'_ua₀.reachable.trans hG'_a₀w.reachable
  have hv₁'_deg_le : G.degree v₁' ≤ t - 2 :=
    degree_le_sub_two_of_mem_A1_inter_empty huA
      (mem_A1_of_nonadj_in_A huA hv₁'A hzA hv₁'_ne_z (fun h ↦ hnv₁'z h.symm))
      (inter_outerVerts_eq_empty_of_secondNbrs_eq hsec hv₁'A hnv₁'w₀)
  have hG'_deg_le := rotateEdges_singleton_degree_le
    (degree_le_sub_one_of_isStarMinorFree hfree) hz_w0.symm hv₁'_ne_z.symm
    (fun h ↦ hnv₁'z h.symm) hv₁'_deg_le
  have hG'_free : IsStarMinorFree t G' := by
    rw [isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt]
    intro C hCne hCconn
    let Cfin := Finset.univ.filter (· ∈ C)
    have hCfin_coe : (Cfin : Set V) = C := by ext y; simp [Cfin]
    have hCconn_fin : (G'.induce (Cfin : Set V)).Connected := by rwa [hCfin_coe]
    let C_A := Cfin ∩ insert u (G.neighborFinset u)
    let C_B := Cfin ∩ B
    by_cases hCA_le1 : C_A.card ≤ 1
    · by_cases hCB_empty : C_B = ∅
      · have hCA1 : C_A.card = 1 := by
          by_contra! h0
          obtain ⟨y, hyC⟩ := hCne
          have hy_fin : y ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC⟩
          have hyCA : y ∉ C_A := by
            rw [Finset.card_eq_zero.mp (by omega : C_A.card = 0)]; exact Finset.notMem_empty y
          rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
          · exact hyCA (Finset.mem_inter.mpr ⟨hy_fin, Finset.mem_insert_self _ _⟩)
          · exact hyCA (Finset.mem_inter.mpr ⟨hy_fin, Finset.mem_insert_of_mem hyA⟩)
          · exact Finset.notMem_empty y (hCB_empty ▸ (Finset.mem_inter.mpr ⟨hy_fin, hyB⟩ :
              y ∈ C_B))
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hCA1
        have hC_sing : C = {a} := by
          rw [← hCfin_coe, eq_singleton_of_CA_eq_CB_empty ha_eq hCB_empty, Finset.coe_singleton]
        rw [hC_sing, neighborBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
          card_neighborFinset_eq_degree]
        exact Nat.lt_of_le_of_lt (hG'_deg_le a) (by omega)
      · have havoid : v₁' ∉ C ∧ z ∉ C := by
          by_cases hCA0 : C_A.card = 0
          · have hmemA : ∀ {q}, q ∈ C → q ∈ insert u (G.neighborFinset u) → False :=
              fun {q} hqC hqA ↦ Finset.notMem_empty q (by
                rw [← (Finset.card_eq_zero.mp hCA0 : C_A = ∅)]
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqC⟩, hqA⟩)
            exact ⟨fun h ↦ hmemA h (Finset.mem_insert_of_mem hv₁'A),
              fun h ↦ hmemA h (Finset.mem_insert_of_mem hzA)⟩
          · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by omega : C_A.card = 1)
            obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hCB_empty
            obtain ⟨w, _, hw_sec, ⟨c, hcA, hcw⟩, _⟩ := exists_secondNbr_reach_from_C_B hB_edge
              hCconn_fin ⟨a, show a ∈ C_A by rw [ha_eq]; exact Finset.mem_singleton_self a⟩ hb
            have hw_eq : w = w₀ := by rw [hsec, Finset.mem_singleton] at hw_sec; exact hw_sec
            have hca : c = a := by
              have hcA' : c ∈ C_A := hcA
              rw [ha_eq, Finset.mem_singleton] at hcA'; exact hcA'
            subst w; subst c
            have ha_ne_v₁' : a ≠ v₁' := fun h ↦ hnv₁'w₀ (h ▸ (hB_edge hw₀B hcw.symm).symm)
            have ha_ne_z : a ≠ z := fun h ↦ by
              subst h
              rcases (hG'_adj_iff a w₀).mp hcw with ⟨_, hnd⟩ | ⟨h1, h1b⟩ | ⟨h2a, _⟩
              · exact hnd (Or.inr ⟨rfl, rfl⟩)
              · exact (mem_outerVerts.mp hw₀B).2
                  ((G.mem_neighborFinset u w₀).mp ((h1b.trans h1) ▸ hv₁'A))
              · exact (mem_outerVerts.mp hw₀B).2
                  ((G.mem_neighborFinset u w₀).mp (h2a ▸ hv₁'A))
            have hmem_a : ∀ {q}, q ∈ C → q ∈ insert u (G.neighborFinset u) → q = a :=
              fun {q} hqC hqA ↦ Finset.mem_singleton.mp (by
                rw [← ha_eq]
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqC⟩, hqA⟩)
            exact ⟨fun h ↦ ha_ne_v₁' (hmem_a h (Finset.mem_insert_of_mem hv₁'A)).symm,
              fun h ↦ ha_ne_z (hmem_a h (Finset.mem_insert_of_mem hzA)).symm⟩
        exact ncard_neighborBoundary_lt_of_avoid_added hfree hz_w0.symm hv₁'_ne_z.symm
          (fun h ↦ hnv₁'z h.symm) hCne hCconn havoid.1 havoid.2
    · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < C_A.card)
      have hBnd_B := Bnd_B_card_le_one_of_single_secondNbr hconn hfree huA hB_edge hsec
        hCconn_fin ⟨a₀, ha₀⟩
      have hsplit := neighborBoundary_ncard_le_split (G' := G') huA (by omega) Cfin
      rw [hCfin_coe] at hsplit; dsimp only [C_A] at hCA_le1; omega
  have hq_le := hmax G' hG'_conn hG'_free
  linarith

/-- **Lemma 3.5'** (`lem-3.5'`, `main.tex:374-459`): for `t ≥ 3`, `n ≥ t + 2`, any connected
`n`-vertex `K_{1,t}`-minor-free Q-index maximizer `G`, and any Perron-maximum vertex `u*`,
`2 ≤ |N²(u*)| ≤ |A₁|`. -/
theorem two_le_card_secondNbrs {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ v, x v ≤ x u) :
    2 ≤ (secondNbrs G u).card ∧ 2 ≤ (nearApexA1 G t u).card := by
  have huA := card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax
    hx_pos hx_eig hu_max
  have hle_A1 := card_secondNbrs_le_card_nearApexA1 hfree huA
  suffices h2 : 2 ≤ (secondNbrs G u).card by exact ⟨h2, h2.trans hle_A1⟩
  by_contra! hlt2
  obtain ⟨w₀, hw₀B, hsec, _, e, he0⟩ :=
    pathGraph_iso_single_secondNbr ht hn hcard hconn hfree huA (by omega)
  let B := outerVerts G u
  let w₁ : V := (e.symm ⟨1, by omega⟩).1
  have hw₁B : w₁ ∈ B := (e.symm ⟨1, by omega⟩).2
  have he1 : (e ⟨w₁, hw₁B⟩).val = 1 := congrArg Fin.val (e.apply_symm_apply _)
  have hw_ne : w₀ ≠ w₁ := fun h ↦ by
    have heq : (⟨w₀, hw₀B⟩ : B) = ⟨w₁, hw₁B⟩ := Subtype.ext h
    rw [heq] at he0; omega
  have hw₀₁ : G.Adj w₀ w₁ := e.map_rel_iff.mp
    (show (pathGraph (n - t)).Adj (e ⟨w₀, hw₀B⟩) (e ⟨w₁, hw₁B⟩) by
      rw [pathGraph_adj, he0, he1]; left; rfl)
  obtain ⟨_, v₀, hv₀A, hv₀w₀⟩ := mem_secondNbrs.mp (hsec ▸ Finset.mem_singleton_self w₀)
  obtain ⟨v₁, hv₁A, hnv₁w₀, hnv₀v₁⟩ :=
    exists_nonadj_in_A_of_double_star hfree huA hv₀A hw₀B hw₁B hw_ne hv₀w₀ hw₀₁
  have hv₁_ne_v₀ : v₁ ≠ v₀ := fun h ↦ hnv₁w₀ (h ▸ hv₀w₀)
  have hv₁A1 := mem_A1_of_nonadj_in_A huA hv₁A hv₀A hv₁_ne_v₀ (fun h ↦ hnv₀v₁ h.symm)
  have hv₁_not_B := inter_outerVerts_eq_empty_of_secondNbrs_eq hsec hv₁A hnv₁w₀
  have hv₁_deg_le := degree_le_sub_two_of_mem_A1_inter_empty huA hv₁A1 hv₁_not_B
  by_cases hNA_card : (G.neighborFinset w₀ ∩ G.neighborFinset u).card ≤ 1
  · have hNA_eq : G.neighborFinset w₀ ∩ G.neighborFinset u = {v₀} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset w₀ v₀).mpr hv₀w₀.symm, hv₀A⟩)) hNA_card).symm
    exact two_le_card_secondNbrs_deg_w0_eq_two ht hn hcard hconn hmax huA hsec hw₀B e he0
      hv₀A hv₁A hv₁_ne_v₀ hnv₀v₁ hNA_eq
  · obtain ⟨v₂, hv₂_mem, hv₂₀⟩ := Finset.exists_mem_ne (by omega :
      2 ≤ (G.neighborFinset w₀ ∩ G.neighborFinset u).card) v₀
    have hv₂A : v₂ ∈ G.neighborFinset u := (Finset.mem_inter.mp hv₂_mem).2
    have hv₂w₀ : G.Adj v₂ w₀ :=
      ((G.mem_neighborFinset w₀ v₂).mp (Finset.mem_inter.mp hv₂_mem).1).symm
    have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hnv₁w₀ (h ▸ hv₂w₀)
    have ht4 : 4 ≤ t := by
      have hsub3 : ({v₀, v₁, v₂} : Finset V) ⊆ G.neighborFinset u := fun y hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hcard3 : ({v₀, v₁, v₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv₁_ne_v₀.symm, hv₂₀.symm]),
          Finset.card_pair hv₁₂]
      have := Finset.card_le_card hsub3; omega
    by_cases ht_eq4 : t = 4
    · subst ht_eq4
      exact two_le_card_secondNbrs_t_eq_four (by omega) hcard hconn hfree hmax huA hsec hw₀B hw₁B
        hw_ne hw₀₁ e he0 hv₀A hv₁A hv₂A hv₁_ne_v₀ hv₂₀ hv₁₂ hv₀w₀ hv₂w₀ hnv₁w₀ hnv₀v₁
    · have ht5 : 5 ≤ t := by omega
      obtain ⟨z, hz_max, hz_deg⟩ :=
        exists_merrisMax_degree_eq ht (by omega) hcard hconn hfree hmax
      have hlt_mer := lt_merrisVertexBound_of_extremal ht hn hcard hconn hmax hz_max
      have case1_or_u : (∀ y ∈ G.neighborFinset u, y ∈ nearApexA1 G t u → G.Adj z y) → False :=
        fun hz_adj ↦ by
          have hz_v₁ : G.Adj z v₁ := hz_adj v₁ hv₁A hv₁A1
          have hv₁_deg : G.degree v₁ = t - 2 := by
            by_contra! hlt
            exact merrisVertexBound_lt_contradiction_one ht hfree hz_deg hlt_mer hz_v₁ (by omega)
          have hv₁_dA : ((G.neighborFinset u).filter (G.Adj v₁)).card = t - 3 := by
            have := degree_mem_A_eq hv₁A; omega
          have hfv₁ := adj_all_erase_of_filter_card_eq_sub_three huA hv₁A hv₀A hv₁_ne_v₀.symm
            (fun h ↦ hnv₀v₁ h.symm) hv₁_dA
          have hv₁₂_adj : G.Adj v₁ v₂ := by
            have hmem : v₂ ∈ ((G.neighborFinset u).erase v₁).erase v₀ :=
              Finset.mem_erase.mpr ⟨hv₂₀, Finset.mem_erase.mpr ⟨hv₁₂.symm, hv₂A⟩⟩
            rw [← hfv₁, Finset.mem_filter] at hmem; exact hmem.2
          obtain ⟨v₃, hv₃A, hnv₃w₀, hnv₂v₃⟩ :=
            exists_nonadj_in_A_of_double_star hfree huA hv₂A hw₀B hw₁B hw_ne hv₂w₀ hw₀₁
          have hv₃_ne_v₁ : v₃ ≠ v₁ := fun h ↦ hnv₂v₃ (h ▸ hv₁₂_adj.symm)
          have hv₃_not_B := inter_outerVerts_eq_empty_of_secondNbrs_eq hsec hv₃A hnv₃w₀
          have hv₃A1 := mem_A1_of_nonadj_in_A huA hv₃A hv₂A
            (fun h ↦ hnv₃w₀ (h ▸ hv₂w₀)) (fun h ↦ hnv₂v₃ h.symm)
          have hv₃_deg_le := degree_le_sub_two_of_mem_A1_inter_empty huA hv₃A1 hv₃_not_B
          exact merrisVertexBound_lt_contradiction_two ht hfree hz_deg hlt_mer hv₃_ne_v₁.symm
            hz_v₁ (hz_adj v₃ hv₃A hv₃A1) hv₁_deg_le hv₃_deg_le
      rcases mem_apex_trichotomy G u z with hzu | hzA | hzB
      · exact case1_or_u fun y hy _ ↦ hzu ▸ (G.mem_neighborFinset u y).mp hy
      · by_cases hzA0 : z ∈ nearApexA0 G t u
        · exact case1_or_u fun y hy hy1 ↦ adj_of_mem_nearApexA0 huA hzA0 hy fun heq ↦
            Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) hzA0 (heq ▸ hy1)
        · exact two_le_card_secondNbrs_ge_five_case2 ht5 hn hcard hconn hfree hmax hx_pos hx_eig
            hu_max huA (by rw [nearApexA1_def, Finset.mem_sdiff]; exact ⟨hzA, hzA0⟩)
            hz_deg hlt_mer hsec hw₀B hw₁B hw_ne hw₀₁
      · have hzw₀ : z = w₀ := by
          by_contra hne
          have hdeg2 := degree_outerVert_le_two_of_notMem_secondNbrs hconn hfree huA hzB
            (by rw [hsec, Finset.mem_singleton]; exact hne)
          omega
        subst hzw₀
        have hw₁_deg2 := degree_outerVert_le_two_of_notMem_secondNbrs hconn hfree huA hw₁B
          (by rw [hsec, Finset.mem_singleton]; exact hw_ne.symm)
        exact merrisVertexBound_lt_contradiction_one ht hfree hz_deg hlt_mer hw₀₁ (by omega)

end Lemma35Prime

end Papers.arxiv_2202_09569
