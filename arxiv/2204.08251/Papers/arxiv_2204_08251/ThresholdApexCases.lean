module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.ThresholdStructure

import Mathlib.Tactic

/-!
# Apex Gluing Isomorphisms for Extremal Threshold Graphs

This module establishes the four inductive apex-gluing isomorphism cases characterizing equality
for finite threshold graphs of given clique number `k` and size `m`.

## Main declarations

* `Papers.arxiv_2204_08251.adaptedColex_apex_glue_a1_lt`: apex gluing for `a = 1`, `b < k - 2`.
* `Papers.arxiv_2204_08251.adaptedColex_apex_glue_a1_top`: apex gluing for `a = 1`, `b = k - 2`.
* `Papers.arxiv_2204_08251.adaptedColex_apex_glue_a_eq2`: apex gluing for `a = 2`,
  `0 ≤ b ≤ k - 2` (via `swapAdaptedColexA2`).
* `Papers.arxiv_2204_08251.adaptedColex_apex_glue_a_ge3`: apex gluing for `a ≥ 3`,
  `0 ≤ b ≤ k - 2`.

## Source correspondence

* Section 3 (, `arXiv:2204.08251`): uniqueness characterization in the inductive
  step of Theorem 12.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

section ApexGluingCases

private lemma card_filter_fin_lt_apex (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  refine (Finset.card_bij
    (fun i (hi : i ∈ Finset.univ.filter fun i : Fin n ↦ i.val < k) ↦
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)).trans (by simp)

private noncomputable def neighborFinsetImage {W U : Type*} [Fintype W] [DecidableEq U]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) {n : ℕ}
    (eqvN : Fin n ≃ {w : W // w ∈ H.neighborFinset v})
    {G_U : SimpleGraph U} (e' : H.induce {w : W | w ≠ v} ≃g G_U) : Finset U :=
  Finset.univ.image (fun j : Fin n ↦
    e' ⟨(eqvN j).1, (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩)

private lemma card_neighborFinsetImage {W U : Type*} [Fintype W] [DecidableEq U]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) {n : ℕ}
    (eqvN : Fin n ≃ {w : W // w ∈ H.neighborFinset v})
    {G_U : SimpleGraph U} (e' : H.induce {w : W | w ≠ v} ≃g G_U) :
    (neighborFinsetImage H v eqvN e').card = n := by
  rw [neighborFinsetImage, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ eqvN.injective
    (Subtype.ext (Subtype.mk.inj (e'.injective h)))), Finset.card_univ, Fintype.card_fin]

private lemma mem_neighborFinset_image_iff {W U : Type*} [Fintype W] [DecidableEq U]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) {n : ℕ}
    (eqvN : Fin n ≃ {w : W // w ∈ H.neighborFinset v})
    {G_U : SimpleGraph U} (e' : H.induce {w : W | w ≠ v} ≃g G_U)
    (T_H : Finset {w : W // w ≠ v})
    (hTH : ∀ u : {w : W // w ≠ v}, u ∈ T_H ↔ u.1 ∈ H.neighborFinset v)
    (u : {w : W // w ≠ v}) :
    u ∈ T_H ↔ e' u ∈ neighborFinsetImage H v eqvN e' := by
  rw [neighborFinsetImage, hTH u]
  refine ⟨fun huN ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨j, hj⟩ := eqvN.surjective ⟨u.1, huN⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    congr 1; exact Subtype.ext (Subtype.mk.inj hj)
  · rcases Finset.mem_image.mp hu with ⟨j, _, heq⟩
    have hu_eq : u = ⟨(eqvN j).1,
        (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ :=
      e'.injective heq.symm
    rw [hu_eq]
    exact (eqvN j).2

private lemma sum_degree_neighborFinsetImage {W U : Type*} [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) {n : ℕ}
    (eqvN : Fin n ≃ {w : W // w ∈ H.neighborFinset v})
    {G_U : SimpleGraph U} [DecidableRel G_U.Adj] (e' : H.induce {w : W | w ≠ v} ≃g G_U) :
    ∑ u ∈ neighborFinsetImage H v eqvN e', G_U.degree u =
      ∑ j : Fin n, (H.induce {w : W | w ≠ v}).degree
        ⟨(eqvN j).1, (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ := by
  rw [neighborFinsetImage, Finset.sum_image (fun j₁ _ j₂ _ h ↦ eqvN.injective (Subtype.ext
    (Subtype.mk.inj (e'.injective h))))]
  exact Finset.sum_congr rfl fun j _ ↦ e'.degree_eq _

/-- Apex gluing isomorphism for `a = 1`, `b < k - 2`. -/
lemma adaptedColex_apex_glue_a1_lt {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k b : ℕ) (hk : 3 ≤ k) (hb : b < k - 2)
    (v : W) (eqvN : Fin (k - 1) ≃ {w : W // w ∈ H.neighborFinset v})
    (e' : H.induce {w : W | w ≠ v} ≃g adaptedColexGraph (k - 1) 1 b)
    (hz_ge : ∀ j : Fin (k - 1), k - 2 ≤ (H.induce {w : W | w ≠ v}).degree
      ⟨(eqvN j).1, (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩) :
    Nonempty (H ≃g adaptedColexGraph k 1 b) := by
  classical
  let T_target : Finset (Fin ((k - 1) - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) :=
    insert (.inr (.inl 0)) (Finset.univ.image Sum.inl)
  have hT_card : T_target.card = k - 1 := by
    have hnot : (.inr (.inl 0) :
        Fin ((k - 1) - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) ∉
        (Finset.univ : Finset (Fin ((k - 1) - 1))).image Sum.inl := by
      simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj h),
      Finset.card_univ, Fintype.card_fin]
    omega
  let T_img := neighborFinsetImage H v eqvN e'
  have hT_img_card : T_img.card = k - 1 := card_neighborFinsetImage H v eqvN e'
  have hT_sub : T_img ⊆ T_target := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hdeg_ge : k - 2 ≤ (adaptedColexGraph (k - 1) 1 b).degree
        (e' ⟨(eqvN j).1,
          (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩) := by
      rw [e'.degree_eq]; exact hz_ge j
    rcases hx_eq : e' ⟨(eqvN j).1,
        (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ with
        i | x | y
    · simp [T_target]
    · fin_cases x; simp [T_target]
    · rw [hx_eq, degree_adaptedColexGraph_inr_inr (k - 1) 1 b (by omega) (by omega)] at hdeg_ge
      omega
  have hT_eq : T_img = T_target :=
    Finset.eq_of_subset_of_card_le hT_sub (by omega)
  let T_H : Finset {w : W // w ≠ v} :=
    Finset.univ.filter fun u : {w : W // w ≠ v} ↦ u.1 ∈ H.neighborFinset v
  have hTH_adj : ∀ u : {w : W // w ≠ v}, H.Adj v u.1 ↔ u ∈ T_H := fun u ↦ by
    simp [T_H, H.mem_neighborFinset]
  have hT_iso : ∀ u : {w : W // w ≠ v}, u ∈ T_H ↔ e' u ∈ T_target := fun u ↦ by
    rw [← hT_eq]
    exact mem_neighborFinset_image_iff H v eqvN e' T_H (fun u ↦ by simp [T_H]) u
  exact ⟨(iso_apexGraph H v T_H hTH_adj).some.trans
    ((apexGraph_congr_iso e' hT_iso).some.trans
      (apexGraph_adaptedColex_case_a1_lt hk hb).some)⟩

/-- Apex gluing isomorphism for `a = 1`, `b = k - 2`. -/
lemma adaptedColex_apex_glue_a1_top {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) (hk : 3 ≤ k)
    (v : W) (hNv_clique : H.IsClique (H.neighborFinset v : Set W))
    (eqvN : Fin (k - 1) ≃ {w : W // w ∈ H.neighborFinset v})
    (e' : H.induce {w : W | w ≠ v} ≃g adaptedColexGraph (k - 1) 2 0) :
    Nonempty (H ≃g adaptedColexGraph k 1 (k - 2)) := by
  classical
  let T_img := neighborFinsetImage H v eqvN e'
  have hT_img_card : T_img.card = k - 1 := card_neighborFinsetImage H v eqvN e'
  have hT_clique : (adaptedColexGraph (k - 1) 2 0).IsClique (T_img : Set _) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, rfl⟩
    exact e'.map_rel_iff.mpr
      (hNv_clique (eqvN j₁).2 (eqvN j₂).2 fun h ↦ hne (congrArg e' (Subtype.ext h)))
  let A_inl : Finset (Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1)) :=
    Finset.univ.image Sum.inl
  have hA_card : A_inl.card = k - 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj h),
      Finset.card_univ, Fintype.card_fin]
    omega
  have h_compl : (T_img \ A_inl).Nonempty := by
    have hlt : A_inl.card < T_img.card := by omega
    exact Finset.nonempty_of_ne_empty fun h ↦ by
      have hsub : T_img ⊆ A_inl := Finset.sdiff_eq_empty_iff_subset.mp h
      have := Finset.card_le_card hsub; omega
  obtain ⟨z₀, hz₀⟩ := h_compl
  obtain ⟨hz₀_T, hz₀_notA⟩ := Finset.mem_sdiff.mp hz₀
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 2, z₀ = .inr (.inl x₀) := by
    rcases z₀ with i | x | y
    · exact False.elim (hz₀_notA (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)))
    · exact ⟨x, rfl⟩
    · exact Fin.elim0 y
  subst hx₀
  let T_target : Finset (Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1)) :=
    insert (.inr (.inl x₀)) A_inl
  have hT_target_card : T_target.card = k - 1 := by
    have hnot : (.inr (.inl x₀) :
        Fin ((k - 1) - 1) ⊕ Fin 2 ⊕ Fin (if (0 : ℕ) = 0 then 0 else 1)) ∉ A_inl := by
      simp [A_inl]
    rw [Finset.card_insert_of_notMem hnot, hA_card]; omega
  have hT_sub : T_img ⊆ T_target := by
    intro u hu
    rcases u with i | x | y
    · simp [T_target, A_inl]
    · simp only [T_target, Finset.mem_insert]
      by_contra hne_x
      push Not at hne_x
      have hadj := hT_clique hu hz₀_T (fun h ↦ hne_x.1 (by rw [h]))
      simp [adaptedColexGraph_adj] at hadj
    · exact Fin.elim0 y
  have hT_eq : T_img = T_target := Finset.eq_of_subset_of_card_le hT_sub (by omega)
  let T_H : Finset {w : W // w ≠ v} :=
    Finset.univ.filter fun u : {w : W // w ≠ v} ↦ u.1 ∈ H.neighborFinset v
  have hTH_adj : ∀ u : {w : W // w ≠ v}, H.Adj v u.1 ↔ u ∈ T_H := fun u ↦ by
    simp [T_H, H.mem_neighborFinset]
  have hT_iso : ∀ u : {w : W // w ≠ v}, u ∈ T_H ↔ e' u ∈ T_target := fun u ↦ by
    rw [← hT_eq]
    exact mem_neighborFinset_image_iff H v eqvN e' T_H (fun u ↦ by simp [T_H]) u
  exact ⟨(iso_apexGraph H v T_H hTH_adj).some.trans
    ((apexGraph_congr_iso e' hT_iso).some.trans
      (apexGraph_adaptedColex_case_a1_top hk x₀).some)⟩

private lemma adaptedColex_a2_missing_clique_ge (k b : ℕ) (hk : 3 ≤ k) (hb : b ≤ k - 2)
    (T_img : Finset (Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)))
    (hT_no_inr_inr : ∀ u ∈ T_img, ¬ ∃ y, u = .inr (.inr y))
    (hsum_T : ∑ u ∈ T_img, (adaptedColexGraph k 1 b).degree u = (k - 1) * (k - 1) + b)
    (i₀ : Fin (k - 1)) (hi₀_not : .inl i₀ ∉ T_img) :
    b ≤ i₀.val := by
  classical
  let T_inl : Finset (Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) :=
    Finset.univ.image Sum.inl
  by_contra hi₀_lt
  have hi₀_lt' : i₀.val < b := by omega
  have hbij : (Finset.univ.filter fun i : Fin (k - 1) ↦ i.val < b).card ≤
      (T_img.filter fun u ↦ (adaptedColexGraph k 1 b).degree u = k).card := by
    by_contra hlt_k
    have hnot_all : ¬ ∀ i : Fin (k - 1), i.val < b → .inl i ∈ T_img := by
      intro hall
      have hsub_k : ((Finset.univ.filter fun i : Fin (k - 1) ↦ i.val < b).image Sum.inl) ⊆
          T_img.filter fun u ↦ (adaptedColexGraph k 1 b).degree u = k := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        have hi' := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨hall i hi', ?_⟩
        rw [degree_adaptedColexGraph_inl, ite_eq_left hi']; omega
      have hle := Finset.card_le_card hsub_k
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj h)] at hle
      omega
    push Not at hnot_all
    obtain ⟨i₁, hi₁_lt, hi₁_not⟩ := hnot_all
    have hT_sub_union : T_img ⊆ (T_inl.erase (.inl i₁)) ∪ {.inr (.inl 0)} := by
      intro u hu
      rcases u with i | x | y
      · by_cases hi1 : i = i₁
        · exact False.elim (hi₁_not (hi1 ▸ hu))
        · exact Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨fun h ↦ hi1 (Sum.inl.inj h),
              Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)⟩)
      · fin_cases x; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact False.elim (hT_no_inr_inr _ hu ⟨y, rfl⟩)
    have hsum_le_T : ∑ u ∈ T_img, (adaptedColexGraph k 1 b).degree u ≤
        (∑ u ∈ T_inl.erase (.inl i₁), (adaptedColexGraph k 1 b).degree u) +
          (adaptedColexGraph k 1 b).degree (.inr (.inl 0)) := by
      have h1 : ∑ u ∈ T_img, (adaptedColexGraph k 1 b).degree u ≤
          ∑ u ∈ (T_inl.erase (.inl i₁)) ∪ {.inr (.inl 0)},
            (adaptedColexGraph k 1 b).degree u :=
        Finset.sum_le_sum_of_subset hT_sub_union
      have hnot_mem : (.inr (.inl 0) :
          Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) ∉
          T_inl.erase (.inl i₁) := fun h ↦ by
        have := Finset.mem_of_mem_erase h
        simp [T_inl] at this
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hnot_mem),
        Finset.sum_singleton] at h1
      exact h1
    have hsum_Tin_eq : (∑ u ∈ T_inl, (adaptedColexGraph k 1 b).degree u) =
        (k - 1) * (k - 1) + b := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      have hpt : ∀ i : Fin (k - 1),
          (adaptedColexGraph k 1 b).degree (.inl i) =
            (k - 1) + if i.val < b then 1 else 0 := fun i ↦ by
        rw [degree_adaptedColexGraph_inl]; split_ifs <;> omega
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, sum_boole, Nat.cast_id,
        card_filter_fin_lt_apex (k - 1) b (by omega)]
    have hdeg_i₁ : (adaptedColexGraph k 1 b).degree (.inl i₁) = k := by
      rw [degree_adaptedColexGraph_inl, ite_eq_left hi₁_lt]; omega
    have hdeg_x0 : (adaptedColexGraph k 1 b).degree (.inr (.inl 0)) = k - 1 :=
      degree_adaptedColexGraph_inr_inl k 1 b 0
    have hsplit_Tin := Finset.add_sum_erase T_inl
      (fun u ↦ (adaptedColexGraph k 1 b).degree u)
      (by simp [T_inl] : (.inl i₁ : Fin (k - 1) ⊕ Fin 1 ⊕
        Fin (if b = 0 then 0 else 1)) ∈ T_inl)
    omega
  have h_only_k : ∀ u : Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1),
      (adaptedColexGraph k 1 b).degree u = k →
      ∃ i : Fin (k - 1), u = .inl i ∧ i.val < b := fun u hu_k ↦ by
    rcases u with i | x | y
    · rw [degree_adaptedColexGraph_inl] at hu_k
      split_ifs at hu_k with hi
      · exact ⟨i, rfl, hi⟩
      · omega
    · rw [degree_adaptedColexGraph_inr_inl] at hu_k; omega
    · rw [degree_adaptedColexGraph_inr_inr k 1 b (by omega) hb] at hu_k; omega
  let proj : Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1) → Fin (k - 1)
    | .inl i => i
    | _ => ⟨0, by omega⟩
  have hsub_inj : Set.MapsTo proj
      (T_img.filter fun u ↦ (adaptedColexGraph k 1 b).degree u = k : Finset _)
      (Finset.univ.filter fun i : Fin (k - 1) ↦ i.val < b : Finset _) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hu_k⟩
    rcases h_only_k u hu_k with ⟨i, rfl, hi⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hinj_on : Set.InjOn proj
      (T_img.filter fun u ↦ (adaptedColexGraph k 1 b).degree u = k : Finset _) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases h_only_k u₁ (Finset.mem_filter.mp hu₁).2 with ⟨i₁, rfl, _⟩
    rcases h_only_k u₂ (Finset.mem_filter.mp hu₂).2 with ⟨i₂, rfl, _⟩
    exact congrArg Sum.inl heq
  have hle_b := Finset.card_le_card_of_injOn proj hsub_inj hinj_on
  have heq_b := le_antisymm hle_b hbij
  have hsub_fin : (T_img.filter fun u ↦ (adaptedColexGraph k 1 b).degree u = k).image proj ⊆
      Finset.univ.filter fun i : Fin (k - 1) ↦ i.val < b :=
    Finset.image_subset_iff.mpr fun u hu ↦ Finset.mem_coe.mp (hsub_inj hu)
  have hbij_eq := Finset.eq_of_subset_of_card_le hsub_fin
    (by rw [Finset.card_image_of_injOn hinj_on]; exact heq_b.ge)
  have hi₀_mem_img : i₀ ∈ (T_img.filter fun u ↦
      (adaptedColexGraph k 1 b).degree u = k).image proj :=
    hbij_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt'⟩
  rcases Finset.mem_image.mp hi₀_mem_img with ⟨u, hu, hu_eq⟩
  rcases h_only_k u (Finset.mem_filter.mp hu).2 with ⟨i, rfl, _⟩
  have : i = i₀ := hu_eq
  subst this
  exact hi₀_not (Finset.mem_filter.mp hu).1

/-- Apex gluing isomorphism for `a = 2`, `0 ≤ b ≤ k - 2`. -/
lemma adaptedColex_apex_glue_a_eq2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k b : ℕ) (hk : 3 ≤ k) (hb : b ≤ k - 2)
    (v : W) (eqvN : Fin (k - 1) ≃ {w : W // w ∈ H.neighborFinset v})
    (e' : H.induce {w : W | w ≠ v} ≃g adaptedColexGraph k 1 b)
    (hz_ge : ∀ j : Fin (k - 1), k - 1 ≤ (H.induce {w : W | w ≠ v}).degree
      ⟨(eqvN j).1, (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩)
    (hz_sum : ∑ j : Fin (k - 1), (H.induce {w : W | w ≠ v}).degree
      ⟨(eqvN j).1, (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ =
      (k - 1) * (k - 1) + b) :
    Nonempty (H ≃g adaptedColexGraph k 2 b) := by
  classical
  let T_img := neighborFinsetImage H v eqvN e'
  have hT_img_card : T_img.card = k - 1 := card_neighborFinsetImage H v eqvN e'
  have hT_deg : ∀ u ∈ T_img, k - 1 ≤ (adaptedColexGraph k 1 b).degree u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rw [e'.degree_eq]
    exact hz_ge j
  let T_inl : Finset (Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) :=
    Finset.univ.image Sum.inl
  have hT_inl_card : T_inl.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj h),
      Finset.card_univ, Fintype.card_fin]
  let T_H : Finset {w : W // w ≠ v} :=
    Finset.univ.filter fun u : {w : W // w ≠ v} ↦ u.1 ∈ H.neighborFinset v
  have hTH_adj : ∀ u : {w : W // w ≠ v}, H.Adj v u.1 ↔ u ∈ T_H := fun u ↦ by
    simp [T_H, H.mem_neighborFinset]
  have hT_img_iff : ∀ u : {w : W // w ≠ v}, u ∈ T_H ↔ e' u ∈ T_img := fun u ↦
    mem_neighborFinset_image_iff H v eqvN e' T_H (fun u ↦ by simp [T_H]) u
  have hT_no_inr_inr : ∀ u ∈ T_img, ¬ ∃ y, u = .inr (.inr y) := by
    rintro u hu ⟨y, rfl⟩
    have hdeg := hT_deg _ hu
    rw [degree_adaptedColexGraph_inr_inr k 1 b (by omega) hb] at hdeg
    omega
  by_cases hsub_inl : T_img ⊆ T_inl
  · have hT_eq : T_img = T_inl :=
      Finset.eq_of_subset_of_card_le hsub_inl (by omega)
    exact ⟨(iso_apexGraph H v T_H hTH_adj).some.trans
      ((apexGraph_congr_iso e' (fun u ↦ by rw [hT_img_iff, hT_eq])).some.trans
        (apexGraph_adaptedColex_case_a_ge2 k 1 b).some)⟩
  · have h_compl : (T_img \ T_inl).Nonempty := Finset.nonempty_of_ne_empty fun h ↦
      hsub_inl (Finset.sdiff_eq_empty_iff_subset.mp h)
    obtain ⟨z₀, hz₀⟩ := h_compl
    obtain ⟨hz₀_T, hz₀_not⟩ := Finset.mem_sdiff.mp hz₀
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 1, z₀ = .inr (.inl x₀) := by
      rcases z₀ with i | x | y
      · exact False.elim (hz₀_not (by simp [T_inl]))
      · exact ⟨x, rfl⟩
      · exact False.elim (hT_no_inr_inr _ hz₀_T ⟨y, rfl⟩)
    subst hx₀
    have hx₀_eq : x₀ = 0 := Subsingleton.elim x₀ 0
    subst hx₀_eq
    have h_miss : (T_inl \ T_img).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hcard_lt : T_inl.card < (insert (.inr (.inl 0) :
          Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) T_inl).card := by
        rw [Finset.card_insert_of_notMem (by simp [T_inl])]; omega
      have hsub_ins : insert (.inr (.inl 0)) T_inl ⊆ T_img :=
        Finset.insert_subset_iff.mpr ⟨hz₀_T, hemp⟩
      have := Finset.card_le_card hsub_ins
      omega
    obtain ⟨w₀, hw₀⟩ := h_miss
    obtain ⟨hw₀_inl, hw₀_not⟩ := Finset.mem_sdiff.mp hw₀
    obtain ⟨i₀, hi₀_eq⟩ : ∃ i₀ : Fin (k - 1), w₀ = .inl i₀ := by
      rcases w₀ with i | x | y
      · exact ⟨i, rfl⟩
      · simp [T_inl] at hw₀_inl
      · simp [T_inl] at hw₀_inl
    subst hi₀_eq
    have hsum_T_eq : ∑ u ∈ T_img, (adaptedColexGraph k 1 b).degree u =
        (k - 1) * (k - 1) + b :=
      (sum_degree_neighborFinsetImage H v eqvN e').trans hz_sum
    have hi₀_ge := adaptedColex_a2_missing_clique_ge k b hk hb
      T_img hT_no_inr_inr hsum_T_eq i₀ hw₀_not
    let eswap := swapAdaptedColexA2 i₀ hi₀_ge
    have hT_swap : ∀ u : {w : W // w ≠ v}, u ∈ T_H ↔ eswap (e' u) ∈ T_inl := fun u ↦ by
      rw [hT_img_iff u]
      have hT_sub_u : T_img ⊆ insert (.inr (.inl 0)) (T_inl.erase (.inl i₀)) := by
        intro z hz
        rcases z with i | x | y
        · by_cases hi : i = i₀
          · exact False.elim (hw₀_not (hi ▸ hz))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ hi (Sum.inl.inj h), by simp [T_inl]⟩)
        · fin_cases x; exact Finset.mem_insert_self _ _
        · exact False.elim (hT_no_inr_inr _ hz ⟨y, rfl⟩)
      have hcard_u : (insert (.inr (.inl 0) :
          Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1))
          (T_inl.erase (.inl i₀))).card = k - 1 := by
        have hnot : (.inr (.inl 0) :
            Fin (k - 1) ⊕ Fin 1 ⊕ Fin (if b = 0 then 0 else 1)) ∉
            T_inl.erase (.inl i₀) := fun h ↦ by
          have := Finset.mem_of_mem_erase h; simp [T_inl] at this
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_erase_of_mem (by simp [T_inl]), hT_inl_card]
        omega
      have hT_eq_u := Finset.eq_of_subset_of_card_le hT_sub_u (by omega)
      rw [hT_eq_u]
      rcases h_eq : e' u with i | x | y
      · by_cases hi : i = i₀
        · subst hi; simp [eswap, T_inl]
        · simp [eswap, T_inl, hi]
      · fin_cases x; simp [eswap, T_inl]
      · simp [eswap, T_inl]
    exact ⟨(iso_apexGraph H v T_H hTH_adj).some.trans
      ((apexGraph_congr_iso (e'.trans eswap) hT_swap).some.trans
        (apexGraph_adaptedColex_case_a_ge2 k 1 b).some)⟩

/-- Apex gluing isomorphism for `a ≥ 3`, `0 ≤ b ≤ k - 2`. -/
lemma adaptedColex_apex_glue_a_ge3 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k a b : ℕ) (hk : 3 ≤ k) (ha : 3 ≤ a)
    (hb : b ≤ k - 2) (v : W) (eqvN : Fin (k - 1) ≃ {w : W // w ∈ H.neighborFinset v})
    (e' : H.induce {w : W | w ≠ v} ≃g adaptedColexGraph k (a - 1) b)
    (hz_ge : ∀ j : Fin (k - 1), k - 3 + a ≤ (H.induce {w : W | w ≠ v}).degree
      ⟨(eqvN j).1, (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩) :
    Nonempty (H ≃g adaptedColexGraph k a b) := by
  classical
  let T_img := neighborFinsetImage H v eqvN e'
  have hT_img_card : T_img.card = k - 1 := card_neighborFinsetImage H v eqvN e'
  have hT_deg : ∀ u ∈ T_img, k - 3 + a ≤ (adaptedColexGraph k (a - 1) b).degree u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rw [e'.degree_eq]
    exact hz_ge j
  let T_inl : Finset (Fin (k - 1) ⊕ Fin (a - 1) ⊕ Fin (if b = 0 then 0 else 1)) :=
    Finset.univ.image Sum.inl
  have hT_inl_card : T_inl.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj h),
      Finset.card_univ, Fintype.card_fin]
  let T_H : Finset {w : W // w ≠ v} :=
    Finset.univ.filter fun u : {w : W // w ≠ v} ↦ u.1 ∈ H.neighborFinset v
  have hTH_adj : ∀ u : {w : W // w ≠ v}, H.Adj v u.1 ↔ u ∈ T_H := fun u ↦ by
    simp [T_H, H.mem_neighborFinset]
  have hT_img_iff : ∀ u : {w : W // w ≠ v}, u ∈ T_H ↔ e' u ∈ T_img := fun u ↦
    mem_neighborFinset_image_iff H v eqvN e' T_H (fun u ↦ by simp [T_H]) u
  have hT_sub_inl : T_img ⊆ T_inl := by
    intro u hu
    have hdeg := hT_deg u hu
    rcases u with i | x | y
    · simp [T_inl]
    · rw [degree_adaptedColexGraph_inr_inl] at hdeg; omega
    · rw [degree_adaptedColexGraph_inr_inr k (a - 1) b (by omega) hb] at hdeg; omega
  have hT_eq : T_img = T_inl :=
    Finset.eq_of_subset_of_card_le hT_sub_inl (by omega)
  have ha_split : a = (a - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ a)).symm
  rw [ha_split]
  exact ⟨(iso_apexGraph H v T_H hTH_adj).some.trans
    ((apexGraph_congr_iso e' (fun u ↦ by rw [hT_img_iff, hT_eq])).some.trans
      (apexGraph_adaptedColex_case_a_ge2 k (a - 1) b).some)⟩

end ApexGluingCases

end Papers.arxiv_2204_08251
