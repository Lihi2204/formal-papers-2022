module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.WalkStructure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Shortest-Path Augmentation in the Weighted Exchange Multi-Graph

This module proves Lemma 3.3 (`lemma:augment`, `main.tex:536`) and its three component claims from
Appendix A.2 (`main.tex:1078-1207`) for Ta-Wei Tu, *Subquadratic Weighted Matroid Intersection
Under Rank Oracles* (`arXiv:2212.00508`).

## Main results

* `claim_intersection_increases` (`main.tex:1078`): `|Ŝ₁ ∩ Ŝ₂| = |S₁ ∩ S₂| + 1`.
* `claim_keep_independence` (`claim:keep_independence`, `main.tex:1134`): `Ŝ₁ ∈ I₁` and `Ŝ₂ ∈ I₂`.
* `claim_keep_maximum` (`claim:keep_maximum`, `main.tex:1169`): `Ŝᵢ` is `ŵ^ε_i`-maximum.
* `lemma_augment` (`lemma:augment`, `main.tex:536`): `(ŵ^ε, Ŝ)` is an `ε`-partial-solution with
  strictly larger intersection.
-/

public section

namespace Papers.arxiv_2212_00508

/-! ### Claim 1: Augmentation strictly increases `|S₁ ∩ S₂|` (`main.tex:1078-1129`) -/

section IntersectionIncrease

variable {α β : Type*} [DecidableEq α]

/-- **Unlabeled Claim (`main.tex:1078-1129`)**: augmenting along a shortest least-edge `st`-path
`P` increases the common intersection size by exactly `1`:
`|\hat{S}_1 ∩ \hat{S}_2| = |S₁ ∩ S₂| + 1` (hence `> |S₁ ∩ S₂|`). -/
theorem claim_intersection_increases
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    (augSet₁ S₁ es ∩ augSet₂ S₂ es).card = (S₁ ∩ S₂).card + 1 := by
  have hnd : (walkVertices v₀ es).Nodup := hshort.nodup hS₁ hS₂
  obtain ⟨hkpos, hint⟩ := hshort.internal_mem_inter_or_compl hS₁ hS₂
  obtain ⟨hv₀, hvalid, hend⟩ := isSTPath_iff.mp (isShortestSTPath_iff.mp hshort).1
  set k := es.length
  -- Vertex index injection `v : Fin (k + 1) → α`.
  let v : Fin (k + 1) → α := fun i ↦ walkVertex v₀ es i.1
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hi : i.1 < (walkVertices v₀ es).length := by rw [length_walkVertices]; exact i.2
    have hj : j.1 < (walkVertices v₀ es).length := by rw [length_walkVertices]; exact j.2
    have hget : (walkVertices v₀ es)[i.1]'hi = (walkVertices v₀ es)[j.1]'hj := by
      rw [walkVertices_getElem, walkVertices_getElem]; exact hij
    have hfeq : (⟨i.1, hi⟩ : Fin (walkVertices v₀ es).length) = ⟨j.1, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hget
    exact Fin.ext (Fin.mk.inj hfeq)
  -- Membership characterizations in `tail(P ∩ E₁)`, `head(P ∩ E₁)`, `head(P ∩ E₂)`, `tail(P ∩ E₂)`.
  have hmem_e1_tail : ∀ z, z ∈ ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.tail).toFinset ↔
      ∃ i : Fin k, (es[i.1]'i.2).kind = .e1 ∧ v i.castSucc = z := by
    intro z
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨he_mem, hk_eq⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_mem
      exact ⟨⟨i, hi⟩, hk_eq, (hvalid.tail_eq_walkVertex hi).symm⟩
    · rintro ⟨⟨i, hi⟩, hk_eq, rfl⟩
      exact ⟨es[i]'hi, ⟨List.getElem_mem hi, hk_eq⟩, hvalid.tail_eq_walkVertex hi⟩
  have hmem_e1_head : ∀ z, z ∈ ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.head).toFinset ↔
      ∃ i : Fin k, (es[i.1]'i.2).kind = .e1 ∧ v i.succ = z := by
    intro z
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨he_mem, hk_eq⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_mem
      exact ⟨⟨i, hi⟩, hk_eq, walkVertex_succ v₀ es hi⟩
    · rintro ⟨⟨i, hi⟩, hk_eq, rfl⟩
      exact ⟨es[i]'hi, ⟨List.getElem_mem hi, hk_eq⟩, (walkVertex_succ v₀ es hi).symm⟩
  have hmem_e2_tail : ∀ z, z ∈ ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.tail).toFinset ↔
      ∃ i : Fin k, (es[i.1]'i.2).kind = .e2 ∧ v i.castSucc = z := by
    intro z
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨he_mem, hk_eq⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_mem
      exact ⟨⟨i, hi⟩, hk_eq, (hvalid.tail_eq_walkVertex hi).symm⟩
    · rintro ⟨⟨i, hi⟩, hk_eq, rfl⟩
      exact ⟨es[i]'hi, ⟨List.getElem_mem hi, hk_eq⟩, hvalid.tail_eq_walkVertex hi⟩
  have hmem_e2_head : ∀ z, z ∈ ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.head).toFinset ↔
      ∃ i : Fin k, (es[i.1]'i.2).kind = .e2 ∧ v i.succ = z := by
    intro z
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨he_mem, hk_eq⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_mem
      exact ⟨⟨i, hi⟩, hk_eq, walkVertex_succ v₀ es hi⟩
    · rintro ⟨⟨i, hi⟩, hk_eq, rfl⟩
      exact ⟨es[i]'hi, ⟨List.getElem_mem hi, hk_eq⟩, (walkVertex_succ v₀ es hi).symm⟩
  set Pset : Finset α := Finset.univ.image v
  set A := augSet₁ S₁ es ∩ augSet₂ S₂ es
  set B := S₁ ∩ S₂
  -- Outside `Pset`, `A` and `B` agree!
  have hout : A \ Pset = B \ Pset := by
    ext z
    simp only [A, B, augSet₁_eq, augSet₂_eq, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
      hmem_e1_tail, hmem_e1_head, hmem_e2_tail, hmem_e2_head]
    constructor
    · rintro ⟨⟨⟨hz1, _⟩ | ⟨i, _, hi⟩, ⟨hz2, _⟩ | ⟨j, _, hj⟩⟩, hzP⟩
      · exact ⟨⟨hz1, hz2⟩, hzP⟩
      · exact absurd (hj ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)) hzP
      · exact absurd (hi ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)) hzP
      · exact absurd (hi ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)) hzP
    · rintro ⟨⟨hz1, hz2⟩, hzP⟩
      refine ⟨⟨.inl ⟨hz1, fun ⟨i, _, hi⟩ ↦
          hzP (hi ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))⟩,
        .inl ⟨hz2, fun ⟨i, _, hi⟩ ↦
          hzP (hi ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))⟩⟩, hzP⟩
  -- Compare `|A ∩ Pset|` and `|B ∩ Pset|` using our telescoping edge-kind identity!
  have hcardA : A.card = (A \ Pset).card + (A ∩ Pset).card :=
    (Finset.card_sdiff_add_card_inter A Pset).symm
  have hcardB : B.card = (B \ Pset).card + (B ∩ Pset).card :=
    (Finset.card_sdiff_add_card_inter B Pset).symm
  -- Rewrite `(A ∩ Pset).card` and `(B ∩ Pset).card` as sums over `Fin (k + 1)`.
  have hsum_A : (A ∩ Pset).card = ∑ j : Fin (k + 1), if v j ∈ A then 1 else 0 := by
    have hbij : A ∩ Pset = (Finset.univ.filter fun j : Fin (k + 1) ↦ v j ∈ A).image v := by
      ext z
      simp only [Finset.mem_inter, Pset, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      constructor
      · rintro ⟨hzA, ⟨j, rfl⟩⟩; exact ⟨j, hzA, rfl⟩
      · rintro ⟨j, hjA, rfl⟩; exact ⟨hjA, ⟨j, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ hv_inj, Finset.card_filter]
  have hsum_B : (B ∩ Pset).card = ∑ j : Fin (k + 1), if v j ∈ B then 1 else 0 := by
    have hbij : B ∩ Pset = (Finset.univ.filter fun j : Fin (k + 1) ↦ v j ∈ B).image v := by
      ext z
      simp only [Finset.mem_inter, Pset, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      constructor
      · rintro ⟨hzB, ⟨j, rfl⟩⟩; exact ⟨j, hzB, rfl⟩
      · rintro ⟨j, hjB, rfl⟩; exact ⟨hjB, ⟨j, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ hv_inj, Finset.card_filter]
  -- Now prove the exact pointwise identity in `ℤ` for each `j : Fin (k + 1)`:
  -- `1_{v j ∈ A} - 1_{v j ∈ B} = inE1(j) + outE2(j) - (if 0 < j ∧ j < k then 1 else 0)`.
  let inE1 (j : Fin (k + 1)) : ℤ :=
    if h : 0 < j.1 then if (es[j.1 - 1]'(by omega)).kind = .e1 then 1 else 0 else 0
  let outE2 (j : Fin (k + 1)) : ℤ :=
    if h : j.1 < k then if (es[j.1]'h).kind = .e2 then 1 else 0 else 0
  let isMid (j : Fin (k + 1)) : ℤ :=
    if 0 < j.1 ∧ j.1 < k then 1 else 0
  have hpt : ∀ j : Fin (k + 1),
      (if v j ∈ A then (1 : ℤ) else 0) - (if v j ∈ B then (1 : ℤ) else 0) =
        inE1 j + outE2 j - isMid j := by
    intro j
    -- Unique index matching via `hv_inj`.
    have h_e1t : (v j ∈ ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.tail).toFinset) ↔
        ∃ h : j.1 < k, (es[j.1]'h).kind = .e1 := by
      rw [hmem_e1_tail]
      constructor
      · rintro ⟨i, hk_eq, heq⟩
        have hij : i.castSucc = j := hv_inj heq
        have hjlt : j.1 < k := by rw [← hij]; exact i.2
        refine ⟨hjlt, ?_⟩
        have : i.1 = j.1 := congrArg Fin.val hij
        simpa [this] using hk_eq
      · rintro ⟨hjlt, hk_eq⟩
        exact ⟨⟨j.1, hjlt⟩, hk_eq, rfl⟩
    have h_e1h : (v j ∈ ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.head).toFinset) ↔
        ∃ h : 0 < j.1, (es[j.1 - 1]'(by omega)).kind = .e1 := by
      rw [hmem_e1_head]
      constructor
      · rintro ⟨i, hk_eq, heq⟩
        have hij : i.succ = j := hv_inj heq
        have hjpos : 0 < j.1 := by rw [← hij]; simp
        refine ⟨hjpos, ?_⟩
        have : i.1 = j.1 - 1 := by have := congrArg Fin.val hij; simp at this; omega
        simpa [this] using hk_eq
      · rintro ⟨hjpos, hk_eq⟩
        refine ⟨⟨j.1 - 1, by omega⟩, hk_eq, ?_⟩
        congr 1; apply Fin.ext; simp; omega
    have h_e2t : (v j ∈ ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.tail).toFinset) ↔
        ∃ h : j.1 < k, (es[j.1]'h).kind = .e2 := by
      rw [hmem_e2_tail]
      constructor
      · rintro ⟨i, hk_eq, heq⟩
        have hij : i.castSucc = j := hv_inj heq
        have hjlt : j.1 < k := by rw [← hij]; exact i.2
        refine ⟨hjlt, ?_⟩
        have : i.1 = j.1 := congrArg Fin.val hij
        simpa [this] using hk_eq
      · rintro ⟨hjlt, hk_eq⟩
        exact ⟨⟨j.1, hjlt⟩, hk_eq, rfl⟩
    have h_e2h : (v j ∈ ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.head).toFinset) ↔
        ∃ h : 0 < j.1, (es[j.1 - 1]'(by omega)).kind = .e2 := by
      rw [hmem_e2_head]
      constructor
      · rintro ⟨i, hk_eq, heq⟩
        have hij : i.succ = j := hv_inj heq
        have hjpos : 0 < j.1 := by rw [← hij]; simp
        refine ⟨hjpos, ?_⟩
        have : i.1 = j.1 - 1 := by have := congrArg Fin.val hij; simp at this; omega
        simpa [this] using hk_eq
      · rintro ⟨hjpos, hk_eq⟩
        refine ⟨⟨j.1 - 1, by omega⟩, hk_eq, ?_⟩
        congr 1; apply Fin.ext; simp; omega
    -- Split into `j = 0`, `j = k`, and `0 < j < k`.
    by_cases hj0 : j.1 = 0
    · have hvj : v j = v₀ := by simp [v, hj0]
      have hv1 : v j ∈ S₁ := hvj ▸ (Finset.mem_sdiff.mp hv₀).1
      have hv2 : v j ∉ S₂ := hvj ▸ (Finset.mem_sdiff.mp hv₀).2
      have hnotB : v j ∉ B := fun h ↦ hv2 (Finset.mem_inter.mp h).2
      have hjlt : j.1 < k := by omega
      cases hk0 : (es[j.1]'hjlt).kind with
      | e1 =>
        have hnotA : v j ∉ A := by
          intro hA
          have h1 := (Finset.mem_inter.mp hA).1
          rw [augSet₁_eq] at h1
          rcases Finset.mem_union.mp h1 with hsd | hhd
          · exact (Finset.mem_sdiff.mp hsd).2 (h_e1t.mpr ⟨hjlt, hk0⟩)
          · obtain ⟨hpos, -⟩ := h_e1h.mp hhd; omega
        have hin0 : inE1 j = 0 := by dsimp only [inE1]; split_ifs <;> omega
        have hout0 : outE2 j = 0 := by dsimp only [outE2]; split_ifs <;> simp_all
        have hmid0 : isMid j = 0 := by dsimp only [isMid]; split_ifs <;> omega
        simp [hnotA, hnotB, hin0, hout0, hmid0]
      | e2 =>
        have hinA : v j ∈ A := by
          refine Finset.mem_inter.mpr ?_
          rw [augSet₁_eq, augSet₂_eq]
          refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv1, ?_⟩),
            Finset.mem_union_right _ (h_e2t.mpr ⟨hjlt, hk0⟩)⟩
          intro ht
          obtain ⟨_, hke1⟩ := h_e1t.mp ht
          rw [hk0] at hke1; cases hke1
        have hin0 : inE1 j = 0 := by dsimp only [inE1]; split_ifs <;> omega
        have hout0 : outE2 j = 1 := by dsimp only [outE2]; split_ifs; simp_all
        have hmid0 : isMid j = 0 := by dsimp only [isMid]; split_ifs <;> omega
        simp [hinA, hnotB, hin0, hout0, hmid0]
    · by_cases hjk : j.1 = k
      · have hvj : v j = walkEnd v₀ es := by
          dsimp only [v]
          rw [hjk]
          exact walkVertex_eq_end_of_le v₀ es le_rfl
        have hv2 : v j ∈ S₂ := hvj ▸ (Finset.mem_sdiff.mp hend).1
        have hv1 : v j ∉ S₁ := hvj ▸ (Finset.mem_sdiff.mp hend).2
        have hnotB : v j ∉ B := fun h ↦ hv1 (Finset.mem_inter.mp h).1
        have hjpos : 0 < j.1 := by omega
        cases hkl : (es[j.1 - 1]'(by omega)).kind with
        | e1 =>
          have hinA : v j ∈ A := by
            refine Finset.mem_inter.mpr ?_
            rw [augSet₁_eq, augSet₂_eq]
            refine ⟨Finset.mem_union_right _ (h_e1h.mpr ⟨hjpos, hkl⟩),
              Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv2, ?_⟩)⟩
            intro hh
            obtain ⟨_, hke2⟩ := h_e2h.mp hh
            rw [hkl] at hke2; cases hke2
          have hin1 : inE1 j = 1 := by dsimp only [inE1]; split_ifs; simp_all
          have hout0 : outE2 j = 0 := by dsimp only [outE2]; split_ifs <;> omega
          have hmid0 : isMid j = 0 := by dsimp only [isMid]; split_ifs <;> omega
          simp [hinA, hnotB, hin1, hout0, hmid0]
        | e2 =>
          have hnotA : v j ∉ A := by
            intro hA
            have h2 := (Finset.mem_inter.mp hA).2
            rw [augSet₂_eq] at h2
            rcases Finset.mem_union.mp h2 with hsd | htl
            · exact (Finset.mem_sdiff.mp hsd).2 (h_e2h.mpr ⟨hjpos, hkl⟩)
            · obtain ⟨hlt, _⟩ := h_e2t.mp htl; omega
          have hin0 : inE1 j = 0 := by dsimp only [inE1]; split_ifs <;> simp_all
          have hout0 : outE2 j = 0 := by dsimp only [outE2]; split_ifs <;> omega
          have hmid0 : isMid j = 0 := by dsimp only [isMid]; split_ifs <;> omega
          simp [hnotA, hnotB, hin0, hout0, hmid0]
      · -- Internal vertex `0 < j.1 < k`!
        have hjpos : 0 < j.1 := by omega
        have hjlt : j.1 < k := by omega
        have he_prev := hvalid.all_edges (es[j.1 - 1]'(by omega)) (List.getElem_mem _)
        have he_next := hvalid.all_edges (es[j.1]'hjlt) (List.getElem_mem _)
        have hhead_eq : (es[j.1 - 1]'(by omega)).head = v j := by
          simpa [v, show j.1 - 1 + 1 = j.1 by omega] using
            (walkVertex_succ v₀ es (i := j.1 - 1) (by omega)).symm
        have htail_eq : (es[j.1]'hjlt).tail = v j := hvalid.tail_eq_walkVertex hjlt
        rcases hint j.1 hjpos hjlt with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
        · -- `v j ∈ S₁ ∩ S₂`: incoming edge MUST be `.e2`, outgoing edge MUST be `.e1`.
          change v j ∈ S₁ at hv1
          change v j ∈ S₂ at hv2
          have hkin : (es[j.1 - 1]'(by omega)).kind = .e2 := by
            cases hk : (es[j.1 - 1]'(by omega)).kind with
            | e1 =>
              exact absurd hv1 (hhead_eq ▸ (Finset.mem_sdiff.mp (edge_e1_mem he_prev hk).2.1).2)
            | e2 => rfl
          have hkout : (es[j.1]'hjlt).kind = .e1 := by
            cases hk : (es[j.1]'hjlt).kind with
            | e1 => rfl
            | e2 =>
              exact absurd hv2 (htail_eq ▸ (Finset.mem_sdiff.mp (edge_e2_mem he_next hk).1).2)
          have hinB : v j ∈ B := Finset.mem_inter.mpr ⟨hv1, hv2⟩
          have hnotA : v j ∉ A := by
            intro hA
            have h1 := (Finset.mem_inter.mp hA).1
            rw [augSet₁_eq] at h1
            rcases Finset.mem_union.mp h1 with hsd | hhd
            · exact (Finset.mem_sdiff.mp hsd).2 (h_e1t.mpr ⟨hjlt, hkout⟩)
            · obtain ⟨_, hke1⟩ := h_e1h.mp hhd; rw [hkin] at hke1; cases hke1
          have hin0 : inE1 j = 0 := by dsimp only [inE1]; split_ifs <;> simp_all
          have hout0 : outE2 j = 0 := by dsimp only [outE2]; split_ifs <;> simp_all
          have hmid1 : isMid j = 1 := by dsimp only [isMid]; split_ifs <;> omega
          simp [hnotA, hinB, hin0, hout0, hmid1]
        · -- `v j ∉ S₁ ∪ S₂`: incoming edge MUST be `.e1`, outgoing edge MUST be `.e2`.
          change v j ∉ S₁ at hv1
          change v j ∉ S₂ at hv2
          have hkin : (es[j.1 - 1]'(by omega)).kind = .e1 := by
            cases hk : (es[j.1 - 1]'(by omega)).kind with
            | e1 => rfl
            | e2 => exact absurd (hhead_eq ▸ (edge_e2_mem he_prev hk).2.1) hv2
          have hkout : (es[j.1]'hjlt).kind = .e2 := by
            cases hk : (es[j.1]'hjlt).kind with
            | e1 => exact absurd (htail_eq ▸ (edge_e1_mem he_next hk).1) hv1
            | e2 => rfl
          have hnotB : v j ∉ B := fun h ↦ hv1 (Finset.mem_inter.mp h).1
          have hinA : v j ∈ A := by
            refine Finset.mem_inter.mpr ?_
            rw [augSet₁_eq, augSet₂_eq]
            exact ⟨Finset.mem_union_right _ (h_e1h.mpr ⟨hjpos, hkin⟩),
              Finset.mem_union_right _ (h_e2t.mpr ⟨hjlt, hkout⟩)⟩
          have hin1 : inE1 j = 1 := by dsimp only [inE1]; split_ifs; simp_all
          have hout1 : outE2 j = 1 := by dsimp only [outE2]; split_ifs; simp_all
          have hmid1 : isMid j = 1 := by dsimp only [isMid]; split_ifs <;> omega
          simp [hinA, hnotB, hin1, hout1, hmid1]
  -- Sum `hpt` over `Fin (k + 1)`!
  have hsum_in : ∑ j : Fin (k + 1), inE1 j =
      ∑ i : Fin k, if (es[i.1]'i.2).kind = .e1 then (1 : ℤ) else 0 := by
    rw [Fin.sum_univ_succ]
    simp [inE1]
  have hsum_out : ∑ j : Fin (k + 1), outE2 j =
      ∑ i : Fin k, if (es[i.1]'i.2).kind = .e2 then (1 : ℤ) else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [outE2]
  have hsum_in_out : ∑ j : Fin (k + 1), (inE1 j + outE2 j) = (k : ℤ) := by
    rw [Finset.sum_add_distrib, hsum_in, hsum_out, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin k,
        (if (es[i.1]'i.2).kind = .e1 then (1 : ℤ) else 0) +
          (if (es[i.1]'i.2).kind = .e2 then (1 : ℤ) else 0) = 1 := by
      intro i; cases (es[i.1]'i.2).kind <;> simp
    simp [h1]
  have hsum_mid : ∑ j : Fin (k + 1), isMid j = (k : ℤ) - 1 := by
    rw [Fin.sum_univ_succ]
    simp only [isMid, Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ 0 < i.succ.1 ∧ i.succ.1 < k).card =
        k - 1 := by
      have heq : (Finset.univ.filter fun i : Fin k ↦ 0 < i.succ.1 ∧ i.succ.1 < k) =
          Finset.univ.erase ⟨k - 1, by omega⟩ := by
        ext ⟨m, hm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
          Fin.mk.injEq, Fin.val_succ]
        omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsum_k : ∑ i : Fin k, (if 0 < i.succ.1 ∧ i.succ.1 < k then (1 : ℤ) else 0) =
        (k : ℤ) - 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
      omega
    exact hsum_k
  have hdiff_Z : ((A ∩ Pset).card : ℤ) - ((B ∩ Pset).card : ℤ) = 1 := by
    rw [hsum_A, hsum_B]
    have hcast : ∀ (P : Fin (k + 1) → Prop) [DecidablePred P],
        ((∑ j : Fin (k + 1), if P j then (1 : ℕ) else 0 : ℕ) : ℤ) =
          ∑ j : Fin (k + 1), if P j then (1 : ℤ) else 0 := by
      intro P _
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hcast, hcast, ← Finset.sum_sub_distrib]
    calc ∑ j : Fin (k + 1), ((if v j ∈ A then (1 : ℤ) else 0) - (if v j ∈ B then 1 else 0))
        = ∑ j : Fin (k + 1), (inE1 j + outE2 j - isMid j) :=
          Finset.sum_congr rfl fun j _ ↦ hpt j
      _ = ∑ j : Fin (k + 1), (inE1 j + outE2 j) - ∑ j : Fin (k + 1), isMid j :=
          Finset.sum_sub_distrib _ _
      _ = (k : ℤ) - ((k : ℤ) - 1) := by rw [hsum_in_out, hsum_mid]
      _ = 1 := by ring
  have hout_card : (A \ Pset).card = (B \ Pset).card := congrArg Finset.card hout
  omega

end IntersectionIncrease

/-! ### Claims 2 & 3 and Lemma 3.3: Basis preservation and dual maximality -/

section KeepBasisAndMaximum

variable {α β : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem walkEnd_take_eq_walkVertex (v₀ : α) (es : List (ExchEdge α)) (i : ℕ) :
    walkEnd v₀ (es.take i) = walkVertex v₀ es i := by
  induction i with
  | zero => simp
  | succ m _ =>
    by_cases hm : m < es.length
    · rw [List.take_succ_eq_append_getElem hm, IsValidWalk.walkEnd_append, walkEnd_cons,
        walkEnd_nil, walkVertex_succ v₀ es hm]
    · have hle : es.length ≤ m + 1 := by omega
      rw [List.take_of_length_le hle, walkVertex_eq_end_of_le v₀ es hle]

private theorem add_eq_of_tight₁ [AddCommGroup β] {du dv wu wv : β}
    (h : du + (wu - wv) = dv) : wu + du = wv + dv := by
  rw [← h]; abel

private theorem add_le_of_tri₁ [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {du dv wu wv : β} (h : dv ≤ du + (wu - wv)) : wv + dv ≤ wu + du := by
  calc wv + dv ≤ wv + (du + (wu - wv)) := add_le_add_right h wv
    _ = wu + du := by abel

private theorem tight₁_of_add_eq [AddCommGroup β] {du dv wu wv : β}
    (h : wu + du = wv + dv) : du + (wu - wv) = dv := by
  calc du + (wu - wv) = (wu + du) - wv := by abel
    _ = (wv + dv) - wv := by rw [h]
    _ = dv := by abel

private theorem sub_eq_of_tight₂ [AddCommGroup β] {du dv wu wv : β}
    (h : du + (wv - wu) = dv) : wv - dv = wu - du := by
  rw [← h]; abel

private theorem sub_le_of_tri₂ [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {du dv wu wv : β} (h : dv ≤ du + (wv - wu)) : wu - du ≤ wv - dv := by
  calc wu - du = (wu - dv - du) + dv := by abel
    _ ≤ (wu - dv - du) + (du + (wv - wu)) := add_le_add_right h (wu - dv - du)
    _ = wv - dv := by abel

private theorem tight₂_of_sub_eq [AddCommGroup β] {du dv wu wv : β}
    (h : wv - dv = wu - du) : du + (wv - wu) = dv := by
  calc du + (wv - wu) = wv - (wu - du) := by abel
    _ = wv - (wv - dv) := by rw [← h]
    _ = dv := by abel

private theorem lex_fst_le [LinearOrder β] {x y : β ×ₗ ℕ} (h : x ≤ y) :
    (ofLex x).1 ≤ (ofLex y).1 := by
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private theorem lex_snd_le [LinearOrder β] {x y : β ×ₗ ℕ} (h : x ≤ y)
    (hge : (ofLex y).1 ≤ (ofLex x).1) : (ofLex x).2 ≤ (ofLex y).2 := by
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨_, hle⟩
  · exact absurd hlt (not_lt_of_ge hge)
  · exact hle

/-- Helper: splicing a single edge `e*` from vertex `i` to vertex `j` (`i + 1 < j`) into a walk
`(v₀, es)` gives a valid `st`-path with strictly fewer edges and weight
`walkWeight es - (d v_j - d v_i) + exchEdgeWeight e*`. -/
private theorem splice_contradiction
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es)
    {i j : ℕ} (hi : i < es.length) (hj : j ≤ es.length) (hlt : i + 1 < j)
    {e : ExchEdge α} (he : IsExchEdge M₁ M₂ V S₁ S₂ e)
    (htail : e.tail = walkVertex v₀ es i) (hhead : e.head = walkVertex v₀ es j)
    (htight : d e.tail + exchEdgeWeight w₁ w₂ e = d e.head) :
    False := by
  obtain ⟨hst, hmin⟩ := isShortestSTPath_iff.mp hshort
  obtain ⟨hv₀, hvalid, hend⟩ := isSTPath_iff.mp hst
  let es' : List (ExchEdge α) := es.take i ++ e :: es.drop j
  have hvalid' : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es' := by
    refine (hvalid.take i).append ?_
    rw [walkEnd_take_eq_walkVertex]
    refine isValidWalk_cons_iff.mpr ⟨hvalid.walkVertex_mem i, htail, he, ?_⟩
    rw [hhead]
    exact hvalid.drop j
  have hend' : walkEnd v₀ es' = walkEnd v₀ es := by
    rw [IsValidWalk.walkEnd_append, walkEnd_cons, hhead, IsValidWalk.walkEnd_drop]
  have hst' : IsSTPath M₁ M₂ V S₁ S₂ v₀ es' :=
    isSTPath_iff.mpr ⟨hv₀, hvalid', hend'.symm ▸ hend⟩
  have hw_take_i : walkWeight w₁ w₂ (es.take i) = d (walkVertex v₀ es i) :=
    (hd.eq_walkWeight_take hshort i).symm
  have hw_take_j : walkWeight w₁ w₂ (es.take j) = d (walkVertex v₀ es j) :=
    (hd.eq_walkWeight_take hshort j).symm
  have hw_es : walkWeight w₁ w₂ es =
      walkWeight w₁ w₂ (es.take j) + walkWeight w₁ w₂ (es.drop j) := by
    rw [← walkWeight_append, List.take_append_drop]
  have hw_es' : walkWeight w₁ w₂ es' = walkWeight w₁ w₂ es := by
    simp only [es', walkWeight_append, walkWeight_cons]
    rw [hw_take_i, ← htail, ← add_assoc, htight, hhead, ← hw_take_j, ← hw_es]
  have hlen' : es'.length < es.length := by
    simp only [es', List.length_append, List.length_cons, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_of_lt hi)]
    omega
  have hle := hmin v₀ es' hst'
  have hlt_key : walkLexKey w₁ w₂ es' < walkLexKey w₁ w₂ es := by
    rw [walkLexKey_eq, walkLexKey_eq, hw_es']
    exact Prod.Lex.right _ hlen'
  exact not_lt_of_ge hle hlt_key

/-- Helper: sorting a list of pairs by a linear-order key `key : γ → κ` yields a sorted
permutation (preserving membership and `Nodup`). -/
private theorem sort_by_key {γ κ : Type*} [LinearOrder κ] (key : γ → κ) (l : List γ) :
    ∃ l' : List γ, l'.Perm l ∧ l'.Pairwise (fun x y ↦ key x ≤ key y) := by
  let r : γ → γ → Bool := fun x y ↦ decide (key x ≤ key y)
  refine ⟨l.mergeSort r, List.mergeSort_perm l r, ?_⟩
  have hpw := List.pairwise_mergeSort (le := r) (l := l)
    (fun a b c hab hbc ↦ by
      simp only [r, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b ↦ by
      simp only [r, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (key a) (key b))
  exact hpw.imp fun h ↦ by simpa [r] using h

private theorem nodup_zipIdx_filter {γ : Type*} (l : List γ) (p : γ × ℕ → Bool) :
    (l.zipIdx.filter p).Nodup := by
  refine (List.Nodup.filter p ?_)
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hi' : i < l.length := by simpa using hi
  have hj' : j < l.length := by simpa using hj
  have h2 := congrArg Prod.snd heq
  simp only [List.getElem_zipIdx, Nat.zero_add] at h2
  exact Fin.ext h2

/-- **Claims 2 & 3 (`claim:keep_independence` & `claim:keep_maximum`, `main.tex:1134-1207`) for
`M₁`**: `\hat{S}_1` is a `\hat{w}^ε_1`-maximum basis of `M₁`. -/
theorem claim_keep_basis_and_maximum₁
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hV₁ : M₁.E = (V : Set α))
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁)
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    IsMaxWeightBasis M₁ (shiftWeight₁ w₁ d) (augSet₁ S₁ es) := by
  have hvalid := (isSTPath_iff.mp (isShortestSTPath_iff.mp hshort).1).2.1
  have hdtri := (isValidDistPotential_iff.mp hd).2.1
  -- Collect `E₁` edges paired with their index in `es`.
  let P₁_raw : List (ExchEdge α × ℕ) :=
    es.zipIdx.filter fun p ↦ p.1.kind == .e1
  -- Sort by `(shiftWeight₁ w₁ d e.tail, idx)` in `Lex (β × ℕ)`.
  let key₁ : ExchEdge α × ℕ → β ×ₗ ℕ := fun p ↦ toLex (shiftWeight₁ w₁ d p.1.tail, p.2)
  obtain ⟨P₁, hP₁_perm, hP₁_sorted⟩ := sort_by_key key₁ P₁_raw
  have hP₁_mem : ∀ x, x ∈ P₁ ↔ x ∈ P₁_raw := fun _ ↦ hP₁_perm.mem_iff
  have hP₁_nodup : P₁.Nodup := hP₁_perm.nodup_iff.mpr (nodup_zipIdx_filter es _)
  let p := P₁.length
  let a : Fin p → α := fun i ↦ (P₁[i.1]'i.2).1.head
  let b : Fin p → α := fun i ↦ (P₁[i.1]'i.2).1.tail
  -- Every entry `(e, idx) ∈ P₁` came from `es[idx]` with `e.kind = .e1`.
  have hP₁_spec : ∀ i : Fin p,
      ∃ hidx : (P₁[i.1]'i.2).2 < es.length,
        es[(P₁[i.1]'i.2).2]'hidx = (P₁[i.1]'i.2).1 ∧ (P₁[i.1]'i.2).1.kind = .e1 := by
    intro i
    have hm := (hP₁_mem (P₁[i.1]'i.2)).mp (List.getElem_mem i.2)
    simp only [P₁_raw, List.mem_filter, beq_iff_eq] at hm
    obtain ⟨hzip, hk⟩ := hm
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    have hidx : (P₁[i.1]'i.2).2 < es.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hzip
      simp at hzip
    simp only [List.getElem?_eq_getElem hidx, Option.some.injEq] at hzip
    exact ⟨hidx, hzip, hk⟩
  have hb_mem : ∀ i, b i ∈ S₁ := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
    have hedge := hvalid.all_edges (es[(P₁[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (edge_e1_mem hedge hk).1
  have ha_not : ∀ i, a i ∉ S₁ := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
    have hedge := hvalid.all_edges (es[(P₁[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (Finset.mem_sdiff.mp (edge_e1_mem hedge hk).2.1).2
  have ha_memV : ∀ i, a i ∈ V := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
    have hedge := hvalid.all_edges (es[(P₁[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (Finset.mem_sdiff.mp (edge_e1_mem hedge hk).2.1).1
  have hdiag : ∀ i, M₁.Indep ((insert (a i) (S₁.erase (b i)) : Finset α) : Set α) := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
    have hedge := hvalid.all_edges (es[(P₁[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (edge_e1_mem hedge hk).2.2
  have htight : ∀ i, shiftWeight₁ w₁ d (b i) = shiftWeight₁ w₁ d (a i) := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
    have ht := hd.edge_tight_of_shortestSTPath hshort hidx
    rw [heq] at ht
    have hwe : exchEdgeWeight w₁ w₂ (P₁[i.1]'i.2).1 = w₁ (b i) - w₁ (a i) := by
      cases he : (P₁[i.1]'i.2).1; simp_all [a, b]
    rw [hwe] at ht
    simp only [shiftWeight₁_apply]
    exact add_eq_of_tight₁ ht
  -- Key no-forward-chord property: for `j < i`, `(S₁ \ {b j}) ∪ {a i} ∉ I₁`!
  have hno : ∀ j i : Fin p, j < i →
      ¬ M₁.Indep ((insert (a i) (S₁.erase (b j)) : Finset α) : Set α) := by
    intro j i hji hind
    obtain ⟨hidx_j, heq_j, hk_j⟩ := hP₁_spec j
    obtain ⟨hidx_i, heq_i, hk_i⟩ := hP₁_spec i
    have he_new : IsExchEdge M₁ M₂ V S₁ S₂ ⟨b j, a i, .e1⟩ :=
      isExchEdge_e1_iff.mpr ⟨hb_mem j, Finset.mem_sdiff.mpr ⟨ha_memV i, ha_not i⟩, hind⟩
    have htri := hdtri ⟨b j, a i, .e1⟩ he_new
    simp only [exchEdgeWeight_e1] at htri
    have hge : shiftWeight₁ w₁ d (b i) ≤ shiftWeight₁ w₁ d (b j) := by
      rw [htight i]; simp only [shiftWeight₁_apply]; exact add_le_of_tri₁ htri
    have hlex : key₁ (P₁[j.1]'j.2) ≤ key₁ (P₁[i.1]'i.2) :=
      List.pairwise_iff_getElem.mp hP₁_sorted j.1 i.1 j.2 i.2 hji
    have hle_val : shiftWeight₁ w₁ d (b j) ≤ shiftWeight₁ w₁ d (b i) := lex_fst_le hlex
    have hEq : shiftWeight₁ w₁ d (b j) = shiftWeight₁ w₁ d (b i) := le_antisymm hle_val hge
    have hidx_le : (P₁[j.1]'j.2).2 ≤ (P₁[i.1]'i.2).2 :=
      lex_snd_le (x := key₁ (P₁[j.1]'j.2)) (y := key₁ (P₁[i.1]'i.2)) hlex hge
    have hidx_ne : (P₁[j.1]'j.2).2 ≠ (P₁[i.1]'i.2).2 := by
      intro heq_idx
      have hpair : P₁[j.1]'j.2 = P₁[i.1]'i.2 :=
        Prod.ext (by rw [← heq_j, ← heq_i]; simp [heq_idx]) heq_idx
      have hji_eq : j.1 = i.1 := hP₁_nodup.getElem_inj_iff.mp hpair
      exact absurd (Fin.ext hji_eq) (ne_of_lt hji)
    have hidx_lt : (P₁[j.1]'j.2).2 < (P₁[i.1]'i.2).2 := lt_of_le_of_ne hidx_le hidx_ne
    have htail_eq : (⟨b j, a i, .e1⟩ : ExchEdge α).tail = walkVertex v₀ es (P₁[j.1]'j.2).2 := by
      dsimp only [b]; rw [← heq_j]; exact hvalid.tail_eq_walkVertex hidx_j
    have hhead_eq : (⟨b j, a i, .e1⟩ : ExchEdge α).head =
        walkVertex v₀ es ((P₁[i.1]'i.2).2 + 1) := by
      dsimp only [a]; rw [← heq_i]; exact (walkVertex_succ v₀ es hidx_i).symm
    have htight_new : d (b j) + exchEdgeWeight w₁ w₂ ⟨b j, a i, .e1⟩ = d (a i) := by
      have hti : shiftWeight₁ w₁ d (b j) = shiftWeight₁ w₁ d (a i) := hEq.trans (htight i)
      simp only [exchEdgeWeight_e1, shiftWeight₁_apply] at hti ⊢
      exact tight₁_of_add_eq hti
    exact splice_contradiction hd hshort hidx_j (Nat.succ_le_of_lt hidx_i) (by omega)
      he_new htail_eq hhead_eq htight_new
  -- Show `augSet₁ S₁ es = (S₁ \ image b) ∪ image a`.
  have haug_eq : augSet₁ S₁ es = (S₁ \ Finset.univ.image b) ∪ Finset.univ.image a := by
    have htail_eq : ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.tail).toFinset =
        Finset.univ.image b := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨he_mem, hk⟩, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hmem_raw : (es[idx]'hidx, idx) ∈ P₁_raw := by
          simp only [P₁_raw, List.mem_filter, beq_iff_eq]
          refine ⟨?_, hk⟩
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hidx]
        have hmem_P₁ : (es[idx]'hidx, idx) ∈ P₁ := (hP₁_mem _).mpr hmem_raw
        obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp hmem_P₁
        exact ⟨⟨i, hi⟩, by simp [b, heqi]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
        exact ⟨(P₁[i.1]'i.2).1, ⟨heq ▸ List.getElem_mem hidx, hk⟩, rfl⟩
    have hhead_eq : ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.head).toFinset =
        Finset.univ.image a := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨he_mem, hk⟩, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hmem_raw : (es[idx]'hidx, idx) ∈ P₁_raw := by
          simp only [P₁_raw, List.mem_filter, beq_iff_eq]
          refine ⟨?_, hk⟩
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hidx]
        have hmem_P₁ : (es[idx]'hidx, idx) ∈ P₁ := (hP₁_mem _).mpr hmem_raw
        obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp hmem_P₁
        exact ⟨⟨i, hi⟩, by simp [a, heqi]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨hidx, heq, hk⟩ := hP₁_spec i
        exact ⟨(P₁[i.1]'i.2).1, ⟨heq ▸ List.getElem_mem hidx, hk⟩, rfl⟩
    simp only [augSet₁_eq, htail_eq, hhead_eq]
  -- Now `lemma_can_augment` gives independence and cardinality, hence `M₁.IsBase (augSet₁ S₁ es)`!
  obtain ⟨ha_inj, hb_inj⟩ := chordless_injective hdiag hno
  have hind : M₁.Indep ((augSet₁ S₁ es : Finset α) : Set α) := by
    rw [haug_eq]
    exact lemma_can_augment hS₁.indep ha_not hb_mem hdiag hno
  have hcard : (augSet₁ S₁ es).card = S₁.card := by
    rw [haug_eq]
    exact card_chordless_aug ha_not hb_mem ha_inj hb_inj
  have hbase : M₁.IsBase ((augSet₁ S₁ es : Finset α) : Set α) := by
    refine hind.isBase_of_eRk_ge (augSet₁ S₁ es).finite_toSet ?_
    rw [hind.eRk_eq_encard, ← hS₁.isBase.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard, hcard]
  -- Now `isMaxWeightBasis_iff_forall_exchange` + `lemma_new_edges` gives `IsMaxWeightBasis`!
  rw [isMaxWeightBasis_iff_forall_exchange hbase]
  intro x hx y hy hex
  have hyV : y ∈ V := by
    have hyE : y ∈ M₁.E := hex.subset_ground (by simp)
    rwa [hV₁, Finset.mem_coe] at hyE
  by_cases hcase : y ∉ S₁ ∧ M₁.Indep ((insert y (S₁.erase x) : Finset α) : Set α)
  · have hxS₁ : x ∈ S₁ := by
      by_contra hnot
      rw [Finset.erase_eq_of_notMem hnot] at hcase
      have heq := hS₁.isBase.eq_of_subset_indep hcase.2
        (Finset.coe_subset.mpr (Finset.subset_insert y S₁))
      exact hcase.1 (Finset.mem_coe.mp (heq ▸ Finset.mem_coe.mpr (Finset.mem_insert_self y S₁)))
    have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨x, y, .e1⟩ :=
      isExchEdge_e1_iff.mpr ⟨hxS₁, Finset.mem_sdiff.mpr ⟨hyV, hcase.1⟩, hcase.2⟩
    have htri := hdtri ⟨x, y, .e1⟩ hedge
    simp only [exchEdgeWeight_e1, shiftWeight₁_apply] at htri ⊢
    exact add_le_of_tri₁ htri
  · have hor : y ∈ S₁ ∨ ¬ M₁.Indep ((insert y (S₁.erase x) : Finset α) : Set α) := by
      by_cases hyS₁ : y ∈ S₁
      · exact .inl hyS₁
      · exact .inr fun hi ↦ hcase ⟨hyS₁, hi⟩
    rw [haug_eq] at hx hy hex
    obtain ⟨ℓ, k, hℓk, hxk, hℓy⟩ :=
      lemma_new_edges hS₁.indep ha_not hb_mem hdiag hno hx hy hex hor
    have h1 : shiftWeight₁ w₁ d (a k) ≤ shiftWeight₁ w₁ d x := by
      rcases hxk with rfl | ⟨hxS₁, hind_xk⟩
      · exact le_rfl
      · have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨x, a k, .e1⟩ :=
          isExchEdge_e1_iff.mpr ⟨hxS₁, Finset.mem_sdiff.mpr ⟨ha_memV k, ha_not k⟩, hind_xk⟩
        have htri := hdtri ⟨x, a k, .e1⟩ hedge
        simp only [exchEdgeWeight_e1, shiftWeight₁_apply] at htri ⊢
        exact add_le_of_tri₁ htri
    have h2 : shiftWeight₁ w₁ d (b ℓ) ≤ shiftWeight₁ w₁ d (a k) := by
      rw [← htight k]
      rcases eq_or_lt_of_le hℓk with rfl | hlt
      · exact le_rfl
      · exact lex_fst_le (List.pairwise_iff_getElem.mp hP₁_sorted ℓ.1 k.1 ℓ.2 k.2 hlt)
    have h3 : shiftWeight₁ w₁ d y ≤ shiftWeight₁ w₁ d (b ℓ) := by
      rcases hℓy with rfl | ⟨hyS₁, hind_ℓy⟩
      · exact le_rfl
      · have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨b ℓ, y, .e1⟩ :=
          isExchEdge_e1_iff.mpr ⟨hb_mem ℓ, Finset.mem_sdiff.mpr ⟨hyV, hyS₁⟩, hind_ℓy⟩
        have htri := hdtri ⟨b ℓ, y, .e1⟩ hedge
        simp only [exchEdgeWeight_e1, shiftWeight₁_apply] at htri ⊢
        exact add_le_of_tri₁ htri
    exact (h3.trans h2).trans h1

/-- **Claims 2 & 3 (`claim:keep_independence` & `claim:keep_maximum`, `main.tex:1134-1207`) for
`M₂`**: `\hat{S}_2` is a `\hat{w}^ε_2`-maximum basis of `M₂`. -/
theorem claim_keep_basis_and_maximum₂
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hV₂ : M₂.E = (V : Set α))
    (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    IsMaxWeightBasis M₂ (shiftWeight₂ w₂ d) (augSet₂ S₂ es) := by
  have hvalid := (isSTPath_iff.mp (isShortestSTPath_iff.mp hshort).1).2.1
  have hdtri := (isValidDistPotential_iff.mp hd).2.1
  let P₂_raw : List (ExchEdge α × ℕ) :=
    es.zipIdx.filter fun p ↦ p.1.kind == .e2
  -- Sort by `(shiftWeight₂ w₂ d e.head, es.length - idx)` (reverse `P`-order on ties so that
  -- `j < i` with equal potential means `idx(i) < idx(j)` and `(a i, b j)` jumps forward!).
  let key₂ : ExchEdge α × ℕ → β ×ₗ ℕ := fun p ↦ toLex (shiftWeight₂ w₂ d p.1.head, es.length - p.2)
  obtain ⟨P₂, hP₂_perm, hP₂_sorted⟩ := sort_by_key key₂ P₂_raw
  have hP₂_mem : ∀ x, x ∈ P₂ ↔ x ∈ P₂_raw := fun _ ↦ hP₂_perm.mem_iff
  have hP₂_nodup : P₂.Nodup := hP₂_perm.nodup_iff.mpr (nodup_zipIdx_filter es _)
  let p := P₂.length
  let a : Fin p → α := fun i ↦ (P₂[i.1]'i.2).1.tail
  let b : Fin p → α := fun i ↦ (P₂[i.1]'i.2).1.head
  have hP₂_spec : ∀ i : Fin p,
      ∃ hidx : (P₂[i.1]'i.2).2 < es.length,
        es[(P₂[i.1]'i.2).2]'hidx = (P₂[i.1]'i.2).1 ∧ (P₂[i.1]'i.2).1.kind = .e2 := by
    intro i
    have hm := (hP₂_mem (P₂[i.1]'i.2)).mp (List.getElem_mem i.2)
    simp only [P₂_raw, List.mem_filter, beq_iff_eq] at hm
    obtain ⟨hzip, hk⟩ := hm
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    have hidx : (P₂[i.1]'i.2).2 < es.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hzip
      simp at hzip
    simp only [List.getElem?_eq_getElem hidx, Option.some.injEq] at hzip
    exact ⟨hidx, hzip, hk⟩
  have hb_mem : ∀ i, b i ∈ S₂ := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
    have hedge := hvalid.all_edges (es[(P₂[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (edge_e2_mem hedge hk).2.1
  have ha_not : ∀ i, a i ∉ S₂ := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
    have hedge := hvalid.all_edges (es[(P₂[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (Finset.mem_sdiff.mp (edge_e2_mem hedge hk).1).2
  have ha_memV : ∀ i, a i ∈ V := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
    have hedge := hvalid.all_edges (es[(P₂[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (Finset.mem_sdiff.mp (edge_e2_mem hedge hk).1).1
  have hdiag : ∀ i, M₂.Indep ((insert (a i) (S₂.erase (b i)) : Finset α) : Set α) := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
    have hedge := hvalid.all_edges (es[(P₂[i.1]'i.2).2]'hidx) (List.getElem_mem hidx)
    rw [heq] at hedge
    exact (edge_e2_mem hedge hk).2.2
  have htight : ∀ i, shiftWeight₂ w₂ d (b i) = shiftWeight₂ w₂ d (a i) := fun i ↦ by
    obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
    have ht := hd.edge_tight_of_shortestSTPath hshort hidx
    rw [heq] at ht
    have hwe : exchEdgeWeight w₁ w₂ (P₂[i.1]'i.2).1 = w₂ (b i) - w₂ (a i) := by
      cases he : (P₂[i.1]'i.2).1; simp_all [a, b]
    rw [hwe] at ht
    simp only [shiftWeight₂_apply]
    exact sub_eq_of_tight₂ ht
  have hno : ∀ j i : Fin p, j < i →
      ¬ M₂.Indep ((insert (a i) (S₂.erase (b j)) : Finset α) : Set α) := by
    intro j i hji hind
    obtain ⟨hidx_j, heq_j, hk_j⟩ := hP₂_spec j
    obtain ⟨hidx_i, heq_i, hk_i⟩ := hP₂_spec i
    have he_new : IsExchEdge M₁ M₂ V S₁ S₂ ⟨a i, b j, .e2⟩ :=
      isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_memV i, ha_not i⟩, hb_mem j, hind⟩
    have htri := hdtri ⟨a i, b j, .e2⟩ he_new
    simp only [exchEdgeWeight_e2] at htri
    have hge : shiftWeight₂ w₂ d (b i) ≤ shiftWeight₂ w₂ d (b j) := by
      rw [htight i]; simp only [shiftWeight₂_apply]; exact sub_le_of_tri₂ htri
    have hlex : key₂ (P₂[j.1]'j.2) ≤ key₂ (P₂[i.1]'i.2) :=
      List.pairwise_iff_getElem.mp hP₂_sorted j.1 i.1 j.2 i.2 hji
    have hle_val : shiftWeight₂ w₂ d (b j) ≤ shiftWeight₂ w₂ d (b i) := lex_fst_le hlex
    have hEq : shiftWeight₂ w₂ d (b j) = shiftWeight₂ w₂ d (b i) := le_antisymm hle_val hge
    have hrev_le : es.length - (P₂[j.1]'j.2).2 ≤ es.length - (P₂[i.1]'i.2).2 :=
      lex_snd_le (x := key₂ (P₂[j.1]'j.2)) (y := key₂ (P₂[i.1]'i.2)) hlex hge
    have hidx_ne : (P₂[j.1]'j.2).2 ≠ (P₂[i.1]'i.2).2 := by
      intro heq_idx
      have hpair : P₂[j.1]'j.2 = P₂[i.1]'i.2 :=
        Prod.ext (by rw [← heq_j, ← heq_i]; simp [heq_idx]) heq_idx
      have hji_eq : j.1 = i.1 := hP₂_nodup.getElem_inj_iff.mp hpair
      exact absurd (Fin.ext hji_eq) (ne_of_lt hji)
    have hidx_lt : (P₂[i.1]'i.2).2 < (P₂[j.1]'j.2).2 := by omega
    have htail_eq : (⟨a i, b j, .e2⟩ : ExchEdge α).tail = walkVertex v₀ es (P₂[i.1]'i.2).2 := by
      dsimp only [a]; rw [← heq_i]; exact hvalid.tail_eq_walkVertex hidx_i
    have hhead_eq : (⟨a i, b j, .e2⟩ : ExchEdge α).head =
        walkVertex v₀ es ((P₂[j.1]'j.2).2 + 1) := by
      dsimp only [b]; rw [← heq_j]; exact (walkVertex_succ v₀ es hidx_j).symm
    have htight_new : d (a i) + exchEdgeWeight w₁ w₂ ⟨a i, b j, .e2⟩ = d (b j) := by
      have hti : shiftWeight₂ w₂ d (b j) = shiftWeight₂ w₂ d (a i) := hEq.trans (htight i)
      simp only [exchEdgeWeight_e2, shiftWeight₂_apply] at hti ⊢
      exact tight₂_of_sub_eq hti
    exact splice_contradiction hd hshort hidx_i (Nat.succ_le_of_lt hidx_j) (by omega)
      he_new htail_eq hhead_eq htight_new
  have haug_eq : augSet₂ S₂ es = (S₂ \ Finset.univ.image b) ∪ Finset.univ.image a := by
    have hhead_eq : ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.head).toFinset =
        Finset.univ.image b := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨he_mem, hk⟩, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hmem_raw : (es[idx]'hidx, idx) ∈ P₂_raw := by
          simp only [P₂_raw, List.mem_filter, beq_iff_eq]
          refine ⟨?_, hk⟩
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hidx]
        have hmem_P₂ : (es[idx]'hidx, idx) ∈ P₂ := (hP₂_mem _).mpr hmem_raw
        obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp hmem_P₂
        exact ⟨⟨i, hi⟩, by simp [b, heqi]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
        exact ⟨(P₂[i.1]'i.2).1, ⟨heq ▸ List.getElem_mem hidx, hk⟩, rfl⟩
    have htail_eq : ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.tail).toFinset =
        Finset.univ.image a := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨he_mem, hk⟩, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_mem
        have hmem_raw : (es[idx]'hidx, idx) ∈ P₂_raw := by
          simp only [P₂_raw, List.mem_filter, beq_iff_eq]
          refine ⟨?_, hk⟩
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hidx]
        have hmem_P₂ : (es[idx]'hidx, idx) ∈ P₂ := (hP₂_mem _).mpr hmem_raw
        obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp hmem_P₂
        exact ⟨⟨i, hi⟩, by simp [a, heqi]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨hidx, heq, hk⟩ := hP₂_spec i
        exact ⟨(P₂[i.1]'i.2).1, ⟨heq ▸ List.getElem_mem hidx, hk⟩, rfl⟩
    simp only [augSet₂_eq, hhead_eq, htail_eq]
  obtain ⟨ha_inj, hb_inj⟩ := chordless_injective hdiag hno
  have hind : M₂.Indep ((augSet₂ S₂ es : Finset α) : Set α) := by
    rw [haug_eq]
    exact lemma_can_augment hS₂.indep ha_not hb_mem hdiag hno
  have hcard : (augSet₂ S₂ es).card = S₂.card := by
    rw [haug_eq]
    exact card_chordless_aug ha_not hb_mem ha_inj hb_inj
  have hbase : M₂.IsBase ((augSet₂ S₂ es : Finset α) : Set α) := by
    refine hind.isBase_of_eRk_ge (augSet₂ S₂ es).finite_toSet ?_
    rw [hind.eRk_eq_encard, ← hS₂.isBase.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard, hcard]
  rw [isMaxWeightBasis_iff_forall_exchange hbase]
  intro x hx y hy hex
  have hyV : y ∈ V := by
    have hyE : y ∈ M₂.E := hex.subset_ground (by simp)
    rwa [hV₂, Finset.mem_coe] at hyE
  by_cases hcase : y ∉ S₂ ∧ M₂.Indep ((insert y (S₂.erase x) : Finset α) : Set α)
  · have hxS₂ : x ∈ S₂ := by
      by_contra hnot
      rw [Finset.erase_eq_of_notMem hnot] at hcase
      have heq := hS₂.isBase.eq_of_subset_indep hcase.2
        (Finset.coe_subset.mpr (Finset.subset_insert y S₂))
      exact hcase.1 (Finset.mem_coe.mp (heq ▸ Finset.mem_coe.mpr (Finset.mem_insert_self y S₂)))
    have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨y, x, .e2⟩ :=
      isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyV, hcase.1⟩, hxS₂, hcase.2⟩
    have htri := hdtri ⟨y, x, .e2⟩ hedge
    simp only [exchEdgeWeight_e2, shiftWeight₂_apply] at htri ⊢
    exact sub_le_of_tri₂ htri
  · have hor : y ∈ S₂ ∨ ¬ M₂.Indep ((insert y (S₂.erase x) : Finset α) : Set α) := by
      by_cases hyS₂ : y ∈ S₂
      · exact .inl hyS₂
      · exact .inr fun hi ↦ hcase ⟨hyS₂, hi⟩
    rw [haug_eq] at hx hy hex
    obtain ⟨ℓ, k, hℓk, hxk, hℓy⟩ :=
      lemma_new_edges hS₂.indep ha_not hb_mem hdiag hno hx hy hex hor
    have h1 : shiftWeight₂ w₂ d (a k) ≤ shiftWeight₂ w₂ d x := by
      rcases hxk with rfl | ⟨hxS₂, hind_xk⟩
      · exact le_rfl
      · have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨a k, x, .e2⟩ :=
          isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_memV k, ha_not k⟩, hxS₂, hind_xk⟩
        have htri := hdtri ⟨a k, x, .e2⟩ hedge
        simp only [exchEdgeWeight_e2, shiftWeight₂_apply] at htri ⊢
        exact sub_le_of_tri₂ htri
    have h2 : shiftWeight₂ w₂ d (b ℓ) ≤ shiftWeight₂ w₂ d (a k) := by
      rw [← htight k]
      rcases eq_or_lt_of_le hℓk with rfl | hlt
      · exact le_rfl
      · exact lex_fst_le (List.pairwise_iff_getElem.mp hP₂_sorted ℓ.1 k.1 ℓ.2 k.2 hlt)
    have h3 : shiftWeight₂ w₂ d y ≤ shiftWeight₂ w₂ d (b ℓ) := by
      rcases hℓy with rfl | ⟨hyS₂, hind_ℓy⟩
      · exact le_rfl
      · have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨y, b ℓ, .e2⟩ :=
          isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyV, hyS₂⟩, hb_mem ℓ, hind_ℓy⟩
        have htri := hdtri ⟨y, b ℓ, .e2⟩ hedge
        simp only [exchEdgeWeight_e2, shiftWeight₂_apply] at htri ⊢
        exact sub_le_of_tri₂ htri
    exact (h3.trans h2).trans h1

/-- **Claim (`claim:keep_independence`, `main.tex:1134`)**: `\hat{S}_1 ∈ I₁` and
`\hat{S}_2 ∈ I₂`. -/
theorem claim_keep_independence
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    M₁.Indep ((augSet₁ S₁ es : Finset α) : Set α) ∧
      M₂.Indep ((augSet₂ S₂ es : Finset α) : Set α) :=
  ⟨(claim_keep_basis_and_maximum₁ hV₁ hS₁ hd hshort).indep,
   (claim_keep_basis_and_maximum₂ hV₂ hS₂ hd hshort).indep⟩

/-- **Claim (`claim:keep_maximum`, `main.tex:1169`)**: `\hat{S}_1` is `\hat{w}^ε_1`-maximum and
`\hat{S}_2` is `\hat{w}^ε_2`-maximum. -/
theorem claim_keep_maximum
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    IsMaxWeightBasis M₁ (shiftWeight₁ w₁ d) (augSet₁ S₁ es) ∧
      IsMaxWeightBasis M₂ (shiftWeight₂ w₂ d) (augSet₂ S₂ es) :=
  ⟨claim_keep_basis_and_maximum₁ hV₁ hS₁ hd hshort,
   claim_keep_basis_and_maximum₂ hV₂ hS₂ hd hshort⟩

/-- **Lemma 3.3 (`lemma:augment`, `main.tex:536`)**: augmenting an `ε`-partial-solution along a
shortest least-edge `st`-path `P` with valid distance potential `d` yields a new
`ε`-partial-solution `(\hat{w}^ε, \hat{S})` with strictly larger intersection
`|\hat{S}_1 ∩ \hat{S}_2| > |S₁ ∩ S₂|`. -/
theorem lemma_augment
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w w₁ w₂ d : α → β} {ε : β}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hpart : IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S₁ S₂)
    (hd : IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d)
    {v₀ : α} {es : List (ExchEdge α)}
    (hshort : IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es) :
    IsEpsPartialSolution M₁ M₂ V w ε (shiftWeight₁ w₁ d) (shiftWeight₂ w₂ d)
        (augSet₁ S₁ es) (augSet₂ S₂ es) ∧
      (S₁ ∩ S₂).card < (augSet₁ S₁ es ∩ augSet₂ S₂ es).card := by
  obtain ⟨hsp, hS₁, hS₂⟩ := isEpsPartialSolution_iff.mp hpart
  have ⟨hmax₁, hmax₂⟩ := claim_keep_maximum hV₁ hV₂ hS₁ hS₂ hd hshort
  have hinc := claim_intersection_increases hS₁ hS₂ hshort
  exact ⟨isEpsPartialSolution_iff.mpr ⟨hsp.shift d, hmax₁, hmax₂⟩, by omega⟩

end KeepBasisAndMaximum

end Papers.arxiv_2212_00508
