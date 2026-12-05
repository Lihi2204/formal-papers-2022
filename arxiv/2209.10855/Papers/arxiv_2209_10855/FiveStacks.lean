module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Deborah Olayide Ajayi, "On the Maximum Induced Matching Number of a Stacked-book
   graph", arXiv:2209.10855v2, https://arxiv.org/abs/2209.10855. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10855.SmallStacks

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Induced Matching Number of the Five-Page Stacked-Book Graph `G_{m,5}`

Central-vertex saturation bounds, internal-center unsaturation, and the exact induced matching
number `im(G_{m,5}) = 2(m - 1)` (`3 ≤ m`) for the five-page stacked-book graph
`stackedBookGraph m 5 = finStarGraph m □ pathGraph 5` (`arXiv:2209.10855v2`).

## Main declarations

- **Middle-center bound and internal-center unsaturation**:
  `ncard_le_of_middle_center_saturated_five`, `internal_centers_unsaturated_of_ncard_ge_five`,
  `internal_centers_unsaturated_of_isMaximumInducedMatching_five`
  (in `namespace Papers.arxiv_2209_10855`).
- **Lower bound and exact induced matching number of `G_{m,5}`**:
  `two_mul_pred_le_inducedMatchingNumber_stackedBookGraph_five`,
  `inducedMatchingNumber_stackedBookGraph_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.10855v2`), Section 3:
- Lemma 3.5: `ncard_le_of_middle_center_saturated_five`.
- Lemma 3.6: `internal_centers_unsaturated_of_ncard_ge_five`,
  `internal_centers_unsaturated_of_isMaximumInducedMatching_five`.
- Theorem 3.5: `two_mul_pred_le_inducedMatchingNumber_stackedBookGraph_five`,
  `inducedMatchingNumber_stackedBookGraph_five`.
-/

public section

namespace Papers.arxiv_2209_10855

open SimpleGraph

/-! ### 1. Private Combinatorial Helpers -/

private lemma not_mem_and_not_adj_of_mem {V : Type*} {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsInducedMatching M) {e₀ e : Sym2 V} (he₀ : e₀ ∈ M) (he : e ∈ M) (hne : e ≠ e₀)
    {w z : V} (hw : w ∈ e₀) (hz : z ∈ e) : z ≠ w ∧ ¬ G.Adj w z :=
  ⟨fun h ↦ hM.not_mem_of_ne he₀ he hne.symm hw (h ▸ hz), hM.not_adj he₀ he hne.symm hw hz⟩

private lemma snd_ne_of_center_mem {m n : ℕ} (hm : 1 ≤ m)
    {M : Set (Sym2 (Fin m × Fin n))} (hM : (stackedBookGraph m n).IsInducedMatching M)
    {e₀ e : Sym2 (Fin m × Fin n)} (he₀ : e₀ ∈ M) (he : e ∈ M) (hne : e ≠ e₀)
    {j : Fin n} (hc : (⟨0, hm⟩, j) ∈ e₀) {z : Fin m × Fin n} (hz : z ∈ e) :
    z.2 ≠ j := fun hcol ↦ by
  have h := not_mem_and_not_adj_of_mem hM he₀ he hne hc hz
  by_cases hz1 : z.1.val = 0
  · exact h.1 (Prod.ext (Fin.ext hz1) hcol)
  · exact h.2 (stackedBookGraph_adj.mpr
      (Or.inl ⟨⟨fun hEq ↦ hz1 (congrArg Fin.val hEq).symm, Or.inl rfl⟩, hcol.symm⟩))

private lemma exists_leaf_of_centers_notMem {m n : ℕ} (hm : 1 ≤ m)
    {e : Sym2 (Fin m × Fin n)} (he : e ∈ (stackedBookGraph m n).edgeSet)
    (hno : ∀ j : Fin n, (⟨0, hm⟩, j) ∉ e) :
    ∃ i : Fin m, i.val ≠ 0 ∧ (∀ z ∈ e, z.1 = i) ∧
      ∃ j₁ j₂ : Fin n, e = s((i, j₁), (i, j₂)) ∧ (SimpleGraph.pathGraph n).Adj j₁ j₂ := by
  induction e using Sym2.ind with
  | _ x y =>
    have hne0 : ∀ z ∈ s(x, y), z.1.val ≠ 0 := fun z hz h0 ↦
      hno z.2 ((Prod.ext (Fin.ext h0.symm) rfl : (⟨0, hm⟩, z.2) = z) ▸ hz)
    rcases stackedBookGraph_adj.mp (show (stackedBookGraph m n).Adj x y from he) with
      ⟨⟨_, h0⟩, _⟩ | ⟨hcol, hrow⟩
    · exact False.elim (h0.elim (hne0 x (Sym2.mem_mk_left x y)) (hne0 y (Sym2.mem_mk_right x y)))
    · refine ⟨x.1, hne0 x (Sym2.mem_mk_left x y), fun z hz ↦ (Sym2.mem_iff.mp hz).elim
        (congrArg Prod.fst) (fun h ↦ (congrArg Prod.fst h).trans hrow.symm),
        x.2, y.2, ?_, SimpleGraph.pathGraph_adj.mpr hcol⟩
      rw [Prod.eta x, show y = (x.1, y.2) from Prod.ext hrow.symm rfl]

private lemma isInducedMatching_preimage_map {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {M S : Set (Sym2 W)} (hM : H.IsInducedMatching M) (hSM : S ⊆ M) :
    G.IsInducedMatching (Sym2.map f ⁻¹' S) :=
  SimpleGraph.isInducedMatching_iff.mpr
    ⟨fun e he ↦ Sym2.ind (fun u v he' ↦ f.map_adj_iff.mp (hM.subset_edgeSet (hSM he'))) e he,
      fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ by
        have hne' : Sym2.map f e₁ ≠ Sym2.map f e₂ :=
          fun h ↦ hne (Sym2.map.injective f.injective h)
        have hu' : f u ∈ Sym2.map f e₁ := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        have hv' : f v ∈ Sym2.map f e₂ := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
        exact ⟨fun hEq ↦ hM.not_mem_of_ne (hSM he₁) (hSM he₂) hne' hu' (hEq ▸ hv'),
          fun hadj ↦ hM.not_adj (hSM he₁) (hSM he₂) hne' hu' hv' (f.map_adj_iff.mpr hadj)⟩⟩

private lemma ncard_eq_ncard_preimage_map {V W : Type*}
    (f : V → W) (hf : Function.Injective f) {S : Set (Sym2 W)}
    (hrange : ∀ ⦃u v : W⦄, s(u, v) ∈ S → u ∈ Set.range f ∧ v ∈ Set.range f) :
    S.ncard = (Sym2.map f ⁻¹' S).ncard := by
  have himg : Sym2.map f '' (Sym2.map f ⁻¹' S) = S := Set.ext fun e ↦
    ⟨by rintro ⟨_, he₀, rfl⟩; exact he₀, Sym2.ind (fun x y he ↦ by
      obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hrange he; exact ⟨s(u, v), he, rfl⟩) e⟩
  conv_lhs => rw [← himg]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective hf)

private lemma ncard_le_of_subset_image_embedding {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {M S : Set (Sym2 W)} (hM : H.IsInducedMatching M) (hSM : S ⊆ M)
    (hrange : ∀ ⦃u v : W⦄, s(u, v) ∈ S → u ∈ Set.range f ∧ v ∈ Set.range f) :
    S.ncard ≤ G.inducedMatchingNumber := by
  rw [ncard_eq_ncard_preimage_map f f.injective hrange]
  exact (isInducedMatching_preimage_map f hM hSM).ncard_le_inducedMatchingNumber

private lemma ncard_leaf_fiber_le {m n : ℕ} {M A : Set (Sym2 (Fin m × Fin n))}
    (hM : (stackedBookGraph m n).IsInducedMatching M) (hAM : A ⊆ M) (i : Fin m) :
    ({e ∈ A | ∀ z ∈ e, z.1 = i}).ncard ≤ (SimpleGraph.pathGraph n).inducedMatchingNumber :=
  ncard_le_of_subset_image_embedding (leafPathEmbedding n i) hM (fun _ he ↦ hAM he.1)
    fun u v huv ↦ ⟨⟨u.2, by
        rw [leafPathEmbedding_apply]; exact Prod.ext (huv.2 u (Sym2.mem_mk_left u v)).symm rfl⟩,
      ⟨v.2, by
        rw [leafPathEmbedding_apply]; exact Prod.ext (huv.2 v (Sym2.mem_mk_right u v)).symm rfl⟩⟩

private lemma ncard_le_of_subset_biUnion {α ι : Type*} [Finite α] (F : Finset ι)
    (S : ι → Set α) (c : ℕ) {A : Set α} (hsub : A ⊆ ⋃ i ∈ F, S i)
    (hle : ∀ i ∈ F, (S i).ncard ≤ c) :
    A.ncard ≤ c * F.card := by
  classical
  let AF : Finset α := (Set.toFinite A).toFinset
  let SF : ι → Finset α := fun i ↦ (Set.toFinite (S i)).toFinset
  have hAF : AF ⊆ F.biUnion SF := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hsub ((Set.Finite.mem_toFinset _).mp hx)) with ⟨i, hi, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, (Set.Finite.mem_toFinset _).mpr hxi⟩
  calc A.ncard = AF.card := by rw [← Set.ncard_coe_finset AF, Set.Finite.coe_toFinset]
    _ ≤ ∑ i ∈ F, (SF i).card := (Finset.card_le_card hAF).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ F, c := Finset.sum_le_sum fun i hi ↦ by
        rw [← Set.ncard_coe_finset (SF i), Set.Finite.coe_toFinset]; exact hle i hi
    _ = c * F.card := by simp [Nat.mul_comm]

private lemma isMatchingSaturated_image_columnRevIso {m n : ℕ}
    {M : Set (Sym2 (Fin m × Fin n))} {x : Fin m × Fin n} :
    SimpleGraph.IsMatchingSaturated (Sym2.map (columnRevIso m n) '' M) (x.1, x.2.rev) ↔
      SimpleGraph.IsMatchingSaturated M x := by
  rw [SimpleGraph.isMatchingSaturated_iff, SimpleGraph.isMatchingSaturated_iff]
  refine ⟨fun ⟨_, ⟨e, he, rfl⟩, hmem⟩ ↦ ?_, fun ⟨e, he, hx⟩ ↦
    ⟨Sym2.map (columnRevIso m n) e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨x, hx, by simp⟩⟩⟩
  rcases Sym2.mem_map.mp hmem with ⟨y, hy, hyEq⟩
  exact ⟨e, he, ((columnRevIso m n).injective (by simpa using hyEq)) ▸ hy⟩

private lemma card_erase_zero_fin {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_erase_zero_erase_fin {m : ℕ} (hm : 2 ≤ m) {k : Fin m} (hk : k.val ≠ 0) :
    ((Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase k).card = m - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨fun h ↦ hk (congrArg Fin.val h), Finset.mem_univ k⟩), card_erase_zero_fin (by omega)]; omega

private lemma ncard_leaf_edge_set {m n : ℕ} (hm : 1 ≤ m) (j₁ j₂ : Fin n) :
    ({e : Sym2 (Fin m × Fin n) | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, j₁), (i, j₂))}).ncard =
      m - 1 := by
  have hset : {e : Sym2 (Fin m × Fin n) | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, j₁), (i, j₂))} =
      (fun i : Fin m ↦ s((i, j₁), (i, j₂))) '' ↑(Finset.univ.erase (⟨0, hm⟩ : Fin m)) := by
    ext e; simp [Fin.ext_iff, eq_comm]
  rw [hset, Set.ncard_image_of_injective _ fun i₁ i₂ hEq ↦ by
    rcases Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_left _ _) with h | h <;> exact congrArg Prod.fst h,
    Set.ncard_coe_finset, card_erase_zero_fin hm]

/-! ### 2. Central-Vertex Saturation Bounds in `G_{m,5}` -/

private lemma ncard_le_of_second_center_saturated_five {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    (hsat : IsMatchingSaturated M (⟨0, by omega⟩, 1)) :
    M.ncard ≤ m := by
  obtain ⟨e₀, he₀, hc₁⟩ := isMatchingSaturated_iff.mp hsat
  have hcol_ge2 : ∀ {u v : Fin m × Fin 5}, s(u, v) ∈ M → s(u, v) ≠ e₀ → 2 ≤ u.2.val := by
    rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ he hne
    have hadj : (stackedBookGraph m 5).Adj (u₁, u₂) (v₁, v₂) := hM.subset_edgeSet he
    have hu1 : u₂ ≠ 1 := snd_ne_of_center_mem (by omega) hM he₀ he hne hc₁ (Sym2.mem_mk_left _ _)
    have hv1 : v₂ ≠ 1 := snd_ne_of_center_mem (by omega) hM he₀ he hne hc₁ (Sym2.mem_mk_right _ _)
    have hu := not_mem_and_not_adj_of_mem hM he₀ he hne hc₁ (Sym2.mem_mk_left _ _)
    have hv := not_mem_and_not_adj_of_mem hM he₀ he hne hc₁ (Sym2.mem_mk_right _ _)
    have hu0 : u₂ ≠ 0 := fun hu2 ↦ by
      have hne0 : u₁.val ≠ 0 := fun h ↦ hu.2 (stackedBookGraph_adj.mpr
        (Or.inr ⟨Or.inr (by simp [hu2]), Fin.ext h.symm⟩))
      rcases stackedBookGraph_adj.mp hadj with ⟨⟨_, h0⟩, hcol⟩ | ⟨hcol, _⟩
      · dsimp at h0 hcol; exact hv.2 (stackedBookGraph_adj.mpr
          (Or.inr ⟨Or.inr (by simp [hcol.symm.trans hu2]), Fin.ext (h0.resolve_left hne0).symm⟩))
      · dsimp at hcol; subst hu2; exact hv1 (Fin.ext (by simp only [Fin.val_zero] at hcol; omega))
    fin_cases u₂ <;> simp_all
  have hslice : (M \ {e₀}).ncard ≤ (stackedBookGraph m 3).inducedMatchingNumber := by
    refine ncard_le_of_subset_image_embedding
      (columnSliceEmbedding m 2 (by decide : 2 + 3 ≤ 5)) hM Set.sdiff_subset fun x y ⟨he, hns⟩ ↦ ?_
    have hmem : ∀ z : Fin m × Fin 5, 2 ≤ z.2.val →
        z ∈ Set.range (columnSliceEmbedding m 2 (by decide : 2 + 3 ≤ 5)) := fun z hz ↦
      ⟨(z.1, ⟨z.2.val - 2, by omega⟩),
        by rw [columnSliceEmbedding_apply]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
    exact ⟨hmem x (hcol_ge2 he fun h ↦ hns h),
      hmem y (hcol_ge2 (Sym2.eq_swap ▸ he) fun h ↦ hns (Sym2.eq_swap ▸ h))⟩
  rw [inducedMatchingNumber_stackedBookGraph_three hm] at hslice
  have htot := Set.ncard_le_ncard_sdiff_add_ncard M {e₀}
  rw [Set.ncard_singleton] at htot; omega

private lemma ncard_le_of_fourth_center_saturated_five {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    (hsat : IsMatchingSaturated M (⟨0, by omega⟩, 3)) : M.ncard ≤ m := by
  rw [← Set.ncard_image_of_injective M (Sym2.map.injective (columnRevIso m 5).injective)]
  exact ncard_le_of_second_center_saturated_five hm (hM.of_iso (columnRevIso m 5))
    (isMatchingSaturated_image_columnRevIso.mpr hsat)

private lemma ncard_le_sub_two_two_of_unsaturated {m : ℕ} (hm : 3 ≤ m)
    {N : Set (Sym2 (Fin m × Fin 2))} (hN : (stackedBookGraph m 2).IsInducedMatching N)
    (hc1 : ¬ IsMatchingSaturated N (⟨0, by omega⟩, 1))
    {k : Fin m} (hk : k.val ≠ 0) (hk1 : ¬ IsMatchingSaturated N (k, 1)) : N.ncard ≤ m - 2 := by
  by_cases hc0 : IsMatchingSaturated N (⟨0, by omega⟩, 0)
  · have hle := ncard_le_one_of_center_saturated_two (by omega) hN (Or.inl hc0); omega
  · let F : Finset (Fin m) := (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase k
    have himP2 : (SimpleGraph.pathGraph 2).inducedMatchingNumber ≤ 1 := by
      have h2 := SimpleGraph.two_mul_inducedMatchingNumber_le_card (SimpleGraph.pathGraph 2)
      rw [Fintype.card_fin] at h2; omega
    have hle := ncard_le_of_subset_biUnion F (fun i ↦ {e ∈ N | ∀ z ∈ e, z.1 = i}) 1
      (A := N) (fun e heN ↦ ?_) (fun i _ ↦ (ncard_leaf_fiber_le hN Set.Subset.rfl i).trans himP2)
    · rw [Nat.one_mul, card_erase_zero_erase_fin (by omega) hk] at hle; exact hle
    · obtain ⟨i, hi0, hz, j₁, j₂, heEq, hadjP⟩ :=
        exists_leaf_of_centers_notMem (by omega) (hN.subset_edgeSet heN) fun j hj ↦ by
          fin_cases j
          · exact hc0 (isMatchingSaturated_iff.mpr ⟨e, heN, hj⟩)
          · exact hc1 (isMatchingSaturated_iff.mpr ⟨e, heN, hj⟩)
      have hik : i ≠ k := fun hEq ↦ hk1 <| isMatchingSaturated_iff.mpr ⟨e, heN, by
        rw [← hEq, heEq]; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [pathGraph_adj]⟩
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hik,
        Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), Finset.mem_univ i⟩⟩, heN, hz⟩

private lemma ncard_left_cols_le_sub_two {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    {k : Fin m} (hk : k.val ≠ 0) (he₀ : s((⟨0, by omega⟩, 2), (k, 2)) ∈ M) :
    ({e ∈ M \ {s((⟨0, by omega⟩, 2), (k, 2))} | ∀ z ∈ e, z.2.val < 2}).ncard ≤ m - 2 := by
  let e₀ : Sym2 (Fin m × Fin 5) := s((⟨0, by omega⟩, 2), (k, 2))
  let ML : Set (Sym2 (Fin m × Fin 5)) := {e ∈ M \ {e₀} | ∀ z ∈ e, z.2.val < 2}
  let fL := columnSliceEmbedding m 0 (by decide : 0 + 2 ≤ 5)
  have hunsat : ∀ i : Fin m, (i, (2 : Fin 5)) ∈ e₀ →
      ¬ IsMatchingSaturated (Sym2.map fL ⁻¹' ML) (i, 1) := fun i hi hs ↦ by
    obtain ⟨e, heP, hi1⟩ := isMatchingSaturated_iff.mp hs
    have hf1 : (i, (1 : Fin 5)) ∈ Sym2.map fL e := Sym2.mem_map.mpr ⟨(i, 1), hi1, by simp [fL]⟩
    exact (not_mem_and_not_adj_of_mem hM he₀ heP.1.1 (fun h ↦ heP.1.2 h) hi hf1).2
      (stackedBookGraph_adj.mpr (Or.inr ⟨Or.inr rfl, rfl⟩))
  change ML.ncard ≤ m - 2
  rw [ncard_eq_ncard_preimage_map fL fL.injective (S := ML) fun x y hxy ↦
    ⟨⟨(x.1, ⟨x.2.val, hxy.2 x (Sym2.mem_mk_left x y)⟩), by simp [fL]⟩,
      ⟨(y.1, ⟨y.2.val, hxy.2 y (Sym2.mem_mk_right x y)⟩), by simp [fL]⟩⟩]
  exact ncard_le_sub_two_two_of_unsaturated hm
    (isInducedMatching_preimage_map fL hM fun _ he ↦ he.1.1)
    (hunsat _ (Sym2.mem_mk_left _ _)) hk (hunsat _ (Sym2.mem_mk_right _ _))

/-- For `3 ≤ m`, if an induced matching `M` of `stackedBookGraph m 5` saturates the middle central
vertex `(0, 2)`, then `M` contains at most `2 * m - 3` edges. -/
theorem ncard_le_of_middle_center_saturated_five {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    (hsat : SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 2)) :
    M.ncard ≤ 2 * m - 3 := by
  let c₂ : Fin m × Fin 5 := (⟨0, by omega⟩, 2)
  obtain ⟨e₀, he₀, hc₂⟩ := isMatchingSaturated_iff.mp hsat
  obtain ⟨y, rfl, hadj⟩ : ∃ y : Fin m × Fin 5, e₀ = s(c₂, y) ∧ (stackedBookGraph m 5).Adj c₂ y := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.mp hc₂ with rfl | rfl
      · exact ⟨v, rfl, hM.subset_edgeSet he₀⟩
      · exact ⟨u, Sym2.eq_swap, (hM.subset_edgeSet he₀).symm⟩
  rcases stackedBookGraph_adj.mp hadj with ⟨⟨hne, _⟩, hcol⟩ | ⟨hcol, hrow⟩
  · have hyEq : y = (y.1, 2) := Prod.ext rfl hcol.symm
    rw [hyEq] at he₀
    have hk : y.1.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0.symm)
    let p₀ : Sym2 (Fin m × Fin 5) := s(c₂, (y.1, 2))
    let ML : Set (Sym2 (Fin m × Fin 5)) := {e ∈ M \ {p₀} | ∀ z ∈ e, z.2.val < 2}
    let MR : Set (Sym2 (Fin m × Fin 5)) := {e ∈ M \ {p₀} | ∀ z ∈ e, 2 < z.2.val}
    have hL : ML.ncard ≤ m - 2 := ncard_left_cols_le_sub_two hm hM hk he₀
    have hR : MR.ncard ≤ m - 2 := by
      let φ := columnRevIso m 5
      have hp₀_fix : Sym2.map φ p₀ = p₀ := by simp [φ, p₀, c₂, Fin.rev]
      have himg_sub : Sym2.map φ '' MR ⊆ {e ∈ (Sym2.map φ '' M) \ {p₀} | ∀ z ∈ e, z.2.val < 2} := by
        rintro _ ⟨e, ⟨⟨heM, heNe⟩, hgt2⟩, rfl⟩
        refine ⟨⟨⟨e, heM, rfl⟩, fun hEq ↦ heNe (Sym2.map.injective φ.injective
          (hEq.trans hp₀_fix.symm))⟩, fun z hz ↦ ?_⟩
        rcases Sym2.mem_map.mp hz with ⟨w, hw, rfl⟩
        have := hgt2 w hw; have := w.2.isLt; simp only [φ, columnRevIso_apply, Fin.val_rev]; omega
      rw [← Set.ncard_image_of_injective MR (Sym2.map.injective φ.injective)]
      exact (Set.ncard_le_ncard himg_sub).trans
        (ncard_left_cols_le_sub_two hm (hM.of_iso φ) hk ⟨p₀, he₀, hp₀_fix⟩)
    have hcov : M \ {p₀} ⊆ ML ∪ MR := fun e ⟨heM, heNe⟩ ↦ Sym2.ind (fun u v heM' heNe' ↦ by
      have huv : (stackedBookGraph m 5).Adj u v := hM.subset_edgeSet heM'
      have hu2 := snd_ne_of_center_mem (by omega) hM he₀ heM' heNe' (Sym2.mem_mk_left _ _)
        (Sym2.mem_mk_left _ _)
      have hv2 := snd_ne_of_center_mem (by omega) hM he₀ heM' heNe' (Sym2.mem_mk_left _ _)
        (Sym2.mem_mk_right _ _)
      have hu_ne : u.2.val ≠ 2 := fun h ↦ hu2 (Fin.ext h)
      have hv_ne : v.2.val ≠ 2 := fun h ↦ hv2 (Fin.ext h)
      have hside : (u.2.val < 2 ∧ v.2.val < 2) ∨ (2 < u.2.val ∧ 2 < v.2.val) := by
        rcases stackedBookGraph_adj.mp huv with ⟨_, hc⟩ | ⟨hc, _⟩
        · have := congrArg Fin.val hc; omega
        · omega
      exact hside.elim
        (fun ⟨huL, hvL⟩ ↦ Or.inl ⟨⟨heM', heNe'⟩,
          fun z hz ↦ (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ huL) (fun h ↦ h ▸ hvL)⟩)
        (fun ⟨huR, hvR⟩ ↦ Or.inr ⟨⟨heM', heNe'⟩,
          fun z hz ↦ (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ huR) (fun h ↦ h ▸ hvR)⟩)) e heM heNe
    have hdiff := (Set.ncard_le_ncard hcov).trans (Set.ncard_union_le ML MR)
    have htot := Set.ncard_le_ncard_sdiff_add_ncard M {p₀}
    rw [Set.ncard_singleton] at htot; omega
  · rcases hcol with h3 | h1
    · change 2 + 1 = y.2.val at h3
      have hy3 : y = (⟨0, by omega⟩, 3) := Prod.ext hrow.symm (Fin.ext (by dsimp; omega))
      have hs3 : IsMatchingSaturated M (⟨0, by omega⟩, 3) :=
        isMatchingSaturated_iff.mpr ⟨s(c₂, y), he₀, hy3 ▸ Sym2.mem_mk_right _ _⟩
      have hle := ncard_le_of_fourth_center_saturated_five hm hM hs3; omega
    · change y.2.val + 1 = 2 at h1
      have hy1 : y = (⟨0, by omega⟩, 1) := Prod.ext hrow.symm (Fin.ext (by dsimp; omega))
      have hs1 : IsMatchingSaturated M (⟨0, by omega⟩, 1) :=
        isMatchingSaturated_iff.mpr ⟨s(c₂, y), he₀, hy1 ▸ Sym2.mem_mk_right _ _⟩
      have hle := ncard_le_of_second_center_saturated_five hm hM hs1; omega

/-! ### 3. Unsaturation of Internal Central Vertices in `G_{m,5}` -/

/-- For `3 ≤ m`, every induced matching `M` of `stackedBookGraph m 5` of cardinality at least
`2 * (m - 1)` leaves the three internal central vertices `(0, 1)`, `(0, 2)`, and `(0, 3)`
unsaturated. -/
theorem internal_centers_unsaturated_of_ncard_ge_five {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    (hcard : 2 * (m - 1) ≤ M.ncard) :
    ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 1) ∧
      ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 2) ∧
      ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 3) := by
  refine ⟨fun hs1 ↦ ?_, fun hs2 ↦ ?_, fun hs3 ↦ ?_⟩
  · have hle := ncard_le_of_second_center_saturated_five hm hM hs1; omega
  · have hle := ncard_le_of_middle_center_saturated_five hm hM hs2; omega
  · have hle := ncard_le_of_fourth_center_saturated_five hm hM hs3; omega

/-- For `3 ≤ m`, if `2 * (m - 1) ≤ (stackedBookGraph m 5).inducedMatchingNumber`, then every
maximum induced matching `M` of `stackedBookGraph m 5` leaves the three internal central vertices
`(0, 1)`, `(0, 2)`, and `(0, 3)` unsaturated. -/
theorem internal_centers_unsaturated_of_isMaximumInducedMatching_five {m : ℕ} (hm : 3 ≤ m)
    (him : 2 * (m - 1) ≤ (stackedBookGraph m 5).inducedMatchingNumber)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsMaximumInducedMatching M) :
    ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 1) ∧
      ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 2) ∧
      ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 3) := by
  obtain ⟨hM_ind, hcard⟩ := SimpleGraph.isMaximumInducedMatching_iff_ncard_eq.mp hM
  exact internal_centers_unsaturated_of_ncard_ge_five hm hM_ind (hcard ▸ him)

/-! ### 4. Exact Induced Matching Number of `G_{m,5}` -/

/-- For `1 ≤ m`, the five-page stacked-book graph `stackedBookGraph m 5` admits an induced matching
of cardinality `2 * (m - 1)` formed by two non-adjacent edges along each of the `m - 1` horizontal
leaf paths. -/
theorem two_mul_pred_le_inducedMatchingNumber_stackedBookGraph_five {m : ℕ} (hm : 1 ≤ m) :
    2 * (m - 1) ≤ (stackedBookGraph m 5).inducedMatchingNumber := by
  let EL : Set (Sym2 (Fin m × Fin 5)) := {e | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, 0), (i, 1))}
  let ER : Set (Sym2 (Fin m × Fin 5)) := {e | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, 3), (i, 4))}
  have hdisj : Disjoint EL ER := Set.disjoint_left.mpr fun _ ⟨i₁, _, he₁⟩ ⟨i₂, _, he₂⟩ ↦ by
    have hmem : (i₁, (0 : Fin 5)) ∈ s((i₂, (3 : Fin 5)), (i₂, 4)) :=
      (he₁.symm.trans he₂) ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h | h <;> exact absurd (congrArg Prod.snd h) (by simp)
  have hM₀ : (stackedBookGraph m 5).IsInducedMatching (EL ∪ ER) := by
    refine isInducedMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne x hx y hy ↦ ?_⟩
    · rcases he with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
        exact stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
    · have hchar : ∀ {e : Sym2 (Fin m × Fin 5)} {z : Fin m × Fin 5}, e ∈ EL ∪ ER → z ∈ e →
          z.1.val ≠ 0 ∧ ((e = s((z.1, 0), (z.1, 1)) ∧ z.2.val ≤ 1) ∨
            (e = s((z.1, 3), (z.1, 4)) ∧ 3 ≤ z.2.val)) := by
        rintro _ z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) hz
        · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨hi, Or.inl ⟨rfl, by simp⟩⟩
        · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨hi, Or.inr ⟨rfl, by simp⟩⟩
      obtain ⟨hx0, hxB⟩ := hchar he₁ hx; obtain ⟨hy0, hyB⟩ := hchar he₂ hy
      by_cases hrow : x.1 = y.1
      · have hgap : x.2.val + 2 ≤ y.2.val ∨ y.2.val + 2 ≤ x.2.val := by
          rcases hxB with ⟨he₁Eq, _⟩ | ⟨he₁Eq, _⟩ <;> rcases hyB with ⟨he₂Eq, _⟩ | ⟨he₂Eq, _⟩
          · exact False.elim (hne (he₁Eq.trans (hrow ▸ he₂Eq.symm)))
          · omega
          · omega
          · exact False.elim (hne (he₁Eq.trans (hrow ▸ he₂Eq.symm)))
        exact ⟨fun hEq ↦ by have := congrArg (Fin.val ∘ Prod.snd) hEq; dsimp at this; omega,
          fun hadj ↦ (stackedBookGraph_adj.mp hadj).elim
            (fun hc ↦ by have := congrArg Fin.val hc.2; omega) (fun hr ↦ by omega)⟩
      · exact ⟨fun hEq ↦ hrow (congrArg Prod.fst hEq), fun hadj ↦
          (stackedBookGraph_adj.mp hadj).elim (fun hc ↦ hc.1.2.elim hx0 hy0) (fun hr ↦ hrow hr.2)⟩
  have hcard : (EL ∪ ER).ncard = 2 * (m - 1) := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_leaf_edge_set hm 0 1, ncard_leaf_edge_set hm 3 4, Nat.two_mul]
  rw [← hcard]
  exact hM₀.ncard_le_inducedMatchingNumber

private lemma ncard_le_succ_of_left_center_saturated_five {m : ℕ} (hm : 1 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    (hs0 : IsMatchingSaturated M (⟨0, hm⟩, 0))
    (hns1 : ¬ IsMatchingSaturated M (⟨0, hm⟩, 1))
    (hns2 : ¬ IsMatchingSaturated M (⟨0, hm⟩, 2))
    (hns3 : ¬ IsMatchingSaturated M (⟨0, hm⟩, 3)) :
    M.ncard ≤ m + 1 := by
  obtain ⟨e₀, he₀, hc₀⟩ := isMatchingSaturated_iff.mp hs0
  let P₄ : Set (Sym2 (Fin m × Fin 5)) := {e ∈ M | (⟨0, hm⟩, 4) ∈ e}
  have hP₄_le : P₄.ncard ≤ 1 := by
    rw [Set.ncard_le_one]; intro e₁ ⟨he₁, h1⟩ e₂ ⟨he₂, h2⟩
    by_contra hne; exact hM.not_mem_of_ne he₁ he₂ hne h1 h2
  let R : Set (Sym2 (Fin m × Fin 5)) := M \ insert e₀ P₄
  let F : Finset (Fin m) := Finset.univ.erase ⟨0, hm⟩
  have hR_le : R.ncard ≤ m - 1 := by
    have hle := ncard_le_of_subset_biUnion F (fun i ↦ {e ∈ R | ∀ z ∈ e, z.1 = i}) 1
      (A := R) (fun e heR ↦ ?_) (fun i _ ↦ ?_)
    · rw [Nat.one_mul, card_erase_zero_fin hm] at hle; exact hle
    · have hne0 : e ≠ e₀ := fun h ↦ heR.2 (h ▸ Set.mem_insert e₀ P₄)
      obtain ⟨i, hi0, hz, _⟩ := exists_leaf_of_centers_notMem hm (hM.subset_edgeSet heR.1)
        fun j hc ↦ by
          fin_cases j
          · exact hM.not_mem_of_ne he₀ heR.1 hne0.symm hc₀ hc
          · exact hns1 (isMatchingSaturated_iff.mpr ⟨e, heR.1, hc⟩)
          · exact hns2 (isMatchingSaturated_iff.mpr ⟨e, heR.1, hc⟩)
          · exact hns3 (isMatchingSaturated_iff.mpr ⟨e, heR.1, hc⟩)
          · exact heR.2 (Set.mem_insert_of_mem e₀ ⟨heR.1, hc⟩)
      exact Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), Finset.mem_univ i⟩, heR, hz⟩
    · let emb := (pathSliceEmbedding 1 (by decide : 1 + 4 ≤ 5)).trans (leafPathEmbedding 5 i)
      refine (ncard_le_of_subset_image_embedding emb hM
        (S := {e ∈ R | ∀ z ∈ e, z.1 = i}) (fun _ he ↦ he.1.1) fun u v huv ↦ ?_).trans
        SimpleGraph.inducedMatchingNumber_pathGraph_four.le
      have hne0 : s(u, v) ≠ e₀ := fun h ↦ huv.1.2 (h ▸ Set.mem_insert e₀ P₄)
      have hrng : ∀ z ∈ s(u, v), z ∈ Set.range emb := fun z hz ↦ by
        have hz0 := snd_ne_of_center_mem hm hM he₀ huv.1.1 hne0 hc₀ hz
        have hpos : 1 ≤ z.2.val := Nat.pos_of_ne_zero fun h ↦ hz0 (Fin.ext h)
        exact ⟨⟨z.2.val - 1, by omega⟩, by
          simp only [emb, RelEmbedding.trans_apply, leafPathEmbedding_apply,
            pathSliceEmbedding_apply]
          exact Prod.ext (huv.2 z hz).symm (Fin.ext (by dsimp; omega))⟩
      exact ⟨hrng u (Sym2.mem_mk_left u v), hrng v (Sym2.mem_mk_right u v)⟩
  have hbd := Set.ncard_insert_le e₀ P₄
  have htot := Set.ncard_le_ncard_sdiff_add_ncard M (insert e₀ P₄)
  have hR_eq : (M \ insert e₀ P₄).ncard ≤ m - 1 := hR_le; omega

private lemma ncard_le_two_mul_pred_of_all_centers_unsaturated_five {m : ℕ} (hm : 1 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 5))} (hM : (stackedBookGraph m 5).IsInducedMatching M)
    (hno : ∀ j : Fin 5, ¬ IsMatchingSaturated M (⟨0, hm⟩, j)) :
    M.ncard ≤ 2 * (m - 1) := by
  let F : Finset (Fin m) := Finset.univ.erase ⟨0, hm⟩
  have hle := ncard_le_of_subset_biUnion F (fun i ↦ {e ∈ M | ∀ z ∈ e, z.1 = i}) 2
    (A := M) (fun e heM ↦ ?_) (fun i _ ↦ (ncard_leaf_fiber_le hM Set.Subset.rfl i).trans
      SimpleGraph.inducedMatchingNumber_pathGraph_five.le)
  · rwa [card_erase_zero_fin hm] at hle
  · obtain ⟨i, hi0, hz, _⟩ := exists_leaf_of_centers_notMem hm (hM.subset_edgeSet heM)
      fun j hc ↦ hno j (isMatchingSaturated_iff.mpr ⟨e, heM, hc⟩)
    exact Set.mem_iUnion₂.mpr
      ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), Finset.mem_univ i⟩, heM, hz⟩

/-- For `3 ≤ m`, the five-page stacked-book graph `stackedBookGraph m 5` has induced matching
number `2 * (m - 1)`. -/
theorem inducedMatchingNumber_stackedBookGraph_five {m : ℕ} (hm : 3 ≤ m) :
    (stackedBookGraph m 5).inducedMatchingNumber = 2 * (m - 1) := by
  refine le_antisymm (inducedMatchingNumber_le_iff.mpr fun M hM ↦ ?_)
    (two_mul_pred_le_inducedMatchingNumber_stackedBookGraph_five (by omega))
  by_contra! hgt
  obtain ⟨hns1, hns2, hns3⟩ := internal_centers_unsaturated_of_ncard_ge_five hm hM hgt.le
  by_cases hs0 : IsMatchingSaturated M (⟨0, by omega⟩, 0)
  · have hle := ncard_le_succ_of_left_center_saturated_five (by omega) hM hs0 hns1 hns2 hns3; omega
  · by_cases hs4 : IsMatchingSaturated M (⟨0, by omega⟩, 4)
    · have hle : M.ncard ≤ m + 1 := by
        rw [← Set.ncard_image_of_injective M (Sym2.map.injective (columnRevIso m 5).injective)]
        exact ncard_le_succ_of_left_center_saturated_five (by omega) (hM.of_iso (columnRevIso m 5))
          (isMatchingSaturated_image_columnRevIso.mpr hs4)
          (isMatchingSaturated_image_columnRevIso.not.mpr hns3)
          (isMatchingSaturated_image_columnRevIso.not.mpr hns2)
          (isMatchingSaturated_image_columnRevIso.not.mpr hns1)
      omega
    · have := ncard_le_two_mul_pred_of_all_centers_unsaturated_five (by omega) hM
        (fun j ↦ by fin_cases j <;> assumption); omega

end Papers.arxiv_2209_10855
