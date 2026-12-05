module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyao Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Deborah Olayide Ajayi, "On the Maximum Induced Matching Number of a Stacked-book
   graph", arXiv:2209.10855, https://arxiv.org/abs/2209.10855. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10855.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Induced Matching Numbers of Small Stacked-Book Graphs `G_{m,2}`, `G_{m,3}`, and `G_{m,4}`

Central-vertex saturation restrictions and exact induced matching numbers for
`stackedBookGraph m n = finStarGraph m □ pathGraph n` (`n ∈ {2, 3, 4}`, `arXiv:2209.10855v1`):
`im(G_{m,2}) = m - 1` (`2 ≤ m`), `im(G_{m,3}) = m - 1` (`3 ≤ m`), and `im(G_{m,4}) = m` (`2 ≤ m`).

## Main declarations

- **`G_{m,2}`**: `ncard_le_one_of_center_saturated_two`,
  `centers_unsaturated_of_isMaximumInducedMatching_two`,
  `inducedMatchingNumber_stackedBookGraph_two`, `lem1_double_negation_counterexample`.
- **`G_{m,3}`**: `ncard_eq_one_of_middle_center_saturated_three`,
  `not_isMaximumInducedMatching_of_middle_center_saturated_three`,
  `inducedMatchingNumber_stackedBookGraph_three`.
- **`G_{m,4}`**: `middleLeafEdgesFour`, `middleLeafEdgesFour_def`, `mem_middleLeafEdgesFour_iff`,
  `ncard_middleLeafEdgesFour`, `eq_middleLeafEdgesFour_of_subset`,
  `not_middleLeafEdgesFour_subset_of_ncard_ge`,
  `not_middleLeafEdgesFour_subset_of_isMaximumInducedMatching`,
  `inducedMatchingNumber_stackedBookGraph_four`, `lem1_general_n_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.10855v1`), Section 3:
- `\label{lem1}` (`main.tex:166-172`): `ncard_le_one_of_center_saturated_two`,
  `centers_unsaturated_of_isMaximumInducedMatching_two`, `lem1_double_negation_counterexample`,
  `lem1_general_n_counterexample`.
- Unlabeled Theorem 3.2 (`main.tex:174-180`): `inducedMatchingNumber_stackedBookGraph_two`.
- `\label{lem3}` (`main.tex:197-203`): `ncard_eq_one_of_middle_center_saturated_three`,
  `not_isMaximumInducedMatching_of_middle_center_saturated_three`.
- `\label{thm5}` (`main.tex:184-186, 205-209`): `inducedMatchingNumber_stackedBookGraph_three`.
- `\label{lem4}` (`main.tex:213-219`): `middleLeafEdgesFour`, `ncard_middleLeafEdgesFour`,
  `eq_middleLeafEdgesFour_of_subset`, `not_middleLeafEdgesFour_subset_of_ncard_ge`,
  `not_middleLeafEdgesFour_subset_of_isMaximumInducedMatching`.
- `\label{thm6}` (`main.tex:224-234`): `inducedMatchingNumber_stackedBookGraph_four`.

## Formalization Notes

In `\label{lem1}` (`main.tex:166-168`), the printed statement asserts that the central vertices of
`S_m(1)` and `S_m(2)` in `G_{m,n}` "are not unsaturated" (saturated), whereas the proof
(`main.tex:170-172`) works in `G_{m,2}` (`3 ≤ m`) and proves both central vertices are unsaturated
(`lem1_double_negation_counterexample`, `lem1_general_n_counterexample`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2209_10855

open SimpleGraph

/-! ### 1. Private Combinatorial Helpers -/

private lemma not_mem_and_not_adj_of_mem {V : Type*} {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : G.IsInducedMatching M) {e₀ e : Sym2 V} (he₀ : e₀ ∈ M) (he : e ∈ M) (hne : e ≠ e₀)
    {w z : V} (hw : w ∈ e₀) (hz : z ∈ e) : z ≠ w ∧ ¬ G.Adj w z :=
  ⟨fun h ↦ hM.not_mem_of_ne he₀ he hne.symm hw (h ▸ hz), hM.not_adj he₀ he hne.symm hw hz⟩

private lemma eq_of_subset_of_edge_blocked {V : Type*} {G : SimpleGraph V}
    {M' M : Set (Sym2 V)} (hM : G.IsInducedMatching M) (hsub : M' ⊆ M)
    (hblock : ∀ x y : V, G.Adj x y →
      ∃ e₀ ∈ M', ∃ w ∈ e₀, x = w ∨ y = w ∨ G.Adj w x ∨ G.Adj w y) :
    M = M' := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) hsub
  by_contra he'
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨e₀, he₀', w, hw, hhit⟩ := hblock x y (hM.subset_edgeSet he)
    have he₀ : e₀ ∈ M := hsub he₀'
    have hne : s(x, y) ≠ e₀ := fun hEq ↦ he' (hEq ▸ he₀')
    have hx := not_mem_and_not_adj_of_mem hM he₀ he hne hw (Sym2.mem_mk_left x y)
    have hy := not_mem_and_not_adj_of_mem hM he₀ he hne hw (Sym2.mem_mk_right x y)
    exact hhit.elim hx.1 (fun h ↦ h.elim hy.1 (fun h' ↦ h'.elim hx.2 hy.2))

private lemma ncard_eq_one_of_dominating_center_saturated {m n : ℕ} (hm : 1 ≤ m) {j₀ : Fin n}
    (hdom : ∀ j : Fin n, j = j₀ ∨ (pathGraph n).Adj j₀ j)
    {M : Set (Sym2 (Fin m × Fin n))} (hM : (stackedBookGraph m n).IsInducedMatching M)
    (hsat : IsMatchingSaturated M (⟨0, hm⟩, j₀)) :
    M.ncard = 1 := by
  obtain ⟨e₀, he₀, hc⟩ := isMatchingSaturated_iff.mp hsat
  let c : Fin m × Fin n := (⟨0, hm⟩, j₀)
  have hEq : M = {e₀} := eq_of_subset_of_edge_blocked hM (Set.singleton_subset_iff.mpr he₀)
    fun x y hadj ↦ ⟨e₀, Set.mem_singleton e₀, c, hc, by
      by_contra! h; rcases h with ⟨hx, hy, hnx, hny⟩
      have hstep : ∀ z : Fin m × Fin n, z ≠ c → ¬ (stackedBookGraph m n).Adj c z →
          (pathGraph n).Adj j₀ z.2 ∧ z.1.val ≠ 0 := fun z hne hnadj ↦ by
        have hj : z.2 ≠ j₀ := fun hz2 ↦ by
          by_cases hz1 : z.1.val = 0
          · exact hne (Prod.ext (Fin.ext hz1) hz2)
          · exact hnadj (stackedBookGraph_adj.mpr
              (Or.inl ⟨⟨fun hEq ↦ hz1 (congrArg Fin.val hEq).symm, Or.inl rfl⟩, hz2.symm⟩))
        have hadjP := (hdom z.2).resolve_left hj
        refine ⟨hadjP, fun hz1 ↦ hnadj ?_⟩
        rw [show z = (⟨0, hm⟩, z.2) from Prod.ext (Fin.ext hz1) rfl]
        exact stackedBookGraph_adj_right.mpr hadjP
      obtain ⟨hxP, hx0⟩ := hstep x hx hnx; obtain ⟨hyP, hy0⟩ := hstep y hy hny
      rcases stackedBookGraph_adj.mp hadj with ⟨⟨_, h0⟩, _⟩ | ⟨hcol, _⟩
      · exact h0.elim hx0 hy0
      · rw [pathGraph_adj] at hxP hyP; omega⟩
  rw [hEq, Set.ncard_singleton]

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
    have hx0 : x.1.val ≠ 0 := fun hx1 ↦ hno x.2 (by
      rw [show (⟨0, hm⟩, x.2) = x from Prod.ext (Fin.ext hx1.symm) rfl]; exact Sym2.mem_mk_left x y)
    have hy0 : y.1.val ≠ 0 := fun hy1 ↦ hno y.2 (by
      rw [show (⟨0, hm⟩, y.2) = y from Prod.ext (Fin.ext hy1.symm) rfl]
      exact Sym2.mem_mk_right x y)
    rcases stackedBookGraph_adj.mp (show (stackedBookGraph m n).Adj x y from he) with
      ⟨⟨_, h0⟩, _⟩ | ⟨hcol, hrow⟩
    · exact False.elim (h0.elim hx0 hy0)
    · refine ⟨x.1, hx0, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (congrArg Prod.fst)
        (fun h ↦ (congrArg Prod.fst h).trans hrow.symm),
        x.2, y.2, ?_, SimpleGraph.pathGraph_adj.mpr hcol⟩
      rw [Prod.eta x, show y = (x.1, y.2) from Prod.ext hrow.symm rfl]

private lemma ncard_le_of_subset_image_embedding {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {M S : Set (Sym2 W)} (hM : H.IsInducedMatching M) (hSM : S ⊆ M)
    (hrange : ∀ ⦃u v : W⦄, s(u, v) ∈ S → u ∈ Set.range f ∧ v ∈ Set.range f) :
    S.ncard ≤ G.inducedMatchingNumber := by
  let P : Set (Sym2 V) := Sym2.map f ⁻¹' S
  have hP : G.IsInducedMatching P := SimpleGraph.isInducedMatching_iff.mpr
    ⟨fun e he ↦ Sym2.ind (fun u v he' ↦ f.map_adj_iff.mp (hM.subset_edgeSet (hSM he'))) e he,
      fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ by
        have hne' : Sym2.map f e₁ ≠ Sym2.map f e₂ := fun h ↦ hne (Sym2.map.injective f.injective h)
        have hu' : f u ∈ Sym2.map f e₁ := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        have hv' : f v ∈ Sym2.map f e₂ := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
        exact ⟨fun hEq ↦ hM.not_mem_of_ne (hSM he₁) (hSM he₂) hne' hu' (hEq ▸ hv'),
          fun hadj ↦ hM.not_adj (hSM he₁) (hSM he₂) hne' hu' hv' (f.map_adj_iff.mpr hadj)⟩⟩
  have himg : Sym2.map f '' P = S := Set.ext fun e ↦ ⟨by rintro ⟨_, he₀, rfl⟩; exact he₀,
    Sym2.ind (fun x y he ↦ by obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hrange he; exact ⟨s(u, v), he, rfl⟩) e⟩
  rw [← himg, Set.ncard_image_of_injective P (Sym2.map.injective f.injective)]
  exact hP.ncard_le_inducedMatchingNumber

private lemma ncard_le_of_subset_biUnion {α ι : Type*} [Finite α] (F : Finset ι)
    (S : ι → Set α) {M : Set α} (hsub : M ⊆ ⋃ i ∈ F, S i) (hle : ∀ i ∈ F, (S i).ncard ≤ 1) :
    M.ncard ≤ F.card := by
  classical
  let MF : Finset α := (Set.toFinite M).toFinset
  let SF : ι → Finset α := fun i ↦ (Set.toFinite (S i)).toFinset
  have hMF : MF ⊆ F.biUnion SF := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hsub ((Set.Finite.mem_toFinset _).mp hx)) with ⟨i, hi, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, (Set.Finite.mem_toFinset _).mpr hxi⟩
  calc M.ncard = MF.card := by rw [← Set.ncard_coe_finset MF, Set.Finite.coe_toFinset]
    _ ≤ ∑ i ∈ F, (SF i).card := (Finset.card_le_card hMF).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ F, 1 := Finset.sum_le_sum fun i hi ↦ by
        rw [← Set.ncard_coe_finset (SF i), Set.Finite.coe_toFinset]; exact hle i hi
    _ = F.card := by simp

private lemma isMatchingSaturated_image_columnRevIso {m n : ℕ}
    {M : Set (Sym2 (Fin m × Fin n))} {x : Fin m × Fin n} :
    SimpleGraph.IsMatchingSaturated (Sym2.map (columnRevIso m n) '' M) (x.1, x.2.rev) ↔
      SimpleGraph.IsMatchingSaturated M x := by
  rw [SimpleGraph.isMatchingSaturated_iff, SimpleGraph.isMatchingSaturated_iff]
  refine ⟨fun ⟨_, ⟨e, he, rfl⟩, hmem⟩ ↦ ?_, fun ⟨e, he, hx⟩ ↦
    ⟨Sym2.map (columnRevIso m n) e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨x, hx, by simp⟩⟩⟩
  rcases Sym2.mem_map.mp hmem with ⟨y, hy, hyEq⟩
  exact ⟨e, he, ((columnRevIso m n).injective (by simpa using hyEq)) ▸ hy⟩

private lemma im_pathGraph_le_one {n : ℕ} (hn : n ≤ 3) :
    (SimpleGraph.pathGraph n).inducedMatchingNumber ≤ 1 := by
  have h2 := SimpleGraph.two_mul_inducedMatchingNumber_le_card (SimpleGraph.pathGraph n)
  rw [Fintype.card_fin] at h2; omega

private lemma card_erase_zero_fin {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_erase_zero_erase_fin {m : ℕ} (hm : 2 ≤ m) {q : Fin m} (hq : q.val ≠ 0) :
    ((Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase q).card = m - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨fun h ↦ hq (congrArg Fin.val h), Finset.mem_univ q⟩), card_erase_zero_fin (by omega)]; omega

private lemma ncard_leaf_edge_set {m n : ℕ} (hm : 1 ≤ m) (j₁ j₂ : Fin n) :
    ({e : Sym2 (Fin m × Fin n) | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, j₁), (i, j₂))}).ncard =
      m - 1 := by
  let F : Finset (Fin m) := Finset.univ.erase ⟨0, hm⟩
  have hcard : (F.image (fun i : Fin m ↦ s((i, j₁), (i, j₂)))).card = F.card :=
    Finset.card_image_of_injective F fun i₁ i₂ hEq ↦ by
      rcases Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_left (i₁, j₁) (i₁, j₂)) with h | h <;>
        exact congrArg Prod.fst h
  have hset : {e : Sym2 (Fin m × Fin n) | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, j₁), (i, j₂))} =
      ↑(F.image fun i : Fin m ↦ s((i, j₁), (i, j₂))) := Set.ext fun e ↦ by
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, F,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨i, fun h ↦ hi (congrArg Fin.val h), he.symm⟩,
      fun ⟨i, hi, he⟩ ↦ ⟨i, fun h ↦ hi (Fin.ext h), he.symm⟩⟩
  rw [hset, Set.ncard_coe_finset, hcard, card_erase_zero_fin hm]

private lemma ncard_le_of_leaves_in_finset {m n : ℕ}
    {M A : Set (Sym2 (Fin m × Fin n))} (hM : (stackedBookGraph m n).IsInducedMatching M)
    (hAM : A ⊆ M) (F : Finset (Fin m)) (hmem : ∀ e ∈ A, ∃ i ∈ F, ∀ z ∈ e, z.1 = i)
    (himP : (SimpleGraph.pathGraph n).inducedMatchingNumber ≤ 1) :
    A.ncard ≤ F.card := by
  refine ncard_le_of_subset_biUnion F (fun i ↦ {e ∈ M | ∀ z ∈ e, z.1 = i}) (fun e heA ↦ ?_)
    fun i _ ↦ ?_
  · obtain ⟨i, hi, hz⟩ := hmem e heA; exact Set.mem_iUnion₂.mpr ⟨i, hi, hAM heA, hz⟩
  · refine (ncard_le_of_subset_image_embedding (leafPathEmbedding n i) hM
      (S := {e ∈ M | ∀ z ∈ e, z.1 = i}) (fun _ he ↦ he.1) fun u v huv ↦ ?_).trans himP
    have hu : u.1 = i := huv.2 u (Sym2.mem_mk_left u v)
    have hv : v.1 = i := huv.2 v (Sym2.mem_mk_right u v)
    exact ⟨⟨u.2, by rw [leafPathEmbedding_apply]; exact Prod.ext hu.symm rfl⟩,
      ⟨v.2, by rw [leafPathEmbedding_apply]; exact Prod.ext hv.symm rfl⟩⟩

private lemma ncard_le_of_centers_notMem {m n : ℕ} (hm : 1 ≤ m)
    {M A : Set (Sym2 (Fin m × Fin n))} (hM : (stackedBookGraph m n).IsInducedMatching M)
    (hAM : A ⊆ M) (hno : ∀ e ∈ A, ∀ j : Fin n, (⟨0, hm⟩, j) ∉ e)
    (himP : (SimpleGraph.pathGraph n).inducedMatchingNumber ≤ 1) :
    A.ncard ≤ m - 1 := by
  rw [← card_erase_zero_fin hm]
  refine ncard_le_of_leaves_in_finset hM hAM _ (fun e heA ↦ ?_) himP
  obtain ⟨i, hi0, hz, _⟩ :=
    exists_leaf_of_centers_notMem hm (hM.subset_edgeSet (hAM heA)) (hno e heA)
  exact ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), Finset.mem_univ i⟩, hz⟩

private lemma ncard_le_sub_two_of_leaf_excluded {m n : ℕ} (hm : 2 ≤ m)
    {M A : Set (Sym2 (Fin m × Fin n))} (hM : (stackedBookGraph m n).IsInducedMatching M)
    (hAM : A ⊆ M) (hno : ∀ e ∈ A, ∀ j : Fin n, (⟨0, by omega⟩, j) ∉ e) {q : Fin m} (hq : q.val ≠ 0)
    (hexcl : ∀ e ∈ A, ∀ j₁ j₂ : Fin n, (SimpleGraph.pathGraph n).Adj j₁ j₂ →
      e ≠ s((q, j₁), (q, j₂)))
    (himP : (SimpleGraph.pathGraph n).inducedMatchingNumber ≤ 1) :
    A.ncard ≤ m - 2 := by
  rw [← card_erase_zero_erase_fin hm hq]
  refine ncard_le_of_leaves_in_finset hM hAM _ (fun e heA ↦ ?_) himP
  obtain ⟨i, hi0, hz, j₁, j₂, heEq, hadjP⟩ :=
    exists_leaf_of_centers_notMem (by omega) (hM.subset_edgeSet (hAM heA)) (hno e heA)
  exact ⟨i, Finset.mem_erase.mpr ⟨fun hEq ↦ hexcl e heA j₁ j₂ hadjP (hEq ▸ heEq),
    Finset.mem_erase.mpr ⟨fun h ↦ hi0 (congrArg Fin.val h), Finset.mem_univ i⟩⟩, hz⟩

private lemma exists_col_zero_pendant {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {M : Set (Sym2 (Fin m × Fin n))} (hM : (stackedBookGraph m n).IsInducedMatching M)
    (hs0 : SimpleGraph.IsMatchingSaturated M (⟨0, hm⟩, ⟨0, by omega⟩))
    (hns1 : ¬ SimpleGraph.IsMatchingSaturated M (⟨0, hm⟩, ⟨1, by omega⟩)) :
    ∃ q : Fin m, q.val ≠ 0 ∧ s((⟨0, hm⟩, ⟨0, by omega⟩), (q, ⟨0, by omega⟩)) ∈ M := by
  let c₀ : Fin m × Fin n := (⟨0, hm⟩, ⟨0, by omega⟩)
  obtain ⟨e₀, he₀, hc₀⟩ := SimpleGraph.isMatchingSaturated_iff.mp hs0
  induction e₀ using Sym2.ind with
  | _ x y =>
    have hxy : (stackedBookGraph m n).Adj x y := hM.subset_edgeSet he₀
    have hstep : ∀ z : Fin m × Fin n, s(c₀, z) ∈ M → (stackedBookGraph m n).Adj c₀ z →
        ∃ q : Fin m, q.val ≠ 0 ∧ s(c₀, (q, ⟨0, by omega⟩)) ∈ M := fun z hzM hadj ↦ by
      rcases stackedBookGraph_adj.mp hadj with ⟨⟨hne, _⟩, hcol⟩ | ⟨hcol, hrow⟩
      · have hzEq : z = (z.1, ⟨0, by omega⟩) := Prod.ext rfl hcol.symm
        exact ⟨z.1, fun hz0 ↦ hne (Fin.ext hz0.symm), hzEq ▸ hzM⟩
      · have hz2 : z = (⟨0, hm⟩, ⟨1, by omega⟩) :=
          Prod.ext hrow.symm (Fin.ext (by dsimp [c₀] at hcol ⊢; omega))
        exact False.elim (hns1 (SimpleGraph.isMatchingSaturated_iff.mpr
          ⟨s(c₀, z), hzM, hz2 ▸ Sym2.mem_mk_right c₀ z⟩))
    rcases Sym2.mem_iff.mp hc₀ with rfl | rfl
    · exact hstep y he₀ hxy
    · exact hstep x (Sym2.eq_swap ▸ he₀) hxy.symm

/-! ### 2. Central Vertices and Induced Matching Number of `G_{m,2}` -/

/-- If either central vertex `(0, 0)` or `(0, 1)` of `stackedBookGraph m 2` (`1 ≤ m`) is saturated
by an induced matching `M`, then `M` has cardinality at most `1`. -/
theorem ncard_le_one_of_center_saturated_two {m : ℕ} (hm : 1 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 2))} (hM : (stackedBookGraph m 2).IsInducedMatching M)
    (hsat : SimpleGraph.IsMatchingSaturated M (⟨0, hm⟩, 0) ∨
      SimpleGraph.IsMatchingSaturated M (⟨0, hm⟩, 1)) :
    M.ncard ≤ 1 := by
  rcases hsat with h | h <;> exact (ncard_eq_one_of_dominating_center_saturated hm
    (fun j ↦ by fin_cases j <;> simp [pathGraph_adj]) hM h).le

private def pathFiveFun {m : ℕ} (hm : 3 ≤ m) : Fin 5 → Fin m × Fin 2
  | 0 => (⟨1, by omega⟩, 1) | 1 => (⟨1, by omega⟩, 0) | 2 => (⟨0, by omega⟩, 0)
  | 3 => (⟨2, by omega⟩, 0) | 4 => (⟨2, by omega⟩, 1)

private def pathFiveEmbeddingTwo {m : ℕ} (hm : 3 ≤ m) :
    pathGraph 5 ↪g stackedBookGraph m 2 where
  toFun := pathFiveFun hm
  inj' i j hEq := by
    fin_cases i <;> fin_cases j <;> simp_all [pathFiveFun, Prod.ext_iff, Fin.ext_iff]
  map_rel_iff' {i j} := by
    change (stackedBookGraph m 2).Adj (pathFiveFun hm i) (pathFiveFun hm j) ↔ (pathGraph 5).Adj i j
    fin_cases i <;> fin_cases j <;>
      simp [pathFiveFun, stackedBookGraph_adj, pathGraph_adj, Fin.ext_iff]

/-- For `3 ≤ m`, every maximum induced matching of `stackedBookGraph m 2` leaves both central
vertices `(0, 0)` and `(0, 1)` unsaturated. -/
theorem centers_unsaturated_of_isMaximumInducedMatching_two {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 2))}
    (hM : (stackedBookGraph m 2).IsMaximumInducedMatching M) :
    ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 0) ∧
      ¬ SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 1) := by
  obtain ⟨hM_ind, hcard⟩ := isMaximumInducedMatching_iff_ncard_eq.mp hM
  have him2 : 2 ≤ (stackedBookGraph m 2).inducedMatchingNumber := by
    have hle := (pathFiveEmbeddingTwo hm).inducedMatchingNumber_le
    rwa [inducedMatchingNumber_pathGraph_five] at hle
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have := ncard_le_one_of_center_saturated_two (by omega) hM_ind (Or.inl h0); omega
  · have := ncard_le_one_of_center_saturated_two (by omega) hM_ind (Or.inr h1); omega

private lemma isInducedMatching_leafHorizontalEdgesTwo (m : ℕ) :
    (stackedBookGraph m 2).IsInducedMatching
      {e | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, 0), (i, 1))} := by
  refine isInducedMatching_iff.mpr ⟨fun _ ⟨_, _, he⟩ ↦
    he ▸ stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩), ?_⟩
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ hne x hx y hy
  have hne_i : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
  have hx1 : x.1 = i₁ := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
  have hy1 : y.1 = i₂ := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
  refine ⟨fun hEq ↦ hne_i (hx1.symm.trans ((congrArg Prod.fst hEq).trans hy1)), fun hadj ↦ ?_⟩
  rcases stackedBookGraph_adj.mp hadj with ⟨⟨_, h0⟩, _⟩ | ⟨_, hEq1⟩
  · rw [hx1, hy1] at h0; exact h0.elim hi₁ hi₂
  · exact hne_i (hx1.symm.trans (hEq1.trans hy1))

/-- For `2 ≤ m`, the two-page stacked-book graph `stackedBookGraph m 2` has induced matching number
`m - 1`. -/
theorem inducedMatchingNumber_stackedBookGraph_two {m : ℕ} (hm : 2 ≤ m) :
    (stackedBookGraph m 2).inducedMatchingNumber = m - 1 := by
  apply le_antisymm
  · rw [inducedMatchingNumber_le_iff]; intro M hM
    by_cases hsat : IsMatchingSaturated M (⟨0, by omega⟩, 0) ∨
        IsMatchingSaturated M (⟨0, by omega⟩, 1)
    · have := ncard_le_one_of_center_saturated_two (by omega) hM hsat; omega
    · push Not at hsat
      refine ncard_le_of_centers_notMem (by omega) hM Set.Subset.rfl
        (fun e he j hc ↦ ?_) (im_pathGraph_le_one (by decide))
      fin_cases j
      · exact hsat.1 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
      · exact hsat.2 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
  · rw [← ncard_leaf_edge_set (by omega : 1 ≤ m) (0 : Fin 2) 1]
    exact (isInducedMatching_leafHorizontalEdgesTwo m).ncard_le_inducedMatchingNumber

/-- On `stackedBookGraph 3 2`, the induced matching number is `2` and every maximum induced
matching leaves both central vertices `(0, 0)` and `(0, 1)` unsaturated. -/
theorem lem1_double_negation_counterexample :
    (stackedBookGraph 3 2).inducedMatchingNumber = 2 ∧
      ∀ M, (stackedBookGraph 3 2).IsMaximumInducedMatching M →
        ¬ SimpleGraph.IsMatchingSaturated M (0, 0) ∧
          ¬ SimpleGraph.IsMatchingSaturated M (0, 1) :=
  ⟨inducedMatchingNumber_stackedBookGraph_two (by decide),
    fun _ hM ↦ centers_unsaturated_of_isMaximumInducedMatching_two (by decide) hM⟩

/-! ### 3. Middle Center Exclusion and Induced Matching Number of `G_{m,3}` -/

/-- If the middle central vertex `(0, 1)` of `stackedBookGraph m 3` (`1 ≤ m`) is saturated by an
induced matching `M`, then `M` has cardinality `1`. -/
theorem ncard_eq_one_of_middle_center_saturated_three {m : ℕ} (hm : 1 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 3))} (hM : (stackedBookGraph m 3).IsInducedMatching M)
    (hsat : SimpleGraph.IsMatchingSaturated M (⟨0, hm⟩, 1)) :
    M.ncard = 1 :=
  ncard_eq_one_of_dominating_center_saturated hm
    (fun j ↦ by fin_cases j <;> simp [pathGraph_adj]) hM hsat

/-- For `3 ≤ m`, no induced matching of `stackedBookGraph m 3` that saturates the middle central
vertex `(0, 1)` can be a maximum induced matching. -/
theorem not_isMaximumInducedMatching_of_middle_center_saturated_three {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 3))} (hM : (stackedBookGraph m 3).IsInducedMatching M)
    (hsat : SimpleGraph.IsMatchingSaturated M (⟨0, by omega⟩, 1)) :
    ¬ (stackedBookGraph m 3).IsMaximumInducedMatching M := by
  intro hmax
  obtain ⟨_, hcard⟩ := isMaximumInducedMatching_iff_ncard_eq.mp hmax
  have h1 := ncard_eq_one_of_middle_center_saturated_three (by omega) hM hsat
  have hle := (columnSliceEmbedding m 0 (by decide : 0 + 2 ≤ 3)).inducedMatchingNumber_le
  rw [inducedMatchingNumber_stackedBookGraph_two (by omega)] at hle; omega

private lemma ncard_le_of_left_center_saturated_three {m : ℕ} (hm : 3 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 3))} (hM : (stackedBookGraph m 3).IsInducedMatching M)
    (hsat0 : IsMatchingSaturated M (⟨0, by omega⟩, 0))
    (hns1 : ¬ IsMatchingSaturated M (⟨0, by omega⟩, 1))
    (hns2 : ¬ IsMatchingSaturated M (⟨0, by omega⟩, 2)) :
    M.ncard ≤ m - 1 := by
  obtain ⟨q, hq, he₀⟩ := exists_col_zero_pendant (by omega) (by decide) hM hsat0 hns1
  let e₀ : Sym2 (Fin m × Fin 3) := s((⟨0, by omega⟩, 0), (q, 0))
  have hdiff_le : (M \ {e₀}).ncard ≤ m - 2 :=
    ncard_le_sub_two_of_leaf_excluded (by omega) hM Set.sdiff_subset
      (fun e ⟨he, hne_s⟩ j hc ↦ by
        fin_cases j
        · exact snd_ne_of_center_mem (by omega) hM he₀ he (fun h ↦ hne_s h)
            (Sym2.mem_mk_left _ _) hc rfl
        · exact hns1 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
        · exact hns2 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩))
      hq
      (fun e ⟨he, hne_s⟩ j₁ j₂ hadjP heEq ↦ by
        have h1 : (q, (1 : Fin 3)) ∈ e := by
          rw [heEq]; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [pathGraph_adj]
        exact (not_mem_and_not_adj_of_mem hM he₀ he (fun h ↦ hne_s h)
          (Sym2.mem_mk_right _ _) h1).2 (stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)))
      (im_pathGraph_le_one (by decide))
  have htot := Set.ncard_le_ncard_sdiff_add_ncard M {e₀}
  rw [Set.ncard_singleton] at htot; omega

/-- For `3 ≤ m`, the three-page stacked-book graph `stackedBookGraph m 3` has induced matching
number `m - 1`. -/
theorem inducedMatchingNumber_stackedBookGraph_three {m : ℕ} (hm : 3 ≤ m) :
    (stackedBookGraph m 3).inducedMatchingNumber = m - 1 := by
  apply le_antisymm
  · rw [inducedMatchingNumber_le_iff]; intro M hM
    let c (j : Fin 3) : Fin m × Fin 3 := (⟨0, by omega⟩, j)
    by_cases hs1 : IsMatchingSaturated M (c 1)
    · have := ncard_eq_one_of_middle_center_saturated_three (by omega) hM hs1; omega
    · by_cases hs0 : IsMatchingSaturated M (c 0)
      · by_cases hs2 : IsMatchingSaturated M (c 2)
        · obtain ⟨e₀, he₀, hc₀⟩ := isMatchingSaturated_iff.mp hs0
          obtain ⟨e₂, he₂, hc₂⟩ := isMatchingSaturated_iff.mp hs2
          have hsub : M ⊆ {e₀, e₂} := fun e he ↦ by
            by_contra hnot
            have hne0 : e ≠ e₀ := fun h ↦ hnot (Or.inl h)
            have hne2 : e ≠ e₂ := fun h ↦ hnot (Or.inr (Set.mem_singleton_iff.mpr h))
            obtain ⟨_, _, _, j₁, j₂, rfl, _⟩ :=
              exists_leaf_of_centers_notMem (by omega) (hM.subset_edgeSet he) fun j hc ↦ by
                fin_cases j
                · exact snd_ne_of_center_mem (by omega) hM he₀ he hne0 hc₀ hc rfl
                · exact hs1 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
                · exact snd_ne_of_center_mem (by omega) hM he₂ he hne2 hc₂ hc rfl
            have hj₁0 := snd_ne_of_center_mem (by omega) hM he₀ he hne0 hc₀ (Sym2.mem_mk_left _ _)
            have hj₁2 := snd_ne_of_center_mem (by omega) hM he₂ he hne2 hc₂ (Sym2.mem_mk_left _ _)
            have hj₂0 := snd_ne_of_center_mem (by omega) hM he₀ he hne0 hc₀ (Sym2.mem_mk_right _ _)
            have hj₂2 := snd_ne_of_center_mem (by omega) hM he₂ he hne2 hc₂ (Sym2.mem_mk_right _ _)
            fin_cases j₁ <;> fin_cases j₂ <;> simp_all
          have hpair := Set.ncard_insert_le e₀ ({e₂} : Set (Sym2 (Fin m × Fin 3)))
          rw [Set.ncard_singleton] at hpair
          have := (Set.ncard_le_ncard hsub).trans hpair; omega
        · exact ncard_le_of_left_center_saturated_three hm hM hs0 hs1 hs2
      · by_cases hs2 : IsMatchingSaturated M (c 2)
        · rw [← Set.ncard_image_of_injective M (Sym2.map.injective (columnRevIso m 3).injective)]
          exact ncard_le_of_left_center_saturated_three hm (hM.of_iso (columnRevIso m 3))
            (isMatchingSaturated_image_columnRevIso.mpr hs2)
            (isMatchingSaturated_image_columnRevIso.not.mpr hs1)
            (isMatchingSaturated_image_columnRevIso.not.mpr hs0)
        · refine ncard_le_of_centers_notMem (by omega) hM Set.Subset.rfl
            (fun e he j hc ↦ ?_) (im_pathGraph_le_one (by decide))
          fin_cases j
          · exact hs0 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
          · exact hs1 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
          · exact hs2 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
  · have hle := (columnSliceEmbedding m 0 (by decide : 0 + 2 ≤ 3)).inducedMatchingNumber_le
    rwa [inducedMatchingNumber_stackedBookGraph_two (by omega)] at hle

/-! ### 4. Middle Leaf Edge Set and Induced Matching Number of `G_{m,4}` -/

/-- The set of middle horizontal leaf edges `{s((i, 1), (i, 2)) | i ≠ 0}` joining corresponding
leaves of the second and third factor stars of `stackedBookGraph m 4`. -/
def middleLeafEdgesFour (m : ℕ) : Set (Sym2 (Fin m × Fin 4)) :=
  {e | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, 1), (i, 2))}

/-- Definitional expansion of `middleLeafEdgesFour`. -/
lemma middleLeafEdgesFour_def (m : ℕ) :
    middleLeafEdgesFour m = {e | ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, 1), (i, 2))} := (rfl)

/-- Membership criterion for `middleLeafEdgesFour`. -/
@[simp]
theorem mem_middleLeafEdgesFour_iff {m : ℕ} {e : Sym2 (Fin m × Fin 4)} :
    e ∈ middleLeafEdgesFour m ↔ ∃ i : Fin m, i.val ≠ 0 ∧ e = s((i, 1), (i, 2)) := Iff.rfl

/-- For `1 ≤ m`, `middleLeafEdgesFour m` has cardinality `m - 1`. -/
theorem ncard_middleLeafEdgesFour {m : ℕ} (hm : 1 ≤ m) :
    (middleLeafEdgesFour m).ncard = m - 1 := ncard_leaf_edge_set hm 1 2

private lemma blocked_by_middleLeafEdgesFour {m : ℕ} (hm : 2 ≤ m) (z : Fin m × Fin 4)
    (hz0 : z ≠ (⟨0, by omega⟩, 0)) (hz3 : z ≠ (⟨0, by omega⟩, 3)) :
    ∃ e₀ ∈ middleLeafEdgesFour m, ∃ w ∈ e₀, z = w ∨ (stackedBookGraph m 4).Adj w z := by
  let l₁ : Fin m := ⟨1, by omega⟩
  have hl₁ : l₁.val ≠ 0 := by simp [l₁]
  have hmid : ∀ (i : Fin m) (j : Fin 4), (j = 1 ∨ j = 2) →
      ∃ e₀ ∈ middleLeafEdgesFour m, ∃ w ∈ e₀, (i, j) = w ∨ (stackedBookGraph m 4).Adj w (i, j) := by
    intro i j hj; by_cases hi : i.val = 0
    · refine ⟨s((l₁, 1), (l₁, 2)), ⟨l₁, hl₁, rfl⟩, (l₁, j), ?_, Or.inr (stackedBookGraph_adj.mpr
        (Or.inl ⟨⟨fun h ↦ hl₁ ((congrArg Fin.val h).trans hi), Or.inr hi⟩, rfl⟩))⟩
      rcases hj with rfl | rfl; exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
    · refine ⟨s((i, 1), (i, 2)), ⟨i, hi, rfl⟩, (i, j), ?_, Or.inl rfl⟩
      rcases hj with rfl | rfl; exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  rcases z with ⟨z₁, z₂⟩; fin_cases z₂
  · exact ⟨s((z₁, 1), (z₁, 2)), ⟨z₁, fun h ↦ hz0 (Prod.ext (Fin.ext h) rfl), rfl⟩, (z₁, 1),
      Sym2.mem_mk_left _ _, Or.inr (stackedBookGraph_adj.mpr (Or.inr ⟨Or.inr rfl, rfl⟩))⟩
  · exact hmid z₁ 1 (Or.inl rfl)
  · exact hmid z₁ 2 (Or.inr rfl)
  · exact ⟨s((z₁, 1), (z₁, 2)), ⟨z₁, fun h ↦ hz3 (Prod.ext (Fin.ext h) rfl), rfl⟩, (z₁, 2),
      Sym2.mem_mk_right _ _, Or.inr (stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩))⟩

/-- For `2 ≤ m`, any induced matching `M` of `stackedBookGraph m 4` containing
`middleLeafEdgesFour m` is equal to `middleLeafEdgesFour m`. -/
theorem eq_middleLeafEdgesFour_of_subset {m : ℕ} (hm : 2 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 4))} (hM : (stackedBookGraph m 4).IsInducedMatching M)
    (hsub : middleLeafEdgesFour m ⊆ M) :
    M = middleLeafEdgesFour m := by
  refine eq_of_subset_of_edge_blocked hM hsub fun x y hadj ↦ ?_
  by_cases hx : x ≠ (⟨0, by omega⟩, 0) ∧ x ≠ (⟨0, by omega⟩, 3)
  · obtain ⟨e₀, he₀, w, hw, hhit⟩ := blocked_by_middleLeafEdgesFour hm x hx.1 hx.2
    exact ⟨e₀, he₀, w, hw, hhit.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)⟩
  · by_cases hy : y ≠ (⟨0, by omega⟩, 0) ∧ y ≠ (⟨0, by omega⟩, 3)
    · obtain ⟨e₀, he₀, w, hw, hhit⟩ := blocked_by_middleLeafEdgesFour hm y hy.1 hy.2
      exact ⟨e₀, he₀, w, hw, hhit.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)⟩
    · have hx' : x = (⟨0, by omega⟩, 0) ∨ x = (⟨0, by omega⟩, 3) := by tauto
      have hy' : y = (⟨0, by omega⟩, 0) ∨ y = (⟨0, by omega⟩, 3) := by tauto
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        simp [stackedBookGraph_adj] at hadj

/-- For `2 ≤ m`, no induced matching `M` of `stackedBookGraph m 4` of cardinality at least `m` can
contain `middleLeafEdgesFour m`. -/
theorem not_middleLeafEdgesFour_subset_of_ncard_ge {m : ℕ} (hm : 2 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 4))} (hM : (stackedBookGraph m 4).IsInducedMatching M)
    (hcard : m ≤ M.ncard) :
    ¬ middleLeafEdgesFour m ⊆ M := fun hsub ↦ by
  rw [eq_middleLeafEdgesFour_of_subset hm hM hsub, ncard_middleLeafEdgesFour (by omega)] at hcard
  omega

/-- For `2 ≤ m`, if `m ≤ (stackedBookGraph m 4).inducedMatchingNumber`, then no maximum induced
matching of `stackedBookGraph m 4` contains `middleLeafEdgesFour m`. -/
theorem not_middleLeafEdgesFour_subset_of_isMaximumInducedMatching {m : ℕ} (hm : 2 ≤ m)
    (him : m ≤ (stackedBookGraph m 4).inducedMatchingNumber)
    {M : Set (Sym2 (Fin m × Fin 4))} (hM : (stackedBookGraph m 4).IsMaximumInducedMatching M) :
    ¬ middleLeafEdgesFour m ⊆ M := by
  obtain ⟨hM', hcard⟩ := isMaximumInducedMatching_iff_ncard_eq.mp hM
  exact not_middleLeafEdgesFour_subset_of_ncard_ge hm hM' (hcard ▸ him)

private def witnessEdgeFour {m : ℕ} (hm : 2 ≤ m) (k : Fin m) : Sym2 (Fin m × Fin 4) :=
  if k.val = 0 then s((⟨0, by omega⟩, 0), (⟨1, hm⟩, 0))
  else if k.val = 1 then s((⟨0, by omega⟩, 3), (⟨1, hm⟩, 3)) else s((k, 1), (k, 2))

private lemma mem_witnessEdgeFour {m : ℕ} (hm : 2 ≤ m) {k : Fin m} {z : Fin m × Fin 4}
    (hz : z ∈ witnessEdgeFour hm k) :
    (k.val = 0 ∧ z.1.val ≤ 1 ∧ z.2.val = 0) ∨ (k.val = 1 ∧ z.1.val ≤ 1 ∧ z.2.val = 3) ∨
      (2 ≤ k.val ∧ z.1 = k ∧ (z.2.val = 1 ∨ z.2.val = 2)) := by
  dsimp [witnessEdgeFour] at hz; split_ifs at hz with hk0 hk1
  · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Or.inl ⟨hk0, by simp, rfl⟩
  · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Or.inr (Or.inl ⟨hk1, by simp, rfl⟩)
  · exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ Or.inr (Or.inr ⟨by omega, rfl, Or.inl rfl⟩))
      (fun h ↦ h ▸ Or.inr (Or.inr ⟨by omega, rfl, Or.inr rfl⟩))

private lemma le_inducedMatchingNumber_stackedBookGraph_four {m : ℕ} (hm : 2 ≤ m) :
    m ≤ (stackedBookGraph m 4).inducedMatchingNumber := by
  let g := witnessEdgeFour hm
  have hg_inj : Function.Injective g := fun k₁ k₂ hEq ↦ by
    have hz1 : (g k₁).out.1 ∈ g k₁ := Sym2.out_fst_mem _
    have hz2 : (g k₁).out.1 ∈ g k₂ := hEq ▸ hz1
    rcases mem_witnessEdgeFour hm hz1 with ⟨hk₁, _, hc₁⟩ | ⟨hk₁, _, hc₁⟩ | ⟨_, hr₁, hc₁⟩ <;>
      rcases mem_witnessEdgeFour hm hz2 with ⟨hk₂, _, hc₂⟩ | ⟨hk₂, _, hc₂⟩ | ⟨_, hr₂, hc₂⟩ <;>
      exact Fin.ext (by simp_all)
  have hM₀ : (stackedBookGraph m 4).IsInducedMatching (Set.range g) := by
    refine SimpleGraph.isInducedMatching_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; dsimp [g, witnessEdgeFour]; split_ifs
      · exact stackedBookGraph_adj.mpr (Or.inl ⟨⟨by simp [Fin.ext_iff], Or.inl rfl⟩, rfl⟩)
      · exact stackedBookGraph_adj.mpr (Or.inl ⟨⟨by simp [Fin.ext_iff], Or.inl rfl⟩, rfl⟩)
      · exact stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne x hx y hy
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg g h)
      have hsep : (x.1 ≠ y.1 ∧ x.2.val ≠ y.2.val) ∨ (x.1 ≠ y.1 ∧ x.1.val ≠ 0 ∧ y.1.val ≠ 0) ∨
          (x.2.val + 2 ≤ y.2.val ∨ y.2.val + 2 ≤ x.2.val) →
          x ≠ y ∧ ¬ (stackedBookGraph m 4).Adj x y := by
        rintro (⟨h1, h2⟩ | ⟨h1, hx0, hy0⟩ | hgap)
        · exact ⟨fun h ↦ h1 (congrArg Prod.fst h), fun hadj ↦
            (stackedBookGraph_adj.mp hadj).elim (fun hc ↦ h2 (congrArg Fin.val hc.2))
              (fun hr ↦ h1 hr.2)⟩
        · exact ⟨fun h ↦ h1 (congrArg Prod.fst h), fun hadj ↦
            (stackedBookGraph_adj.mp hadj).elim (fun hc ↦ hc.1.2.elim hx0 hy0) (fun hr ↦ h1 hr.2)⟩
        · exact ⟨fun h ↦ by have := congrArg (Fin.val ∘ Prod.snd) h; dsimp at this; omega,
            fun hadj ↦ (stackedBookGraph_adj.mp hadj).elim
              (fun hc ↦ by have := congrArg Fin.val hc.2; omega) (fun hr ↦ by omega)⟩
      rcases mem_witnessEdgeFour hm hx with
          ⟨hk₁, hx1, hx2⟩ | ⟨hk₁, hx1, hx2⟩ | ⟨hk₁, hx1, hx2⟩ <;>
        rcases mem_witnessEdgeFour hm hy with
          ⟨hk₂, hy1, hy2⟩ | ⟨hk₂, hy1, hy2⟩ | ⟨hk₂, hy1, hy2⟩ <;>
        first
        | exact absurd (Fin.ext (by omega)) hk_ne
        | exact hsep (Or.inr (Or.inr (by omega)))
        | exact hsep (Or.inl ⟨fun h ↦ by subst_vars; have := congrArg Fin.val h; omega, by omega⟩)
        | exact hsep (Or.inr (Or.inl ⟨by rw [hx1, hy1]; exact hk_ne,
            by rw [hx1]; omega, by rw [hy1]; omega⟩))
  have hcard : (Set.range g).ncard = m := by
    rw [Set.ncard_range_of_injective hg_inj, Nat.card_fin]
  calc m = (Set.range g).ncard := hcard.symm
    _ ≤ (stackedBookGraph m 4).inducedMatchingNumber := hM₀.ncard_le_inducedMatchingNumber

private lemma ncard_le_of_second_center_saturated_four {m : ℕ} (hm : 2 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 4))} (hM : (stackedBookGraph m 4).IsInducedMatching M)
    (hsat : IsMatchingSaturated M (⟨0, by omega⟩, 1)) :
    M.ncard ≤ m := by
  obtain ⟨e₀, he₀, hc₁⟩ := isMatchingSaturated_iff.mp hsat
  have hcol_ge2 : ∀ {u v : Fin m × Fin 4}, s(u, v) ∈ M → s(u, v) ≠ e₀ → 2 ≤ u.2.val := by
    rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ he hne
    have hadj : (stackedBookGraph m 4).Adj (u₁, u₂) (v₁, v₂) := hM.subset_edgeSet he
    have hu_not1 : u₂ ≠ 1 :=
      snd_ne_of_center_mem (by omega) hM he₀ he hne hc₁ (Sym2.mem_mk_left _ _)
    have hv_not1 : v₂ ≠ 1 :=
      snd_ne_of_center_mem (by omega) hM he₀ he hne hc₁ (Sym2.mem_mk_right _ _)
    have hu := not_mem_and_not_adj_of_mem hM he₀ he hne hc₁ (Sym2.mem_mk_left _ _)
    have hv := not_mem_and_not_adj_of_mem hM he₀ he hne hc₁ (Sym2.mem_mk_right _ _)
    have hu_not0 : u₂ ≠ 0 := fun hu2 ↦ by
      have hu1_ne0 : u₁.val ≠ 0 := fun hu1 ↦ hu.2 (stackedBookGraph_adj.mpr
        (Or.inr ⟨Or.inr (by simp [hu2]), Fin.ext hu1.symm⟩))
      rcases stackedBookGraph_adj.mp hadj with ⟨⟨_, h0⟩, hcol⟩ | ⟨hcol, _⟩
      · dsimp at h0 hcol; have hv2 : v₂ = 0 := hcol.symm.trans hu2
        exact hv.2 (stackedBookGraph_adj.mpr
          (Or.inr ⟨Or.inr (by simp [hv2]), Fin.ext (h0.resolve_left hu1_ne0).symm⟩))
      · dsimp at hcol; subst hu2; exact hv_not1 (Fin.ext (by simp at hcol; omega))
    fin_cases u₂ <;> simp_all
  have hslice : (M \ {e₀}).ncard ≤ (stackedBookGraph m 2).inducedMatchingNumber := by
    refine ncard_le_of_subset_image_embedding
      (columnSliceEmbedding m 2 (by decide : 2 + 2 ≤ 4)) hM Set.sdiff_subset
      fun x y ⟨he, hne_s⟩ ↦ ?_
    have hne : s(x, y) ≠ e₀ := fun h ↦ hne_s h
    have hx_ge := hcol_ge2 he hne; have hy_ge := hcol_ge2 (Sym2.eq_swap ▸ he) (Sym2.eq_swap ▸ hne)
    exact ⟨⟨(x.1, ⟨x.2.val - 2, by omega⟩),
        by rw [columnSliceEmbedding_apply]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))⟩,
      ⟨(y.1, ⟨y.2.val - 2, by omega⟩),
        by rw [columnSliceEmbedding_apply]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))⟩⟩
  rw [inducedMatchingNumber_stackedBookGraph_two hm] at hslice
  have htot := Set.ncard_le_ncard_sdiff_add_ncard M {e₀}
  rw [Set.ncard_singleton] at htot; omega

private lemma ncard_le_of_first_three_centers_unsaturated_four {m : ℕ} (hm : 2 ≤ m)
    {M : Set (Sym2 (Fin m × Fin 4))} (hM : (stackedBookGraph m 4).IsInducedMatching M)
    (hns0 : ¬ IsMatchingSaturated M (⟨0, by omega⟩, 0))
    (hns1 : ¬ IsMatchingSaturated M (⟨0, by omega⟩, 1))
    (hns2 : ¬ IsMatchingSaturated M (⟨0, by omega⟩, 2)) :
    M.ncard ≤ m := by
  let P₃ : Set (Sym2 (Fin m × Fin 4)) := {e ∈ M | (⟨0, by omega⟩, 3) ∈ e}
  have hP₃_le : P₃.ncard ≤ 1 := by
    rw [Set.ncard_le_one]; intro e₁ ⟨he₁, hc₁⟩ e₂ ⟨he₂, hc₂⟩
    by_contra hne; exact hM.not_mem_of_ne he₁ he₂ hne hc₁ hc₂
  have hdiff_le : (M \ P₃).ncard ≤ m - 1 :=
    ncard_le_of_centers_notMem (by omega) hM Set.sdiff_subset (fun e ⟨he, hnotP₃⟩ j hc ↦ by
      fin_cases j
      · exact hns0 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
      · exact hns1 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
      · exact hns2 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
      · exact hnotP₃ ⟨he, hc⟩)
      inducedMatchingNumber_pathGraph_four.le
  have htot := Set.ncard_le_ncard_sdiff_add_ncard M P₃; omega

/-- For `2 ≤ m`, the four-page stacked-book graph `stackedBookGraph m 4` has induced matching
number `m`. -/
theorem inducedMatchingNumber_stackedBookGraph_four {m : ℕ} (hm : 2 ≤ m) :
    (stackedBookGraph m 4).inducedMatchingNumber = m := by
  apply le_antisymm
  · rw [inducedMatchingNumber_le_iff]; intro M hM
    let c (j : Fin 4) : Fin m × Fin 4 := (⟨0, by omega⟩, j)
    by_cases hs1 : IsMatchingSaturated M (c 1)
    · exact ncard_le_of_second_center_saturated_four hm hM hs1
    · by_cases hs2 : IsMatchingSaturated M (c 2)
      · rw [← Set.ncard_image_of_injective M (Sym2.map.injective (columnRevIso m 4).injective)]
        exact ncard_le_of_second_center_saturated_four hm (hM.of_iso (columnRevIso m 4))
          (isMatchingSaturated_image_columnRevIso.mpr hs2)
      · by_cases hs0 : IsMatchingSaturated M (c 0)
        · by_cases hs3 : IsMatchingSaturated M (c 3)
          · obtain ⟨q₀, hq₀, he₀⟩ := exists_col_zero_pendant (by omega) (by decide) hM hs0 hs1
            obtain ⟨e₃, he₃, hc₃⟩ := isMatchingSaturated_iff.mp hs3
            let e₀ : Sym2 (Fin m × Fin 4) := s(c 0, (q₀, 0))
            have hdiff_le : (M \ {e₀, e₃}).ncard ≤ m - 2 :=
              ncard_le_sub_two_of_leaf_excluded hm hM Set.sdiff_subset
                (fun e ⟨he, hnot_p⟩ j hc ↦ by
                  fin_cases j
                  · exact hM.not_mem_of_ne he₀ he (fun h ↦ hnot_p (Or.inl h.symm))
                      (Sym2.mem_mk_left _ _) hc
                  · exact hs1 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
                  · exact hs2 (isMatchingSaturated_iff.mpr ⟨e, he, hc⟩)
                  · exact hM.not_mem_of_ne he₃ he
                      (fun h ↦ hnot_p (Or.inr (Set.mem_singleton_iff.mpr h.symm))) hc₃ hc)
                hq₀
                (fun e ⟨he, hnot_p⟩ j₁ j₂ hadjP heEq ↦ by
                  have hne0 : e ≠ e₀ := fun h ↦ hnot_p (Or.inl h)
                  have hne3 : e ≠ e₃ := fun h ↦ hnot_p (Or.inr (Set.mem_singleton_iff.mpr h))
                  have h13 : (q₀, (1 : Fin 4)) ∈ e ∨ (q₀, (3 : Fin 4)) ∈ e := by
                    rw [heEq]; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [pathGraph_adj]
                  rcases h13 with h1 | h3
                  · exact (not_mem_and_not_adj_of_mem hM he₀ he hne0 (Sym2.mem_mk_right _ _) h1).2
                      (stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩))
                  · exact (not_mem_and_not_adj_of_mem hM he₃ he hne3 hc₃ h3).2
                      (stackedBookGraph_adj.mpr
                        (Or.inl ⟨⟨fun h ↦ hq₀ (congrArg Fin.val h).symm, Or.inl rfl⟩, rfl⟩)))
                inducedMatchingNumber_pathGraph_four.le
            have hpair := Set.ncard_insert_le e₀ ({e₃} : Set (Sym2 (Fin m × Fin 4)))
            rw [Set.ncard_singleton] at hpair
            have htot := Set.ncard_le_ncard_sdiff_add_ncard M {e₀, e₃}; omega
          · rw [← Set.ncard_image_of_injective M (Sym2.map.injective (columnRevIso m 4).injective)]
            exact ncard_le_of_first_three_centers_unsaturated_four hm
              (hM.of_iso (columnRevIso m 4))
              (isMatchingSaturated_image_columnRevIso.not.mpr hs3)
              (isMatchingSaturated_image_columnRevIso.not.mpr hs2)
              (isMatchingSaturated_image_columnRevIso.not.mpr hs1)
        · exact ncard_le_of_first_three_centers_unsaturated_four hm hM hs0 hs1 hs2
  · exact le_inducedMatchingNumber_stackedBookGraph_four hm

/-- On `stackedBookGraph 3 4`, the induced matching number is `3` and there exists a maximum
induced matching `M` saturating both `(0, 0)` and `(0, 1)`. -/
theorem lem1_general_n_counterexample :
    (stackedBookGraph 3 4).inducedMatchingNumber = 3 ∧
      ∃ M, (stackedBookGraph 3 4).IsMaximumInducedMatching M ∧
        SimpleGraph.IsMatchingSaturated M (0, 0) ∧
        SimpleGraph.IsMatchingSaturated M (0, 1) := by
  have him : (stackedBookGraph 3 4).inducedMatchingNumber = 3 :=
    inducedMatchingNumber_stackedBookGraph_four (by decide)
  let e₁ : Sym2 (Fin 3 × Fin 4) := s((0, 0), (0, 1))
  let M : Set (Sym2 (Fin 3 × Fin 4)) := {e₁, s((1, 2), (1, 3)), s((2, 2), (2, 3))}
  have hM : (stackedBookGraph 3 4).IsInducedMatching M := by
    refine isInducedMatching_iff.mpr ⟨fun e he ↦ ?_, fun a ha b hb hne x hx y hy ↦ ?_⟩
    · simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> exact stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
    · simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl hne |
          (rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy with rfl | rfl <;> simp [stackedBookGraph_adj])
  have hcard : M.ncard = 3 := by
    dsimp [M]; rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  exact ⟨him, M, isMaximumInducedMatching_iff_ncard_eq.mpr ⟨hM, hcard.trans him.symm⟩,
    isMatchingSaturated_iff.mpr ⟨e₁, Set.mem_insert _ _, Sym2.mem_mk_left _ _⟩,
    isMatchingSaturated_iff.mpr ⟨e₁, Set.mem_insert _ _, Sym2.mem_mk_right _ _⟩⟩

end Papers.arxiv_2209_10855
