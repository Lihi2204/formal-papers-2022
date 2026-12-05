module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Péter Frankl, "Turán graphs with
   bounded matching number", arXiv:2210.15076, https://arxiv.org/abs/2210.15076, DOI:
   https://doi.org/10.1016/j.jctb.2023.12.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15076.ZykovSymmetrization

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Odd-Component Merging Surgery and Sum-of-Squares Reduction

This module formalizes the two-vertex component-merging surgery and sum-of-squares maximality
reduction (`\label{l21}`, lines 169–243) of Noga Alon and Péter Frankl, *Turán graphs with bounded
matching number* (`arXiv:2210.15076`):

1. **Two-vertex component-merging surgery (`exists_larger_sum_sq_of_three_le_second`)**: given an
   edge-maximal graph `G` with `cliqueNum ≤ k`, `maxMatchingSize ≤ s`, and an antitone odd component
   decomposition `(B, A)` of `G - B` with `#B + ∑ i, (#(A i) - 1) / 2 ≤ s` and `3 ≤ #(A ⟨1, hm⟩)`,
   applying Claim 2.3 (`exists_antitone_k_partition_disjoint_last_part`) and merging `A 0` with
   `(A 1).erase v₂` while isolating `{v₂}` preserves edge count, `cliqueNum ≤ k`, and the
   Tutte–Berge matching sum while strictly increasing `∑ i, #(A i) ^ 2`;
2. **Sum-of-squares singleton reduction (`card_eq_one_of_one_le_of_max_odd_decomp`,
   `exists_max_sum_sq_odd_decomp`)**: maximizing `∑ i, #(A i) ^ 2` among edge-maximal graphs and
   antitone odd component decompositions forces `#(A i) = 1` for every non-leading component
   `1 ≤ i.1`.

## Main declarations

- `exists_larger_sum_sq_of_three_le_second`,
  `card_eq_one_of_one_le_of_max_odd_decomp`,
  `exists_max_sum_sq_odd_decomp`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{l21}`, lines 169–243):
- Sum-of-squares extremal choice (lines 131–134): `exists_max_sum_sq_odd_decomp`.
- Two-vertex merging surgery and singleton reduction (`\label{l21}`, lines 215–242):
  `exists_larger_sum_sq_of_three_le_second`, `card_eq_one_of_one_le_of_max_odd_decomp` (with the
  unconditional `IsTutteBergeOddDecomposition` specialization proved in `MainTheorem.lean` once
  `maxMatchingSize = s` is established).

## Formalization Notes

None in `\label{l21}` (for $k \ge 1$; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2210_15076

open SimpleGraph Finset

/-! ### Component-Merging Surgery and Reduction of Non-Leading Odd Components -/

section ComponentReduction

variable {V : Type*}

private lemma connected_induce_singleton (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine Connected.mk fun x y ↦ ?_
  have hxy : x = y :=
    Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
  subst hxy; exact Reachable.refl _

private def surgeryGraph (G₂ : SimpleGraph V) (B A₀ A₁ : Finset V) (v₁ v₂ : V) :
    SimpleGraph V where
  Adj x y :=
    let N₁ (z : V) : Prop :=
      (z ∈ A₀ ∧ G₂.Adj v₁ z) ∨ (z ∈ A₁ ∧ G₂.Adj v₂ z) ∨ (z ∈ B ∧ G₂.Adj v₁ z ∧ G₂.Adj v₂ z)
    let N₂ (z : V) : Prop := z ∈ B ∧ (G₂.Adj v₁ z ∨ G₂.Adj v₂ z)
    x ≠ y ∧ ((x ≠ v₁ ∧ x ≠ v₂ ∧ y ≠ v₁ ∧ y ≠ v₂ ∧ G₂.Adj x y) ∨
      (x = v₁ ∧ N₁ y) ∨ (y = v₁ ∧ N₁ x) ∨ (x = v₂ ∧ N₂ y) ∨ (y = v₂ ∧ N₂ x))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hx1, hx2, hy1, hy2, hxy⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨hy1, hy2, hx1, hx2, hxy.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, hx⟩)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma surgeryGraph_adj_other {G₂ : SimpleGraph V} {B A₀ A₁ : Finset V} {v₁ v₂ x y : V}
    (hx1 : x ≠ v₁) (hx2 : x ≠ v₂) (hy1 : y ≠ v₁) (hy2 : y ≠ v₂) :
    (surgeryGraph G₂ B A₀ A₁ v₁ v₂).Adj x y ↔ G₂.Adj x y := by
  change (x ≠ y ∧ (_ ∨ _ ∨ _ ∨ _ ∨ _)) ↔ G₂.Adj x y
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨h.ne, Or.inl ⟨hx1, hx2, hy1, hy2, h⟩⟩⟩
  rcases h with ⟨_, _, _, _, hxy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  exacts [hxy, (hx1 h).elim, (hy1 h).elim, (hx2 h).elim, (hy2 h).elim]

private lemma surgeryGraph_adj_v₁ {G₂ : SimpleGraph V} {B A₀ A₁ : Finset V} {v₁ v₂ : V}
    (hv₁NotB : v₁ ∉ B) (hv₁NotA₁ : v₁ ∉ A₁) (hv₁₂ : v₁ ≠ v₂) (y : V) :
    (surgeryGraph G₂ B A₀ A₁ v₁ v₂).Adj v₁ y ↔
      (y ∈ A₀ ∧ G₂.Adj v₁ y) ∨ (y ∈ A₁ ∧ G₂.Adj v₂ y) ∨ (y ∈ B ∧ G₂.Adj v₁ y ∧ G₂.Adj v₂ y) := by
  change (v₁ ≠ y ∧ (_ ∨ _ ∨ _ ∨ _ ∨ _)) ↔ _
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ⟨?_, Or.inr (Or.inl ⟨rfl, h⟩)⟩⟩
  · rcases h with ⟨h1, _⟩ | ⟨_, hy⟩ | ⟨hy, _⟩ | ⟨h12, _⟩ | ⟨_, hB, _⟩
    exacts [(h1 rfl).elim, hy, (hne hy.symm).elim, (hv₁₂ h12).elim, (hv₁NotB hB).elim]
  · rintro rfl; rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    exacts [G₂.loopless.irrefl _ h, hv₁NotA₁ h, hv₁NotB h]

private lemma surgeryGraph_adj_v₂ {G₂ : SimpleGraph V} {B A₀ A₁ : Finset V} {v₁ v₂ : V}
    (hv₂NotB : v₂ ∉ B) (hv₂NotA₀ : v₂ ∉ A₀) (hv₁₂ : v₁ ≠ v₂) (y : V) :
    (surgeryGraph G₂ B A₀ A₁ v₁ v₂).Adj v₂ y ↔ y ∈ B ∧ (G₂.Adj v₁ y ∨ G₂.Adj v₂ y) := by
  change (v₂ ≠ y ∧ (_ ∨ _ ∨ _ ∨ _ ∨ _)) ↔ _
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ⟨fun hEq ↦ hv₂NotB (hEq ▸ h.1),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩⟩
  rcases h with ⟨_, h2, _⟩ | ⟨h21, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, hy⟩ | ⟨hy, _⟩
  exacts [(h2 rfl).elim, (hv₁₂ h21.symm).elim, (hv₂NotA₀ h).elim, (G₂.loopless.irrefl _ h).elim,
    (hv₂NotB h).elim, hy, (hne hy.symm).elim]

private lemma surgeryGraph_edges_and_clique [Finite V] {G₂ : SimpleGraph V}
    {k m : ℕ} {B : Finset V} {A : Fin m → Finset V} {P : Fin k → Finset V}
    (hk : 1 ≤ k) (hG₂_ω : G₂.cliqueNum ≤ k) (hdecomp₂ : IsOddComponentDecomposition G₂ B A)
    (hP_cov : ∀ v : V, v ∈ B ↔ ∃ j, v ∈ P j)
    (hP_adj : ∀ j₁ j₂ : Fin k, ∀ u ∈ P j₁, ∀ v ∈ P j₂, u ≠ v → (G₂.Adj u v ↔ j₁ ≠ j₂))
    {i₀ i₁ : Fin m} (hi₀₁ : i₀ ≠ i₁) {v₁ v₂ : V} (hv₁A : v₁ ∈ A i₀) (hv₂A : v₂ ∈ A i₁)
    (hv₁P : ∀ b ∈ P ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, ¬ G₂.Adj v₁ b)
    (hv₂P : ∀ b ∈ P ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, ¬ G₂.Adj v₂ b)
    (hv₁NotB : v₁ ∉ B) (hv₂NotB : v₂ ∉ B) (hv₁NotA₁ : v₁ ∉ A i₁) (hv₂NotA₀ : v₂ ∉ A i₀) :
    (surgeryGraph G₂ B (A i₀) (A i₁) v₁ v₂).edgeSet.ncard = G₂.edgeSet.ncard ∧
      (surgeryGraph G₂ B (A i₀) (A i₁) v₁ v₂).cliqueNum ≤ k := by
  cases nonempty_fintype V
  classical
  obtain ⟨hdisjB, hpair, hcov, _, hno, _⟩ := isOddComponentDecomposition_iff.mp hdecomp₂
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hv₁NotA₁ (h ▸ hv₂A)
  let G' := surgeryGraph G₂ B (A i₀) (A i₁) v₁ v₂
  have hpt : ∀ y : V, (if G'.Adj v₁ y then 1 else 0) + (if G'.Adj v₂ y then 1 else 0) =
      (if G₂.Adj v₁ y then 1 else 0) + (if G₂.Adj v₂ y then 1 else 0) := fun y ↦ by
    simp only [G', surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ y,
      surgeryGraph_adj_v₂ hv₂NotB hv₂NotA₀ hv₁₂ y]
    rcases hcov y with hyB | ⟨r, hyr⟩
    · simp only [hyB, Finset.disjoint_left.mp (hdisjB i₀) hyB,
        Finset.disjoint_left.mp (hdisjB i₁) hyB, false_and, true_and, false_or]
      by_cases h1 : G₂.Adj v₁ y <;> by_cases h2 : G₂.Adj v₂ y <;> simp [h1, h2]
    · have hyNotB := Finset.disjoint_right.mp (hdisjB r) hyr
      by_cases hr₀ : r = i₀
      · subst hr₀
        simp [hyr, Finset.disjoint_left.mp (hpair hi₀₁) hyr, hyNotB, hno hi₀₁.symm hv₂A hyr]
      · by_cases hr₁ : r = i₁
        · subst hr₁
          simp only [hyr, Finset.disjoint_right.mp (hpair hi₀₁) hyr, hyNotB, hno hi₀₁ hv₁A hyr,
            false_and, true_and, or_false, false_or, ↓reduceIte, zero_add, add_zero]
        · simp [Finset.disjoint_right.mp (hpair (Ne.symm hr₀)) hyr,
            Finset.disjoint_right.mp (hpair (Ne.symm hr₁)) hyr, hyNotB,
            hno (Ne.symm hr₀) hv₁A hyr, hno (Ne.symm hr₁) hv₂A hyr]
  refine ⟨?_, ?_⟩
  · rw [ncard_edgeSet_eq_card_edgeFinset G', ncard_edgeSet_eq_card_edgeFinset G₂]
    have hmem2 : v₂ ∈ (Finset.univ : Finset V).erase v₁ :=
      Finset.mem_erase.mpr ⟨hv₁₂.symm, Finset.mem_univ v₂⟩
    have hhand₁ := G'.sum_degrees_eq_twice_card_edges
    have hhand₂ := G₂.sum_degrees_eq_twice_card_edges
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁), ← Finset.add_sum_erase _ _ hmem2]
      at hhand₁ hhand₂
    have hdeg_sum_v : G'.degree v₁ + G'.degree v₂ = G₂.degree v₁ + G₂.degree v₂ := by
      rw [← G'.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones,
        Finset.sum_filter, ← G'.card_neighborFinset_eq_degree, neighborFinset_eq_filter,
        Finset.card_eq_sum_ones, Finset.sum_filter, ← G₂.card_neighborFinset_eq_degree,
        neighborFinset_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
        ← G₂.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones,
        Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ hpt y
    have hrest : (∑ x ∈ (Finset.univ.erase v₁).erase v₂, G'.degree x) =
        ∑ x ∈ (Finset.univ.erase v₁).erase v₂, G₂.degree x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx2 := (Finset.mem_erase.mp hx).1
        have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [← G'.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones,
          Finset.sum_filter, ← G₂.card_neighborFinset_eq_degree, neighborFinset_eq_filter,
          Finset.card_eq_sum_ones, Finset.sum_filter,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ v₁), ← Finset.add_sum_erase _ _ hmem2,
          ← Finset.add_sum_erase _ (fun y ↦ if G₂.Adj x y then 1 else 0) (Finset.mem_univ v₁),
          ← Finset.add_sum_erase _ (fun y ↦ if G₂.Adj x y then 1 else 0) hmem2]
        simp only [adj_comm G' x v₁, adj_comm G' x v₂, adj_comm G₂ x v₁, adj_comm G₂ x v₂]
        have htail : (∑ y ∈ (Finset.univ.erase v₁).erase v₂, if G'.Adj x y then 1 else 0) =
            ∑ y ∈ (Finset.univ.erase v₁).erase v₂, if G₂.Adj x y then 1 else 0 :=
          Finset.sum_congr rfl fun y hy ↦ by
            simp only [G', surgeryGraph_adj_other hx1 hx2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Finset.mem_erase.mp hy).1]
        have hptx := hpt x; omega
    omega
  · obtain ⟨K, hK⟩ := G'.exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    let lastK : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    by_cases hv₂K : v₂ ∈ K
    · have hv₁NotK : v₁ ∉ K := fun hv₁K ↦ hv₁NotB
        ((surgeryGraph_adj_v₂ hv₂NotB hv₂NotA₀ hv₁₂ v₁).mp (hK.isClique hv₂K hv₁K hv₁₂.symm)).1
      have herase_B : ∀ {u : V}, u ∈ K.erase v₂ → ∃ j : Fin k, j ≠ lastK ∧ u ∈ P j := by
        intro u hu
        obtain ⟨hu_ne, huK⟩ := Finset.mem_erase.mp hu
        obtain ⟨huB, hu12⟩ :=
          (surgeryGraph_adj_v₂ hv₂NotB hv₂NotA₀ hv₁₂ u).mp (hK.isClique hv₂K huK hu_ne.symm)
        obtain ⟨j, huj⟩ := (hP_cov u).mp huB
        refine ⟨j, fun hEq ↦ ?_, huj⟩
        subst hEq; rcases hu12 with h1 | h2; exacts [hv₁P u huj h1, hv₂P u huj h2]
      let jMap : {u // u ∈ K.erase v₂} → {j : Fin k // j ≠ lastK} := fun u ↦
        ⟨(herase_B u.2).choose, (herase_B u.2).choose_spec.1⟩
      have hjMap_inj : Function.Injective jMap := fun u₁ u₂ hEq ↦ by
        by_contra hne
        have hu_ne : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
        obtain ⟨hu₁_ne₂, hu₁K⟩ := Finset.mem_erase.mp u₁.2
        obtain ⟨hu₂_ne₂, hu₂K⟩ := Finset.mem_erase.mp u₂.2
        have hadj₂ : G₂.Adj u₁.1 u₂.1 :=
          (surgeryGraph_adj_other (by rintro rfl; exact hv₁NotK hu₁K) hu₁_ne₂
            (by rintro rfl; exact hv₁NotK hu₂K) hu₂_ne₂).mp (hK.isClique hu₁K hu₂K hu_ne)
        exact ((hP_adj _ _ u₁.1 (herase_B u₁.2).choose_spec.2
          u₂.1 (herase_B u₂.2).choose_spec.2 hu_ne).mp hadj₂) (congrArg Subtype.val hEq)
      have hle := Fintype.card_le_of_injective jMap hjMap_inj
      rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique] at hle
      have hcardK : #(K.erase v₂) + 1 = #K := by
        rw [Finset.card_erase_of_mem hv₂K, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v₂, hv₂K⟩)]
      omega
    · have hnot_both : Disjoint (K.erase v₁) (A i₁) ∨ Disjoint (K.erase v₁) (A i₀) := by
        by_contra! hboth; simp only [Finset.not_disjoint_iff] at hboth
        obtain ⟨⟨y, hyE, hyA₁⟩, ⟨x, hxE, hxA₀⟩⟩ := hboth
        obtain ⟨hy_ne₁, hyK⟩ := Finset.mem_erase.mp hyE
        obtain ⟨hx_ne₁, hxK⟩ := Finset.mem_erase.mp hxE
        exact hno hi₀₁ hxA₀ hyA₁ ((surgeryGraph_adj_other hx_ne₁
          (by rintro rfl; exact hv₂NotA₀ hxA₀)
          hy_ne₁ (by rintro rfl; exact hv₂K hyK)).mp
          (hK.isClique hxK hyK fun h ↦ Finset.disjoint_left.mp (hpair hi₀₁) hxA₀ (h ▸ hyA₁)))
      let useV₂ : Prop := ¬ Disjoint (K.erase v₁) (A i₁)
      let f : V → V := fun x ↦ if x = v₁ ∧ useV₂ then v₂ else x
      have hinj : Set.InjOn f K := fun x hx y hy hfxy ↦ by
        dsimp only [f] at hfxy
        split_ifs at hfxy with hx1 hy1
        · exact hx1.1.trans hy1.1.symm
        · exact (hv₂K (hfxy ▸ hy)).elim
        · exact (hv₂K (hfxy.symm ▸ hx)).elim
        · exact hfxy
      have hK_img : G₂.IsClique (K.image f) := fun a ha b hb hab ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hxy : x ≠ y := fun h ↦ hab (congrArg f h)
        have h_v₁_step : ∀ {z : V}, z ∈ K → v₁ ≠ z → G'.Adj v₁ z → G₂.Adj (f v₁) z := by
          intro z hz hne hadj
          have hzE : z ∈ K.erase v₁ := Finset.mem_erase.mpr ⟨hne.symm, hz⟩
          dsimp only [f]
          split_ifs with hc
          · have hdisj₀ := hnot_both.resolve_left hc.2
            rcases (surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ z).mp hadj with
                ⟨hzA₀, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
            · exact (Finset.disjoint_left.mp hdisj₀ hzE hzA₀).elim
            · exact h
            · exact h
          · have hdisj₁ : Disjoint (K.erase v₁) (A i₁) := by
              by_contra hn; exact hc ⟨rfl, hn⟩
            rcases (surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ z).mp hadj with
                ⟨_, h⟩ | ⟨hzA₁, _⟩ | ⟨_, h, _⟩
            · exact h
            · exact (Finset.disjoint_left.mp hdisj₁ hzE hzA₁).elim
            · exact h
        have hf_ne : ∀ {z : V}, z ≠ v₁ → f z = z := fun {z} hz ↦ by simp [f, hz]
        rcases eq_or_ne x v₁ with rfl | hx₁
        · rw [hf_ne hxy.symm]; exact h_v₁_step hy hxy (hK.isClique hx hy hxy)
        · rcases eq_or_ne y v₁ with rfl | hy₁
          · rw [hf_ne hxy]; exact (h_v₁_step hx hxy.symm (hK.isClique hy hx hxy.symm)).symm
          · rw [hf_ne hx₁, hf_ne hy₁]
            exact (surgeryGraph_adj_other hx₁ (by rintro rfl; exact hv₂K hx) hy₁
              (by rintro rfl; exact hv₂K hy)).mp (hK.isClique hx hy hxy)
      rw [← Finset.card_image_of_injOn hinj]
      exact hK_img.card_le_cliqueNum.trans hG₂_ω

/-- **Odd-Component Merging Augmentation Step**: when `1 ≤ k`, `2 ≤ m`, `G` is edge-maximal in
`{H | H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s}`, and `(B, A)` is an antitone odd component
decomposition of `G - B` with `#B + ∑ i, (#(A i) - 1) / 2 ≤ s` and `3 ≤ #(A ⟨1, hm⟩)`, there exist
an edge-maximal graph `G'` and an antitone odd component decomposition `(B, A')` of `G' - B` with
the same Tutte–Berge sum `#B + ∑ i, (#(A' i) - 1) / 2` and strictly larger `∑ i, #(A' i) ^ 2`. -/
theorem exists_larger_sum_sq_of_three_le_second [Fintype V] {G : SimpleGraph V}
    {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hω : G.cliqueNum ≤ k)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hanti : Antitone (fun i ↦ #(A i)))
    (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s) (ha₁ : 3 ≤ #(A ⟨1, hm⟩)) :
    ∃ (G' : SimpleGraph V) (A' : Fin m → Finset V),
      G'.cliqueNum ≤ k ∧ G'.maxMatchingSize ≤ s ∧ G'.edgeSet.ncard = G.edgeSet.ncard ∧
      IsOddComponentDecomposition G' B A' ∧ Antitone (fun i ↦ #(A' i)) ∧
      #B + ∑ i, (#(A' i) - 1) / 2 = #B + ∑ i, (#(A i) - 1) / 2 ∧
      ∑ i, #(A i) ^ 2 < ∑ i, #(A' i) ^ 2 := by
  classical
  obtain ⟨G₂, P, hG₂_ω, _, hG₂_edges, hG₂_compl, _, hP_cov, _, hP_adj, hP_last⟩ :=
    exists_antitone_k_partition_disjoint_last_part hk hω hmax hdecomp hs
  have hdecomp₂ : IsOddComponentDecomposition G₂ B A := hdecomp.congr_of_adj_compl hG₂_compl
  obtain ⟨hdisjB, hpair, hcov, hconn, hno, hodd⟩ := isOddComponentDecomposition_iff.mp hdecomp₂
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  change 3 ≤ #(A i₁) at ha₁
  have hi₀₁ : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  obtain ⟨v₁, hv₁A, hv₁P⟩ := hP_last i₀
  obtain ⟨v₂, hv₂A, hv₂P⟩ := hP_last i₁
  have hv₁NotB := Finset.disjoint_right.mp (hdisjB i₀) hv₁A
  have hv₂NotB := Finset.disjoint_right.mp (hdisjB i₁) hv₂A
  have hv₁NotA₁ := Finset.disjoint_left.mp (hpair hi₀₁) hv₁A
  have hv₂NotA₀ := Finset.disjoint_right.mp (hpair hi₀₁) hv₂A
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hv₁NotA₁ (h ▸ hv₂A)
  let G' := surgeryGraph G₂ B (A i₀) (A i₁) v₁ v₂
  obtain ⟨hG'_edges₂, hG'_ω⟩ := surgeryGraph_edges_and_clique hk hG₂_ω hdecomp₂ hP_cov hP_adj
    hi₀₁ hv₁A hv₂A hv₁P hv₂P hv₁NotB hv₂NotB hv₁NotA₁ hv₂NotA₀
  let A_raw : Fin m → Finset V := fun r ↦
    if r = i₀ then A i₀ ∪ (A i₁).erase v₂ else if r = i₁ then {v₂} else A r
  have hraw_disjB : ∀ r : Fin m, Disjoint B (A_raw r) := fun r ↦ by
    dsimp only [A_raw]; split_ifs
    · exact Finset.disjoint_union_right.mpr
        ⟨hdisjB i₀, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hdisjB i₁)⟩
    · exact Finset.disjoint_singleton_right.mpr hv₂NotB
    · exact hdisjB r
  have hmem_raw : ∀ {r : Fin m} {v : V}, v ∈ A_raw r ↔
      (r = i₀ ∧ (v ∈ A i₀ ∨ v ≠ v₂ ∧ v ∈ A i₁)) ∨ (r = i₁ ∧ v = v₂) ∨
        (r ≠ i₀ ∧ r ≠ i₁ ∧ v ∈ A r) := fun {r v} ↦ by
    dsimp only [A_raw]
    by_cases hr₀ : r = i₀
    · subst hr₀; simp [hi₀₁]
    · by_cases hr₁ : r = i₁
      · subst hr₁; simp [hi₀₁.symm]
      · simp [hr₀, hr₁]
  have hraw_of_mem : ∀ {s : Fin m} {v : V}, v ∈ A s →
      ∃ r : Fin m, v ∈ A_raw r ∧ ∀ r', v ∈ A_raw r' → r' = r := by
    intro s v hvs
    have hnot {t : Fin m} (ht : t ≠ s) : v ∉ A t := Finset.disjoint_left.mp (hpair ht.symm) hvs
    by_cases hs₀ : s = i₀
    · subst hs₀
      have hvv₂ : v ≠ v₂ := fun h ↦ hv₂NotA₀ (h ▸ hvs)
      refine ⟨i₀, hmem_raw.mpr (Or.inl ⟨rfl, Or.inl hvs⟩), fun r' hr' ↦ ?_⟩
      rcases hmem_raw.mp hr' with ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h0, _, hvr⟩
      · exact h
      · exact (hvv₂ hv).elim
      · exact (hnot h0 hvr).elim
    · by_cases hs₁ : s = i₁
      · subst hs₁
        by_cases hvv₂ : v = v₂
        · refine ⟨i₁, hmem_raw.mpr (Or.inr (Or.inl ⟨rfl, hvv₂⟩)), fun r' hr' ↦ ?_⟩
          rcases hmem_raw.mp hr' with ⟨_, h0 | ⟨hne, _⟩⟩ | ⟨h, _⟩ | ⟨_, h1, hvr⟩
          · exact (hv₂NotA₀ (hvv₂ ▸ h0)).elim
          · exact (hne hvv₂).elim
          · exact h
          · exact (hnot h1 hvr).elim
        · refine ⟨i₀, hmem_raw.mpr (Or.inl ⟨rfl, Or.inr ⟨hvv₂, hvs⟩⟩), fun r' hr' ↦ ?_⟩
          rcases hmem_raw.mp hr' with ⟨h, _⟩ | ⟨_, hv⟩ | ⟨_, h1, hvr⟩
          · exact h
          · exact (hvv₂ hv).elim
          · exact (hnot h1 hvr).elim
      · refine ⟨s, hmem_raw.mpr (Or.inr (Or.inr ⟨hs₀, hs₁, hvs⟩)), fun r' hr' ↦ ?_⟩
        rcases hmem_raw.mp hr' with ⟨_, h0 | ⟨_, h1⟩⟩ | ⟨_, hv⟩ | ⟨_, _, hvr⟩
        · exact (hnot (Ne.symm hs₀) h0).elim
        · exact (hnot (Ne.symm hs₁) h1).elim
        · exact (hnot (Ne.symm hs₁) (hv ▸ hv₂A)).elim
        · exact by_contra fun hne ↦ hnot hne hvr
  have hraw_uniq : ∀ {r₁ r₂ : Fin m} {v : V}, v ∈ A_raw r₁ → v ∈ A_raw r₂ → r₁ = r₂ := by
    intro r₁ r₂ v h1 h2
    obtain ⟨s, hvs⟩ := (hcov v).resolve_left (Finset.disjoint_right.mp (hraw_disjB r₁) h1)
    obtain ⟨r, -, huniq⟩ := hraw_of_mem hvs
    exact (huniq r₁ h1).trans (huniq r₂ h2).symm
  have hraw_pair : Pairwise (Function.onFun Disjoint A_raw) := fun r₁ r₂ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne (hraw_uniq h1 h2)
  have hraw_cov : ∀ v : V, v ∈ B ∨ ∃ r : Fin m, v ∈ A_raw r := fun v ↦
    (hcov v).imp_right fun ⟨_, hvs⟩ ↦ ⟨(hraw_of_mem hvs).choose, (hraw_of_mem hvs).choose_spec.1⟩
  have hraw_conn : ∀ r : Fin m, (G'.induce (A_raw r : Set V)).Connected := by
    intro r
    by_cases hr₀ : r = i₀
    · subst hr₀
      have hAraw₀ : A_raw i₀ = A i₀ ∪ (A i₁).erase v₂ := by simp [A_raw]
      rw [hAraw₀]
      let U : Finset V := A i₀ ∪ (A i₁).erase v₂
      have hv₁U : v₁ ∈ U := Finset.mem_union_left _ hv₁A
      have : Nonempty (U : Set V) := ⟨⟨v₁, hv₁U⟩⟩
      suffices hreach : ∀ x : (U : Set V), (G'.induce (U : Set V)).Reachable ⟨v₁, hv₁U⟩ x from
        Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)
      have hwalk₀ : ∀ {a b : (A i₀ : Set V)}, (G₂.induce (A i₀ : Set V)).Walk a b →
          (G'.induce (U : Set V)).Reachable
            ⟨a.1, Finset.mem_union_left _ a.2⟩ ⟨b.1, Finset.mem_union_left _ b.2⟩ := by
        intro a b p; induction p with
        | nil => exact Reachable.refl _
        | @cons a c b hac p ih =>
          have hacU : (G'.induce (U : Set V)).Adj ⟨a.1, Finset.mem_union_left _ a.2⟩
              ⟨c.1, Finset.mem_union_left _ c.2⟩ := by
            change G'.Adj a.1 c.1
            rcases eq_or_ne a.1 v₁ with rfl | ha₁
            · exact (surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ c.1).mpr (Or.inl ⟨c.2, hac⟩)
            · rcases eq_or_ne c.1 v₁ with rfl | hc₁
              · exact ((surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ a.1).mpr
                  (Or.inl ⟨a.2, hac.symm⟩)).symm
              · have ha₂ : a.1 ≠ v₂ := fun h ↦ hv₂NotA₀ (h ▸ a.2)
                have hc₂ : c.1 ≠ v₂ := fun h ↦ hv₂NotA₀ (h ▸ c.2)
                exact (surgeryGraph_adj_other ha₁ ha₂ hc₁ hc₂).mpr hac
          exact hacU.reachable.trans ih
      have hwalk₁ : ∀ {a b : (A i₁ : Set V)}, (G₂.induce (A i₁ : Set V)).Walk a b → b.1 = v₂ →
          (ha_ne : a.1 ≠ v₂) → (G'.induce (U : Set V)).Reachable ⟨v₁, hv₁U⟩
            ⟨a.1, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ha_ne, a.2⟩)⟩ := by
        intro a b p; induction p with
        | nil => intro hb ha_ne; exact (ha_ne hb).elim
        | @cons a c b hac p ih =>
          intro hb ha_ne
          by_cases hc₂ : c.1 = v₂
          · have hadjU : (G'.induce (U : Set V)).Adj ⟨v₁, hv₁U⟩
                ⟨a.1, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ha_ne, a.2⟩)⟩ :=
              (surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ a.1).mpr
                (Or.inr (Or.inl ⟨a.2, hc₂ ▸ hac.symm⟩))
            exact hadjU.reachable
          · have hacU : (G'.induce (U : Set V)).Adj
                ⟨c.1, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hc₂, c.2⟩)⟩
                ⟨a.1, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ha_ne, a.2⟩)⟩ :=
              (surgeryGraph_adj_other (by intro h; exact hv₁NotA₁ (h ▸ c.2)) hc₂
                (by intro h; exact hv₁NotA₁ (h ▸ a.2)) ha_ne).mpr hac.symm
            exact (ih hb hc₂).trans hacU.reachable
      rintro ⟨x, hxU⟩
      rcases Finset.mem_union.mp hxU with hx₀ | hx₁
      · obtain ⟨p⟩ := (hconn i₀).preconnected ⟨v₁, hv₁A⟩ ⟨x, hx₀⟩; exact hwalk₀ p
      · obtain ⟨hx_ne, hxA₁⟩ := Finset.mem_erase.mp hx₁
        obtain ⟨p⟩ := (hconn i₁).preconnected ⟨x, hxA₁⟩ ⟨v₂, hv₂A⟩; exact hwalk₁ p rfl hx_ne
    · by_cases hr₁ : r = i₁
      · subst hr₁
        have hAraw₁ : A_raw i₁ = {v₂} := by simp [A_raw, hi₀₁.symm]
        rw [hAraw₁]; exact connected_induce_singleton G' v₂
      · have hAraw_r : A_raw r = A r := by simp [A_raw, hr₀, hr₁]
        rw [hAraw_r]
        have hEq : G'.induce (A r : Set V) = G₂.induce (A r : Set V) := by
          ext x y
          have hnot_v : ∀ z : (A r : Set V), z.1 ≠ v₁ ∧ z.1 ≠ v₂ := fun z ↦
            ⟨fun h ↦ Finset.disjoint_left.mp (hpair hr₀) z.2 (h ▸ hv₁A),
             fun h ↦ Finset.disjoint_left.mp (hpair hr₁) z.2 (h ▸ hv₂A)⟩
          exact surgeryGraph_adj_other (hnot_v x).1 (hnot_v x).2 (hnot_v y).1 (hnot_v y).2
        rw [hEq]; exact hconn r
  have hraw_no : ∀ ⦃r₁ r₂ : Fin m⦄, r₁ ≠ r₂ → ∀ ⦃u : V⦄, u ∈ A_raw r₁ →
      ∀ ⦃w : V⦄, w ∈ A_raw r₂ → ¬ G'.Adj u w := by
    intro r₁ r₂ hne u hu w hw hadj
    have huNotB := Finset.disjoint_right.mp (hraw_disjB r₁) hu
    have hwNotB := Finset.disjoint_right.mp (hraw_disjB r₂) hw
    have hv₁_in₀ : v₁ ∈ A_raw i₀ := by simp [A_raw, hv₁A]
    have hv₁_nb : ∀ {z : V}, z ∉ B → z ≠ v₂ → G'.Adj v₁ z → z ∈ A_raw i₀ := fun {z} hzB hz₂ h ↦ by
      rcases (surgeryGraph_adj_v₁ hv₁NotB hv₁NotA₁ hv₁₂ z).mp h with ⟨hz₀, _⟩ | ⟨hz₁, _⟩ | ⟨hB, _⟩
      · simp [A_raw, hz₀]
      · simp [A_raw, Finset.mem_erase.mpr ⟨hz₂, hz₁⟩]
      · exact (hzB hB).elim
    by_cases hu₂ : u = v₂
    · exact hwNotB ((surgeryGraph_adj_v₂ hv₂NotB hv₂NotA₀ hv₁₂ w).mp (hu₂ ▸ hadj)).1
    · by_cases hw₂ : w = v₂
      · exact huNotB ((surgeryGraph_adj_v₂ hv₂NotB hv₂NotA₀ hv₁₂ u).mp (hw₂ ▸ hadj.symm)).1
      · by_cases hu₁ : u = v₁
        · exact hne ((hraw_uniq hu (hu₁ ▸ hv₁_in₀)).trans
            (hraw_uniq (hv₁_nb hwNotB hw₂ (hu₁ ▸ hadj)) hw))
        · by_cases hw₁ : w = v₁
          · exact hne ((hraw_uniq hu (hv₁_nb huNotB hu₂ (hw₁ ▸ hadj.symm))).trans
              (hraw_uniq hv₁_in₀ (hw₁ ▸ hw)))
          · have hadj₂ := (surgeryGraph_adj_other hu₁ hu₂ hw₁ hw₂).mp hadj
            obtain ⟨s₁, hus₁⟩ := (hcov u).resolve_left huNotB
            obtain ⟨s₂, hws₂⟩ := (hcov w).resolve_left hwNotB
            have hs_eq : s₁ = s₂ := by_contra fun hs ↦ hno hs hus₁ hws₂ hadj₂
            subst hs_eq
            have hsame : ∃ r, u ∈ A_raw r ∧ w ∈ A_raw r := by
              by_cases hs₀ : s₁ = i₀
              · exact ⟨i₀, by simp [A_raw, hs₀ ▸ hus₁], by simp [A_raw, hs₀ ▸ hws₂]⟩
              · by_cases hs₁ : s₁ = i₁
                · exact ⟨i₀, by simp [A_raw, Finset.mem_erase.mpr ⟨hu₂, hs₁ ▸ hus₁⟩],
                    by simp [A_raw, Finset.mem_erase.mpr ⟨hw₂, hs₁ ▸ hws₂⟩]⟩
                · exact ⟨s₁, by simp [A_raw, hs₀, hs₁, hus₁], by simp [A_raw, hs₀, hs₁, hws₂]⟩
            obtain ⟨r, hur, hwr⟩ := hsame
            exact hne ((hraw_uniq hu hur).trans (hraw_uniq hwr hw))
  have hcard_raw₀ : #(A_raw i₀) = #(A i₀) + (#(A i₁) - 1) := by
    have hdisj₀₁ := Finset.disjoint_of_subset_right (Finset.erase_subset v₂ (A i₁)) (hpair hi₀₁)
    simp only [A_raw, ↓reduceIte, Finset.card_union_of_disjoint hdisj₀₁,
      Finset.card_erase_of_mem hv₂A]
  have hcard_raw₁ : #(A_raw i₁) = 1 := by simp [A_raw, hi₀₁.symm]
  have hraw_odd : ∀ r : Fin m, Odd #(A_raw r) := fun r ↦ by
    by_cases hr₀ : r = i₀
    · rw [hr₀, hcard_raw₀]
      obtain ⟨q₀, hq₀⟩ := hodd i₀; obtain ⟨q₁, hq₁⟩ := hodd i₁; exact ⟨q₀ + q₁, by omega⟩
    · by_cases hr₁ : r = i₁
      · rw [hr₁, hcard_raw₁]; exact odd_one
      · simp only [A_raw, hr₀, hr₁, ↓reduceIte]; exact hodd r
  have hdecomp_raw : IsOddComponentDecomposition G' B A_raw :=
    isOddComponentDecomposition_iff.mpr
      ⟨hraw_disjB, hraw_pair, hraw_cov, hraw_conn, hraw_no, hraw_odd⟩
  have hmem_i₁ : i₁ ∈ (Finset.univ : Finset (Fin m)).erase i₀ :=
    Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
  have hsum_half : (∑ r, (#(A_raw r) - 1) / 2) = ∑ r, (#(A r) - 1) / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hmem_i₁,
      ← Finset.add_sum_erase _ (fun r ↦ (#(A r) - 1) / 2) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun r ↦ (#(A r) - 1) / 2) hmem_i₁]
    have hrest : (∑ r ∈ (Finset.univ.erase i₀).erase i₁, (#(A_raw r) - 1) / 2) =
        ∑ r ∈ (Finset.univ.erase i₀).erase i₁, (#(A r) - 1) / 2 :=
      Finset.sum_congr rfl fun r hr ↦ by
        simp [A_raw, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
          (Finset.mem_erase.mp hr).1]
    rw [hrest, hcard_raw₀, hcard_raw₁]
    obtain ⟨q₀, hq₀⟩ := hodd i₀; obtain ⟨q₁, hq₁⟩ := hodd i₁; omega
  have hsum_sq_lt : ∑ r, #(A r) ^ 2 < ∑ r, #(A_raw r) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hmem_i₁,
      ← Finset.add_sum_erase _ (fun r ↦ #(A_raw r) ^ 2) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun r ↦ #(A_raw r) ^ 2) hmem_i₁]
    have hrest : (∑ r ∈ (Finset.univ.erase i₀).erase i₁, #(A r) ^ 2) =
        ∑ r ∈ (Finset.univ.erase i₀).erase i₁, #(A_raw r) ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ by
        simp [A_raw, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
          (Finset.mem_erase.mp hr).1]
    rw [hrest, hcard_raw₀, hcard_raw₁]
    have ha₀ : 3 ≤ #(A i₀) := ha₁.trans (hanti (show i₀ ≤ i₁ from Nat.zero_le 1))
    obtain ⟨x, hx⟩ : ∃ x, #(A i₀) = x + 1 := ⟨#(A i₀) - 1, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, #(A i₁) = y + 1 := ⟨#(A i₁) - 1, by omega⟩
    have hx2 : 2 ≤ x := by omega
    have hy2 : 2 ≤ y := by omega
    rw [hx, hy, show y + 1 - 1 = y by omega]; nlinarith
  let σ' : Equiv.Perm (Fin m) := Tuple.sort (fun r : Fin m ↦ OrderDual.toDual #(A_raw r))
  let A' : Fin m → Finset V := fun r ↦ A_raw (σ' r)
  have hdecomp' : IsOddComponentDecomposition G' B A' := hdecomp_raw.comp_equiv σ'
  have hsum_half' : (∑ r, (#(A' r) - 1) / 2) = ∑ r, (#(A r) - 1) / 2 :=
    (Equiv.sum_comp σ' (fun r ↦ (#(A_raw r) - 1) / 2)).trans hsum_half
  have hsum_sq' : ∑ r, #(A r) ^ 2 < ∑ r, #(A' r) ^ 2 := by
    rwa [Equiv.sum_comp σ' (fun r ↦ #(A_raw r) ^ 2)]
  have hG'_ν : G'.maxMatchingSize ≤ s := by have := hdecomp'.maxMatchingSize_le; omega
  exact ⟨G', A', hG'_ω, hG'_ν, hG'_edges₂.trans hG₂_edges, hdecomp',
    fun r₁ r₂ hr ↦ Tuple.monotone_sort (fun r : Fin m ↦ OrderDual.toDual #(A_raw r)) hr,
    by omega, hsum_sq'⟩

/-- **Singleton Reduction for Sum-of-Squares Maximal Odd Decompositions**: if `1 ≤ k`, `G` is
edge-maximal in `{H | H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s}`, and `(B, A)` maximizes
`∑ i, #(A i) ^ 2` among all edge-maximal `H` and all antitone odd component decompositions
`(B', A')` of `H - B'` satisfying `#B' + ∑ j, (#(A' j) - 1) / 2 ≤ s`, then `#(A i) = 1` for every
`i : Fin m` with `1 ≤ i.1`. -/
theorem card_eq_one_of_one_le_of_max_odd_decomp [Fintype V] {G : SimpleGraph V}
    {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hk : 1 ≤ k) (hω : G.cliqueNum ≤ k)
    (hmax_edge : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hanti : Antitone (fun i ↦ #(A i)))
    (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s)
    (hmax_sq : ∀ (H : SimpleGraph V) (B' : Finset V) (m' : ℕ) (A' : Fin m' → Finset V),
      H.cliqueNum ≤ k → H.maxMatchingSize ≤ s → H.edgeSet.ncard = G.edgeSet.ncard →
      IsOddComponentDecomposition H B' A' → Antitone (fun j ↦ #(A' j)) →
      #B' + ∑ j, (#(A' j) - 1) / 2 ≤ s → ∑ j, #(A' j) ^ 2 ≤ ∑ i, #(A i) ^ 2) :
    ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1 := by
  intro i hi; have hm : 2 ≤ m := by omega
  obtain ⟨q, hq⟩ := (isOddComponentDecomposition_iff.mp hdecomp).2.2.2.2.2 i; by_contra hne
  have ha₁ : 3 ≤ #(A ⟨1, hm⟩) := (show 3 ≤ #(A i) by omega).trans
    (hanti (show (⟨1, hm⟩ : Fin m) ≤ i from hi))
  obtain ⟨G', A', hG'_ω, hG'_ν, hG'_edges, hdecomp', hanti', hsum_eq, hlt⟩ :=
    exists_larger_sum_sq_of_three_le_second hk hm hω hmax_edge hdecomp hanti hs ha₁
  have hle := hmax_sq G' B m A' hG'_ω hG'_ν hG'_edges hdecomp' hanti' (by omega); omega

/-- **Existence of an Edge-Maximal Graph with Reduced Odd Decomposition**: for any finite vertex
type `V`, `1 ≤ k`, and `s : ℕ`, there exist an edge-maximal graph `G` in `{H | H.cliqueNum ≤ k ∧
H.maxMatchingSize ≤ s}` and an antitone odd component decomposition `(B, A)` of `G - B` satisfying
`#B + ∑ i, (#(A i) - 1) / 2 ≤ s` and `#(A i) = 1` for all `1 ≤ i.1`. -/
theorem exists_max_sum_sq_odd_decomp [Fintype V] {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    ∃ (G : SimpleGraph V) (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
      G.cliqueNum ≤ k ∧ G.maxMatchingSize ≤ s ∧
      (∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
        H.edgeSet.ncard ≤ G.edgeSet.ncard) ∧
      IsOddComponentDecomposition G B A ∧ Antitone (fun i ↦ #(A i)) ∧
      #B + ∑ i, (#(A i) - 1) / 2 ≤ s ∧ (∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) := by
  classical
  let Adm : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s
  have hbot_adm : (⊥ : SimpleGraph V) ∈ Adm := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [cliqueNum_le_iff_cliqueFree_succ]; exact cliqueFree_bot (by omega)
    · rw [maxMatchingSize_le_iff]; intro M hM
      have hM_empty : M = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by have h := hM.1 he; simp at h
      simp [hM_empty]
  obtain ⟨G₀, hG₀_adm, hG₀_max⟩ :=
    Finset.exists_max_image Adm (fun H ↦ H.edgeSet.ncard) ⟨⊥, hbot_adm⟩
  obtain ⟨hG₀_ω, hG₀_ν⟩ := (Finset.mem_filter.mp hG₀_adm).2
  obtain ⟨B₀, m₀, A₀, hTB₀⟩ := G₀.exists_isTutteBergeOddDecomposition
  have hTB₀_odd := isOddComponentDecomposition_of_isTutteBergeOddDecomposition hTB₀
  have hbound : ∀ {H : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V},
      IsOddComponentDecomposition H B A → ∑ i, #(A i) ^ 2 ≤ Fintype.card V ^ 2 :=
    fun {H B m A} hD ↦ by
    calc ∑ i, #(A i) ^ 2 ≤ ∑ i, #(A i) * ∑ j, #(A j) := Finset.sum_le_sum fun i _ ↦ by
            rw [sq]; exact Nat.mul_le_mul_left _
              (Finset.single_le_sum (f := fun j ↦ #(A j)) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i))
      _ = (∑ i, #(A i)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left (by have := hD.card_add_sum_card; omega) 2
  let S_vals : Finset ℕ := (Finset.Iic (Fintype.card V ^ 2)).filter fun val ↦
    ∃ (H : SimpleGraph V) (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
      H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s ∧ H.edgeSet.ncard = G₀.edgeSet.ncard ∧
      IsOddComponentDecomposition H B A ∧ Antitone (fun i ↦ #(A i)) ∧
      #B + ∑ i, (#(A i) - 1) / 2 ≤ s ∧ ∑ i, #(A i) ^ 2 = val
  have hS_ne : S_vals.Nonempty := ⟨∑ i, #(A₀ i) ^ 2, Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr (hbound hTB₀_odd), G₀, B₀, m₀, A₀, hG₀_ω, hG₀_ν,
      rfl, hTB₀_odd, hTB₀.antitone_card, hTB₀.maxMatchingSize_eq.trans_le hG₀_ν, rfl⟩⟩
  obtain ⟨_, G, B, m, A, hG_ω, hG_ν, hG_edges, hdecomp, hanti, hs, hsq_eq⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem S_vals hS_ne)
  have hmax_edge : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard := fun H hHω hHν ↦
    hG_edges ▸ hG₀_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHω, hHν⟩)
  exact ⟨G, B, m, A, hG_ω, hG_ν, hmax_edge, hdecomp, hanti, hs,
    card_eq_one_of_one_le_of_max_odd_decomp hk hG_ω hmax_edge hdecomp hanti hs
      fun H B' m' A' hHω hHν hHe hHD hHa hHs ↦ hsq_eq ▸ Finset.le_max' S_vals _
        (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hbound hHD), H, B', m', A', hHω, hHν,
          hHe.trans hG_edges, hHD, hHa, hHs, rfl⟩)⟩

end ComponentReduction

end Papers.arxiv_2210_15076
