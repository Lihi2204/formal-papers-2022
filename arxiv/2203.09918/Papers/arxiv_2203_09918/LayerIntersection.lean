module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.AdjacentLayers

/-!
# Distance-Layer Intersections Along Out-Neighbors

This module formalizes the exact set-theoretic descriptions of `S_i^⋆(v) ∩ S_j^⋆(w)` for an
out-neighbor `w ∈ S_1(v)` (`Lemma tech-7`, `Lemma tech-7bis`), together with the uniqueness of
`j ≥ i` giving a nonempty intersection (`Proposition v2-first`).

## Main declarations

- `distLayer_inter_pred`, `distLayer_inter_dim_kautz`, `distLayer_inter_dim_deBruijn`,
  `distLayer_inter_of_le_of_lt_dim`, `distLayer_inter_of_adj`: `Lemma tech-7` (all four cases).
- `distLayer_inter_refined_empty_empty`, `distLayer_inter_refined_empty_self`,
  `distLayer_inter_refined_nonempty_ne`, `distLayer_inter_refined_nonempty_eq_lt`,
  `distLayer_inter_refined_nonempty_eq_dim`, `distLayer_inter_refined`: `Lemma tech-7bis`.
- `distLayer_inter_eq_empty_of_lt_pred`, `distLayer_inter_unique_ge`,
  `distLayer_eq_union_inter_pred_or_unique`, `distLayer_eq_inter_pred_of_forall_ge_empty`:
  `Proposition v2-first` and the triangle-inequality partition along `w ∈ S_1(v)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Sections 2.2, 3.1,
and 3.3:
- Lines 205–206: `distLayer_inter_eq_empty_of_lt_pred`, `distLayer_eq_biUnion_inter_ge_pred`.
- `Proposition v2-first` (lines 212–226, proof lines 897–898): `distLayer_inter_unique_ge`,
  `distLayer_eq_union_inter_pred_or_unique`, `distLayer_eq_inter_pred_of_forall_ge_empty`.
- `Lemma tech-7` (lines 742–821): `distLayer_inter_pred`, `distLayer_inter_dim_kautz`,
  `distLayer_inter_dim_deBruijn`, `distLayer_inter_of_le_of_lt_dim`, `distLayer_inter_of_adj`.
- `Lemma tech-7bis` (lines 823–880): `distLayer_inter_refined_empty_empty`,
  `distLayer_inter_refined_empty_self`, `distLayer_inter_refined_nonempty_ne`,
  `distLayer_inter_refined_nonempty_eq_lt`, `distLayer_inter_refined_nonempty_eq_dim`,
  `distLayer_inter_refined`.
  (Standard index preconditions `1 ≤ i` for `S_{i-1}` and `S_{i-1,j}(w)` are stated explicitly
  in Lean, while `Finset.Ico (i - 1) j` matches `⋃_{k=i-1}^{j-1}` for all `1 ≤ i ≤ j`.)

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section LemmaTech7

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma minimalWalkLayer_pred_kautz_empty (hD : 1 ≤ D)
    (u : NetworkVertex .kautz α D) :
    minimalWalkLayer .kautz D u (D - 1) D = ∅ := by
  apply minimalWalkLayer_eq_empty_of_not_cond
  rintro ⟨_, _, hsub, _⟩
  by_cases hne : (walkLayer .kautz D u (D - 1)).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hzD := hsub hz
    rw [mem_walkLayer_iff_of_le hD (by omega)] at hz
    rw [mem_walkLayer_iff_of_le hD (le_refl D)] at hzD
    have hdrop1 : u.seq.drop (D - 1) =
        [u.seq[D - 1]'(by rw [u.length_seq]; omega)] := by
      apply List.ext_getElem
      · simp [u.length_seq]; omega
      · intro k hk1 _
        simp only [List.length_drop, u.length_seq] at hk1
        have hk0 : k = 0 := by omega
        subst hk0
        simp
    have htake1 : z.seq.take (D - (D - 1)) =
        [z.seq[0]'(by rw [z.length_seq]; omega)] := by
      apply List.ext_getElem
      · rw [List.length_take_of_le (by rw [z.length_seq]; omega), List.length_singleton]
        omega
      · intro k hk1 _
        rw [List.length_take_of_le (by rw [z.length_seq]; omega)] at hk1
        have hk0 : k = 0 := by omega
        subst hk0
        simp
    have heq := hz.1
    rw [hdrop1, htake1, List.cons.injEq] at heq
    apply hzD.2 rfl rfl
    rw [getLast?_eq_some_getElem u hD, head?_eq_some_getElem z hD, heq.1]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hu0 : u ∈ walkLayer .kautz D u (D - 1) := by
      by_cases hD1 : D = 1
      · subst hD1; simp
      · exfalso
        have hchain := List.isChain_iff_getElem.mp u.isChain_seq_of_kautz 0
          (by rw [u.length_seq]; omega)
        have hne_alpha : Nontrivial α :=
          ⟨⟨u.seq[0]'(by rw [u.length_seq]; omega), u.seq[1]'(by rw [u.length_seq]; omega),
            hchain⟩⟩
        exact hne.subset (walkLayer_nonempty_of_nontrivial hD u (D - 1)).some_mem
    have : u ∈ (∅ : Set (NetworkVertex .kautz α D)) := hne ▸ hu0
    exact this

/-- **Lemma `tech-7` (part 1)**: For `w ∈ S_1(v)` and `1 ≤ i ≤ D`,
`S_i^⋆(v) ∩ S_{i-1}^⋆(w) = S_{i-1}(w) \ ⋃_{k=0}^{i-1} S_{k,i}(v)`. -/
theorem distLayer_inter_pred (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w (i - 1) =
      walkLayer kind D w (i - 1) \ ⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i := by
  rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD v hiD,
    distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w (by omega)]
  have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
  have hsub_union :
      (⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D w k (i - 1)) ⊆
        ⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i := by
    intro u hu
    simp only [Set.mem_iUnion, Finset.mem_range] at hu ⊢
    obtain ⟨k, hk, huk⟩ := hu
    obtain ⟨k', hk', hsub_k⟩ :=
      minimalWalkLayer_pred_subset_minimalWalkLayer hD hw hi1 hiD (by omega) ⟨u, huk⟩
    exact ⟨k', by omega, hsub_k huk⟩
  ext u
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hnv⟩, hw_mem, _⟩
    exact ⟨hw_mem, hnv⟩
  · rintro ⟨hw_mem, hnv⟩
    refine ⟨⟨hsub_wi hw_mem, hnv⟩, hw_mem, fun ⟨k, hk, huk⟩ ↦ hnv ?_⟩
    have hmem := hsub_union (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, huk⟩)
    simpa only [Set.mem_iUnion, Finset.mem_range] using hmem

/-- **Lemma `tech-7` (part 2)**: In `K(d, D)`, for `w ∈ S_1(v)` (`1 ≤ D`),
`S_D^⋆(v) ∩ S_D^⋆(w) = (S_D(v) ∩ S_D(w)) \ ⋃_{k=0}^{D-2} S_{k,D}(v)`. -/
theorem distLayer_inter_dim_kautz (hD : 1 ≤ D) {v w : NetworkVertex .kautz α D}
    (hw : w ∈ walkLayer .kautz D v 1) :
    (networkDigraph .kautz α D).distLayer v D ∩ (networkDigraph .kautz α D).distLayer w D =
      (walkLayer .kautz D v D ∩ walkLayer .kautz D w D) \
        ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .kautz D v k D := by
  rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD v (le_refl D),
    distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w (le_refl D)]
  have hrange_split : ∀ u : NetworkVertex .kautz α D,
      (⋃ k ∈ Finset.range D, minimalWalkLayer .kautz D u k D) =
        ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .kautz D u k D := by
    intro u
    ext z
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hzk⟩
      by_cases hk_eq : k = D - 1
      · subst hk_eq
        rw [minimalWalkLayer_pred_kautz_empty hD u] at hzk
        cases hzk
      · exact ⟨k, by omega, hzk⟩
    · rintro ⟨k, hk, hzk⟩
      exact ⟨k, by omega, hzk⟩
  rw [hrange_split v, hrange_split w]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨hzv, hnv⟩, hzw, _⟩
    exact ⟨⟨hzv, hzw⟩, hnv⟩
  · rintro ⟨⟨hzv, hzw⟩, hnv⟩
    refine ⟨⟨hzv, hnv⟩, hzw, fun ⟨k, hk, hzk⟩ ↦ hnv ?_⟩
    obtain ⟨k', hk', hsub⟩ :=
      minimalWalkLayer_inter_walkLayer_lt_pred hD hw (le_refl D) (by omega) ⟨z, hzk, hzv⟩
    by_cases hk'_eq : k' = D - 1
    · exfalso
      have hzk' := hsub hzk
      rw [hk'_eq, minimalWalkLayer_pred_kautz_empty hD v] at hzk'
      exact hzk'
    · exact ⟨k', by omega, hsub hzk⟩

/-- **Lemma `tech-7` (part 3)**: In `B(d, D)`, for `w ∈ S_1(v)` (`1 ≤ D`),
`S_D^⋆(v) ∩ S_D^⋆(w) = Set.univ \ (S_{D-1}(v) ∪ S_{D-1}(w) ∪ ⋃_{k=0}^{D-2} S_{k,D}(v))`. -/
theorem distLayer_inter_dim_deBruijn (hD : 1 ≤ D) {v w : NetworkVertex .deBruijn α D}
    (hw : w ∈ walkLayer .deBruijn D v 1) :
    (networkDigraph .deBruijn α D).distLayer v D ∩
        (networkDigraph .deBruijn α D).distLayer w D =
      Set.univ \
        (walkLayer .deBruijn D v (D - 1) ∪ walkLayer .deBruijn D w (D - 1) ∪
          ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .deBruijn D v k D) := by
  rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD v (le_refl D),
    distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w (le_refl D),
    walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D),
    walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D)]
  have hrange_split : ∀ u : NetworkVertex .deBruijn α D,
      (⋃ k ∈ Finset.range D, minimalWalkLayer .deBruijn D u k D) =
        walkLayer .deBruijn D u (D - 1) ∪
          ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .deBruijn D u k D := by
    intro u
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hzk⟩
      by_cases hk_eq : k = D - 1
      · left; rwa [hk_eq, minimalWalkLayer_pred_deBruijn_dim hD u] at hzk
      · right; exact ⟨k, by omega, hzk⟩
    · rintro (hz | ⟨k, hk, hzk⟩)
      · refine ⟨D - 1, by omega, ?_⟩
        rwa [minimalWalkLayer_pred_deBruijn_dim hD u]
      · exact ⟨k, by omega, hzk⟩
  rw [hrange_split v, hrange_split w]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_iUnion,
    Finset.mem_range, true_and, not_or, not_exists]
  constructor
  · rintro ⟨⟨hnv1, hnv2⟩, ⟨hnw1, _⟩⟩
    exact ⟨⟨hnv1, hnw1⟩, hnv2⟩
  · rintro ⟨⟨hnv1, hnw1⟩, hnv2⟩
    refine ⟨⟨hnv1, hnv2⟩, hnw1, fun k hk hzk ↦ ?_⟩
    obtain ⟨k', hk', hsub⟩ :=
      minimalWalkLayer_inter_walkLayer_lt_pred hD hw (le_refl D) (by omega)
        ⟨z, hzk, by rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]; trivial⟩
    have hzk' := hsub hzk
    by_cases hk'_eq : k' = D - 1
    · rw [hk'_eq, minimalWalkLayer_pred_deBruijn_dim hD v] at hzk'
      exact hnv1 hzk'
    · exact hnv2 k' (by omega) hzk'

/-- **Lemma `tech-7` (part 4)**: For `w ∈ S_1(v)`, `i ≤ j ≤ D`, `i < D`, and
`S_i(v) ∩ S_j(w) ≠ ∅`,
`S_i^⋆(v) ∩ S_j^⋆(w) = S_i(v) \ ((⋃_{k=0}^{i-1} S_{k,i}(v)) ∪ (⋃_{k ∈ [i-1, j)} S_{k,j}(w)))`.
-/
theorem distLayer_inter_of_le_of_lt_dim (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i j : ℕ} (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
      walkLayer kind D v i \
        ((⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i) ∪
          ⋃ k ∈ Finset.Ico (i - 1) j, minimalWalkLayer kind D w k j) := by
  rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD v hi_lt.le,
    distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w hjD]
  have hsub_ij : walkLayer kind D v i ⊆ walkLayer kind D w j := by
    obtain ⟨z, hzv, hzw⟩ := hne
    rcases eq_or_lt_of_le hjD with hj_eq | hj_lt
    · rw [hj_eq] at hzw ⊢
      cases kind with
      | deBruijn =>
        rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D)]
        exact Set.subset_univ _
      | kautz =>
        rcases walkLayer_subset_or_disjoint_of_lt_dim hD v w hi_lt with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hzv hzw)
    · rcases walkLayer_subset_or_disjoint_of_lt hD v w hij hj_lt with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hzv hzw)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hzv, hnv⟩, _, hnw⟩
    refine ⟨hzv, fun hbad ↦ ?_⟩
    rcases hbad with h1 | ⟨k, hk, hzk⟩
    · exact hnv h1
    · exact hnw ⟨k, hk.2, hzk⟩
  · rintro ⟨hzv, hnot⟩
    refine ⟨⟨hzv, fun h ↦ hnot (Or.inl h)⟩, hsub_ij hzv, fun ⟨k, hk, hzk⟩ ↦ ?_⟩
    by_cases hki : k + 1 < i
    · obtain ⟨k', hk', hsub⟩ :=
        minimalWalkLayer_inter_walkLayer_lt_pred hD hw hi_lt.le hki ⟨z, hzk, hzv⟩
      exact hnot (Or.inl ⟨k', by omega, hsub hzk⟩)
    · exact hnot (Or.inr ⟨k, ⟨by omega, hk⟩, hzk⟩)

/-- **Lemma `tech-7` (combined form)**: Bundles all four cases of `Lemma tech-7`. -/
theorem distLayer_inter_of_adj (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i j : ℕ} (hi : i ≤ D) (hj : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty) :
    (1 ≤ i → j = i - 1 →
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
        walkLayer kind D w (i - 1) \
          ⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i) ∧
    (i = D → j = D → kind = .kautz →
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
        (walkLayer kind D v D ∩ walkLayer kind D w D) \
          ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer kind D v k D) ∧
    (i = D → j = D → kind = .deBruijn →
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
        Set.univ \
          (walkLayer kind D v (D - 1) ∪ walkLayer kind D w (D - 1) ∪
            ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer kind D v k D)) ∧
    (i ≤ j → i < D →
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
        walkLayer kind D v i \
          ((⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i) ∪
            ⋃ k ∈ Finset.Ico (i - 1) j, minimalWalkLayer kind D w k j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hi1 hj_eq; subst hj_eq; exact distLayer_inter_pred hD hw hi1 hi
  · intro hi_eq hj_eq hk; rw [hi_eq, hj_eq]; subst hk; exact distLayer_inter_dim_kautz hD hw
  · intro hi_eq hj_eq hk; rw [hi_eq, hj_eq]; subst hk; exact distLayer_inter_dim_deBruijn hD hw
  · intro hij hi_lt; exact distLayer_inter_of_le_of_lt_dim hD hw hij hi_lt hj hne

end LemmaTech7

section LemmaTech7Bis

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

lemma minimalWalkLayer_pred_nonempty_iff_subseq [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) (hi_lt : i < D) :
    (minimalWalkLayer kind D v (i - 1) i).Nonempty ↔
      v.subseq i (D - 1) = v.subseq (i + 1) D := by
  have hne_w : (walkLayer kind D v (i - 1)).Nonempty := by
    have hpos : 0 < (walkLayerFinset kind D v (i - 1)).card := by
      rw [card_walkLayerFinset hcard v (by omega)]
      exact pow_pos (by omega) _
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_walkLayerFinset.mp hw⟩
  have hmin_iff : (minimalWalkLayer kind D v (i - 1) i).Nonempty ↔
      minimalWalkLayer kind D v (i - 1) i = walkLayer kind D v (i - 1) :=
    ⟨minimalWalkLayer_eq_walkLayer_of_nonempty, fun h ↦ by rw [h]; exact hne_w⟩
  have hseq := minimalWalkLayer_eq_walkLayer_iff_subseq hd hcard hD v (k := i - 1) (i := i)
    (by omega) hi_lt.le (Or.inl hi_lt)
  simp only [show i - 1 + 1 = i by omega, show D - (i - (i - 1)) = D - 1 by omega] at hseq
  refine hmin_iff.trans (hseq.trans ?_)
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj1 hj2 ↦ by omega⟩⟩

private lemma distLayer_inter_refined_core (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hi_lt : i < D) (hjD : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j)) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
      walkLayer kind D v i \
        ((⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪
          (minimalWalkLayer kind D v (i - 1) i ∪
            (minimalWalkLayer kind D w (i - 1) j ∩ walkLayer kind D v i))) := by
  rw [distLayer_inter_of_le_of_lt_dim hD hw hij hi_lt hjD hne]
  have hsub_empty : ∀ k, i ≤ k → k < j →
      minimalWalkLayer kind D w k j ∩ walkLayer kind D v i = ∅ := by
    intro k hik hkj
    rw [Set.eq_empty_iff_forall_notMem]
    intro z ⟨hzk, hzv⟩
    have hsub := (minimalWalkLayer_inter_walkLayer_of_lt_dim hD v w hi_lt.le (by omega)
      ⟨z, hzk, hzv⟩).2.1 hik
    exact hnsub k hik hkj hsub
  have hsplit_v :
      (⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i) =
        (⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪
          minimalWalkLayer kind D v (i - 1) i := by
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hzk⟩
      by_cases hkeq : k = i - 1
      · right; rwa [← hkeq]
      · left; exact ⟨k, by omega, hzk⟩
    · rintro (⟨k, hk, hzk⟩ | hzk)
      · exact ⟨k, by omega, hzk⟩
      · exact ⟨i - 1, by omega, hzk⟩
  rw [hsplit_v]
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨hzv, hnot⟩
    refine ⟨hzv, fun hbad ↦ hnot ?_⟩
    rcases hbad with h1 | (h2 | ⟨h3, _⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨i - 1, ⟨le_refl _, by omega⟩, h3⟩
  · rintro ⟨hzv, hnot⟩
    refine ⟨hzv, fun hbad ↦ hnot ?_⟩
    rcases hbad with (h1 | h2) | ⟨k, ⟨hk1, hk2⟩, hzk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · by_cases hkeq : k = i - 1
      · rw [hkeq] at hzk
        exact Or.inr (Or.inr ⟨hzk, hzv⟩)
      · exfalso
        have hmem : z ∈ minimalWalkLayer kind D w k j ∩ walkLayer kind D v i := ⟨hzk, hzv⟩
        rw [hsub_empty k (by omega) hk2] at hmem
        exact hmem

/-- **Lemma `tech-7bis` (case 1)**: When `S_{i-1,j}(w) = ∅` and `v_{[i,D-1]} ≠ v_{[i+1,D]}`,
`S' = ∅`. -/
theorem distLayer_inter_refined_empty_empty [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j))
    (hw_empty : minimalWalkLayer kind D w (i - 1) j = ∅)
    (hv_ne : v.subseq i (D - 1) ≠ v.subseq (i + 1) D) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
      walkLayer kind D v i \ ⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i := by
  have hv_empty : minimalWalkLayer kind D v (i - 1) i = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1
      hi_lt]
    exact hv_ne
  rw [distLayer_inter_refined_core hD hw hi1 hij hi_lt hjD hne hnsub, hv_empty, hw_empty,
    Set.empty_inter, Set.union_empty, Set.union_empty]

/-- **Lemma `tech-7bis` (case 2)**: When `S_{i-1,j}(w) = ∅` and `v_{[i,D-1]} = v_{[i+1,D]}`,
`S' = S_{i-1}(v)`. -/
theorem distLayer_inter_refined_empty_self [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j))
    (hw_empty : minimalWalkLayer kind D w (i - 1) j = ∅)
    (hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
      walkLayer kind D v i \
        ((⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪
          walkLayer kind D v (i - 1)) := by
  have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
    (minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt).mpr hv_eq
  rw [distLayer_inter_refined_core hD hw hi1 hij hi_lt hjD hne hnsub,
    minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne, hw_empty, Set.empty_inter, Set.union_empty]

/-- **Lemma `tech-7bis` (case 3)**: When `S_{i-1,j}(w) ≠ ∅` and `v_{[i,D-1]} ≠ v_{[i+1,D]}`,
`S' = S_{i-1}(w)`. -/
theorem distLayer_inter_refined_nonempty_ne [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j))
    (hw_ne : (minimalWalkLayer kind D w (i - 1) j).Nonempty)
    (hv_ne : v.subseq i (D - 1) ≠ v.subseq (i + 1) D) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
      walkLayer kind D v i \
        ((⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪
          walkLayer kind D w (i - 1)) := by
  have hv_empty : minimalWalkLayer kind D v (i - 1) i = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1
      hi_lt]
    exact hv_ne
  have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
  rw [distLayer_inter_refined_core hD hw hi1 hij hi_lt hjD hne hnsub, hv_empty,
    minimalWalkLayer_eq_walkLayer_of_nonempty hw_ne, Set.inter_eq_left.mpr hsub_wi, Set.empty_union]

/-- **Lemma `tech-7bis` (case 4)**: When `S_{i-1,j}(w) ≠ ∅`, `v_{[i,D-1]} = v_{[i+1,D]}`, and
`j < D`, `S' = S_{i-1}(v) = S_{i-1}(w)` and `j = i`. -/
theorem distLayer_inter_refined_nonempty_eq_lt [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hi_lt : i < D) (hj_lt : j < D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j))
    (hw_ne : (minimalWalkLayer kind D w (i - 1) j).Nonempty)
    (hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
        walkLayer kind D v i \
          ((⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪
            walkLayer kind D v (i - 1)) ∧
      walkLayer kind D v (i - 1) = walkLayer kind D w (i - 1) ∧ j = i := by
  have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
    (minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt).mpr hv_eq
  have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
  have hw_eq := minimalWalkLayer_eq_walkLayer_of_nonempty hw_ne
  obtain ⟨z, hzw⟩ := hw_ne
  have hne_inter : (minimalWalkLayer kind D w (i - 1) j ∩ walkLayer kind D v i).Nonempty :=
    ⟨z, hzw, hsub_wi (by rw [← hw_eq]; exact hzw)⟩
  have h5 := minimalWalkLayer_inter_walkLayer_pred_of_lt hd hcard hD hw hi1 hij hj_lt hne_inter
  have hv_nonempty_str : minimalWalkLayer kind D v (i - 1) i ≠ ∅ := hv_ne.ne_empty
  have hj_eq : j = i := by
    rcases h5.1 with h | h
    · exact (hv_nonempty_str h).elim
    · exact h.2
  have hvw_eq : walkLayer kind D v (i - 1) = walkLayer kind D w (i - 1) :=
    (h5.2 hv_ne).2.2
  refine ⟨?_, hvw_eq, hj_eq⟩
  rw [distLayer_inter_refined_core hD hw hi1 hij hi_lt hj_lt.le hne hnsub,
    minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne, hw_eq, Set.inter_eq_left.mpr hsub_wi,
    hvw_eq, Set.union_self]

/-- **Lemma `tech-7bis` (case 5)**: When `S_{i-1,D}(w) ≠ ∅` and `v_{[i,D-1]} = v_{[i+1,D]}`
(`j = D`), `S' = S_{i-1}(v) ∪ S_{i-1}(w)` and `S_{i-1}(v) ∩ S_{i-1}(w) = ∅`. -/
theorem distLayer_inter_refined_nonempty_eq_dim [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hi_lt : i < D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w D).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < D → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k D))
    (hw_ne : (minimalWalkLayer kind D w (i - 1) D).Nonempty)
    (hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w D =
        walkLayer kind D v i \
          ((⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪
            (walkLayer kind D v (i - 1) ∪ walkLayer kind D w (i - 1))) ∧
      Disjoint (walkLayer kind D v (i - 1)) (walkLayer kind D w (i - 1)) := by
  have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
    (minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt).mpr hv_eq
  have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
  have hw_eq := minimalWalkLayer_eq_walkLayer_of_nonempty hw_ne
  obtain ⟨z, hzw⟩ := hw_ne
  have hne_inter : (minimalWalkLayer kind D w (i - 1) D ∩ walkLayer kind D v i).Nonempty :=
    ⟨z, hzw, hsub_wi (by rw [← hw_eq]; exact hzw)⟩
  have h5 := minimalWalkLayer_inter_walkLayer_pred_dim hd hcard hD hw hi1 hi_lt.le hne_inter
  have hwv_ne :
      w.seq[D - 1]'(by rw [w.length_seq]; omega) ≠
        v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
    intro heq
    have hi_eq := (h5.2 hv_ne heq).1
    omega
  have hdisj : Disjoint (walkLayer kind D v (i - 1)) (walkLayer kind D w (i - 1)) := by
    rcases walkLayer_subset_or_disjoint_of_lt hD v w (le_refl (i - 1)) (by omega) with
      hsub | hdisj
    · exfalso
      rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w (le_refl (i - 1)) (by omega)] at hsub
      have hlen1 : D - i < (v.subseq (i - 1 + 1) (D - (i - 1 - (i - 1)))).length := by
        rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
      have hlen2 : D - i < (w.subseq (i - 1 + 1) D).length := by
        rw [w.length_subseq (by omega) (by omega) (le_refl D)]; omega
      have ha := v.getElem_subseq (a := i - 1 + 1) (b := D - (i - 1 - (i - 1))) (k := D - i)
        (by omega) (by omega)
      have hb := w.getElem_subseq (a := i - 1 + 1) (b := D) (k := D - i) (by omega) (by omega)
      have hget : (v.subseq (i - 1 + 1) (D - (i - 1 - (i - 1))))[D - i]? =
          (w.subseq (i - 1 + 1) D)[D - i]? := congrArg (fun l : List α ↦ l[D - i]?) hsub
      rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, ha, hb,
        Option.some.injEq] at hget
      apply hwv_ne
      convert hget.symm using 2 <;> omega
    · exact hdisj
  refine ⟨?_, hdisj⟩
  rw [distLayer_inter_refined_core hD hw hi1 hi_lt.le hi_lt (le_refl D) hne hnsub,
    minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne, hw_eq, Set.inter_eq_left.mpr hsub_wi]

/-- **Lemma `tech-7bis` (unified summary)**: Existence of `S' ⊆ S_i(v)` with all five cases. -/
theorem distLayer_inter_refined [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D)
    (hne : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty)
    (hnsub : ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j)) :
    ∃ S' : Set (NetworkVertex kind α D),
      S' ⊆ walkLayer kind D v i ∧
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j =
        walkLayer kind D v i \
          ((⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪ S') ∧
      (minimalWalkLayer kind D w (i - 1) j = ∅ → v.subseq i (D - 1) ≠ v.subseq (i + 1) D →
        S' = ∅) ∧
      (minimalWalkLayer kind D w (i - 1) j = ∅ → v.subseq i (D - 1) = v.subseq (i + 1) D →
        S' = walkLayer kind D v (i - 1)) ∧
      ((minimalWalkLayer kind D w (i - 1) j).Nonempty → v.subseq i (D - 1) ≠ v.subseq (i + 1) D →
        S' = walkLayer kind D w (i - 1)) ∧
      ((minimalWalkLayer kind D w (i - 1) j).Nonempty → v.subseq i (D - 1) = v.subseq (i + 1) D →
        j < D → S' = walkLayer kind D v (i - 1) ∧ S' = walkLayer kind D w (i - 1)) ∧
      ((minimalWalkLayer kind D w (i - 1) j).Nonempty → v.subseq i (D - 1) = v.subseq (i + 1) D →
        j = D → S' = walkLayer kind D v (i - 1) ∪ walkLayer kind D w (i - 1) ∧
          Disjoint (walkLayer kind D v (i - 1)) (walkLayer kind D w (i - 1))) := by
  classical
  let S' := minimalWalkLayer kind D v (i - 1) i ∪
    (minimalWalkLayer kind D w (i - 1) j ∩ walkLayer kind D v i)
  refine ⟨S', ?_, distLayer_inter_refined_core hD hw hi1 hij hi_lt hjD hne hnsub, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine Set.union_subset (minimalWalkLayer_subset_target v (i - 1) i) Set.inter_subset_right
  · intro hw_empty hv_ne
    have hv_empty : minimalWalkLayer kind D v (i - 1) i = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty,
        minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt]
      exact hv_ne
    simp [S', hv_empty, hw_empty]
  · intro hw_empty hv_eq
    have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
      (minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt).mpr hv_eq
    simp [S', minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne, hw_empty]
  · intro hw_ne hv_ne
    have hv_empty : minimalWalkLayer kind D v (i - 1) i = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty,
        minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt]
      exact hv_ne
    have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
      simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
    simp [S', hv_empty, minimalWalkLayer_eq_walkLayer_of_nonempty hw_ne,
      Set.inter_eq_left.mpr hsub_wi]
  · intro hw_ne hv_eq hj_lt
    have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
      (minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt).mpr hv_eq
    have h4 := distLayer_inter_refined_nonempty_eq_lt hd hcard hD hw hi1 hij hi_lt hj_lt hne hnsub
      hw_ne hv_eq
    have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
      simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
    have hvw_eq := h4.2.1
    simp [S', minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne,
      minimalWalkLayer_eq_walkLayer_of_nonempty hw_ne, Set.inter_eq_left.mpr hsub_wi, hvw_eq]
  · intro hw_ne hv_eq hj_eq
    rw [hj_eq] at hw_ne
    have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
      (minimalWalkLayer_pred_nonempty_iff_subseq hd hcard hD v hi1 hi_lt).mpr hv_eq
    have h5 := distLayer_inter_refined_nonempty_eq_dim hd hcard hD hw hi1 hi_lt
      (by rw [hj_eq] at hne; exact hne) (by rw [hj_eq] at hnsub; exact hnsub)
      hw_ne hv_eq
    have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
      simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
    refine ⟨?_, h5.2⟩
    simp [S', hj_eq, minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne,
      minimalWalkLayer_eq_walkLayer_of_nonempty hw_ne, Set.inter_eq_left.mpr hsub_wi]

end LemmaTech7Bis

section PropositionV2First

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Triangle-inequality lower bound along `w ∈ S_1(v)`: `S_i^⋆(v) ∩ S_j^⋆(w) = ∅` whenever
`j + 1 < i`. -/
theorem distLayer_inter_eq_empty_of_lt_pred {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i j : ℕ} (hji : j + 1 < i) :
    (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j = ∅ := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  rw [Set.eq_empty_iff_forall_notMem]
  intro z ⟨hzv, hzw⟩
  rw [hsc.mem_distLayer_iff_dist] at hzv hzw
  rw [walkLayer_one, Digraph.mem_outNeighborSet_iff] at hw
  have htri := hsc.dist_triangle v w z
  have hvw : (networkDigraph kind α D).dist v w ≤ 1 := hsc.dist_le_of_adj hw
  omega

/-- Partition of `S_i^⋆(v)` along `w ∈ S_1(v)` (`1 ≤ i`):
`S_i^⋆(v) = ⋃_{j ∈ [i-1, D]} (S_i^⋆(v) ∩ S_j^⋆(w))`. -/
theorem distLayer_eq_biUnion_inter_ge_pred {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i : ℕ} (hi1 : 1 ≤ i) :
    (networkDigraph kind α D).distLayer v i =
      ⋃ j ∈ Finset.Icc (i - 1) D,
        ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j) := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  ext z
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff]
  constructor
  · intro hzv
    have hle : (networkDigraph kind α D).dist w z ≤ D := by
      rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
      exact Digraph.edist_le_ediam.trans (ediam_networkDigraph_le kind α D)
    refine ⟨(networkDigraph kind α D).dist w z, ⟨?_, hle⟩, hzv,
      (hsc.mem_distLayer_iff_dist).mpr rfl⟩
    have hzw_mem : z ∈ (networkDigraph kind α D).distLayer w ((networkDigraph kind α D).dist w z) :=
      (hsc.mem_distLayer_iff_dist).mpr rfl
    by_contra hlt
    have hbad : z ∈ (∅ : Set (NetworkVertex kind α D)) :=
      (distLayer_inter_eq_empty_of_lt_pred hw
        (show (networkDigraph kind α D).dist w z + 1 < i by omega)) ▸ ⟨hzv, hzw_mem⟩
    exact hbad
  · rintro ⟨_, _, hzv, _⟩
    exact hzv

/-- **Proposition `v2-first` (uniqueness for arbitrary `w`)**: Given `v, w : NetworkVertex` and
`i ≤ D` (`1 ≤ D`), there exists at most one `j₀` with `i ≤ j₀ ≤ D` such that
`S_i^⋆(v) ∩ S_{j₀}^⋆(w) ≠ ∅`. -/
theorem distLayer_inter_unique_ge (hD : 1 ≤ D) (v w : NetworkVertex kind α D)
    {i j₁ j₂ : ℕ} (hij₁ : i ≤ j₁) (hij₂ : i ≤ j₂) (hj₁D : j₁ ≤ D) (hj₂D : j₂ ≤ D)
    (hne₁ : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j₁).Nonempty)
    (hne₂ : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j₂).Nonempty) :
    j₁ = j₂ := by
  by_contra hne_j
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this hij₂ hij₁ hj₂D hj₁D hne₂ hne₁ (Ne.symm hne_j)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_j))
  have hj₁_lt : j₁ < D := lt_of_lt_of_le hlt hj₂D
  have hi_lt : i < D := lt_of_le_of_lt hij₁ hj₁_lt
  obtain ⟨z₁, hz₁v, hz₁w⟩ := hne₁
  obtain ⟨z₂, hz₂v, hz₂w⟩ := hne₂
  rw [distLayer_eq_walkLayer_sdiff] at hz₁v hz₁w hz₂v hz₂w
  have hsub_ij : walkLayer kind D v i ⊆ walkLayer kind D w j₁ := by
    rcases walkLayer_subset_or_disjoint_of_lt hD v w hij₁ hj₁_lt with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hz₁v.1 hz₁w.1)
  have hz₂w₁ : z₂ ∈ walkLayer kind D w j₁ := hsub_ij hz₂v.1
  exact hz₂w.2 (Set.mem_iUnion₂.mpr ⟨j₁, Finset.mem_range.mpr hlt, hz₂w₁⟩)

/-- **Proposition `v2-first` (part 1)**: When `w ∈ S_1(v)`, `1 ≤ i ≤ D`, and there exists `j₀`
with `i ≤ j₀ ≤ D` and `S_i^⋆(v) ∩ S_{j₀}^⋆(w) ≠ ∅`, then `j₀` is unique and `S_i^⋆(v)` equals
`(S_i^⋆(v) ∩ S_{i-1}^⋆(w)) ∪ (S_i^⋆(v) ∩ S_{j₀}^⋆(w))` (simplifying to `S_i^⋆(v) ∩ S_{j₀}^⋆(w)`
when `S_i^⋆(v) ∩ S_{i-1}^⋆(w) = ∅`). -/
theorem distLayer_eq_union_inter_pred_or_unique (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i j₀ : ℕ} (hi1 : 1 ≤ i) (hij₀ : i ≤ j₀) (hj₀D : j₀ ≤ D)
    (hne : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j₀).Nonempty) :
    (∀ j, i ≤ j → j ≤ D →
      ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j).Nonempty →
      j = j₀) ∧
    (networkDigraph kind α D).distLayer v i =
      ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w (i - 1)) ∪
        ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j₀) ∧
    ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w (i - 1) = ∅ →
      (networkDigraph kind α D).distLayer v i =
        (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j₀) := by
  have huniq : ∀ j, i ≤ j → j ≤ D →
      ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j).Nonempty →
      j = j₀ :=
    fun j hij hjD hne_j ↦ distLayer_inter_unique_ge hD v w hij hij₀ hjD hj₀D hne_j hne
  have hunion : (networkDigraph kind α D).distLayer v i =
      ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w (i - 1)) ∪
        ((networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j₀) := by
    have hpart := distLayer_eq_biUnion_inter_ge_pred hw hi1
    ext z
    constructor
    · intro hzv
      have hzv' := hzv
      rw [hpart, Set.mem_iUnion₂] at hzv'
      obtain ⟨j, hjIcc, hmem⟩ := hzv'
      rw [Finset.mem_Icc] at hjIcc
      by_cases hjp : j = i - 1
      · left; rwa [← hjp]
      · have hj_eq : j = j₀ := huniq j (by omega) hjIcc.2 ⟨z, hmem⟩
        right; rwa [← hj_eq]
    · rintro (⟨hzv, _⟩ | ⟨hzv, _⟩) <;> exact hzv
  refine ⟨huniq, hunion, fun hempty ↦ ?_⟩
  conv_lhs => rw [hunion, hempty, Set.empty_union]

/-- **Proposition `v2-first` (part 2)**: When `w ∈ S_1(v)`, `1 ≤ i`, and
`S_i^⋆(v) ∩ S_j^⋆(w) = ∅` for all `i ≤ j ≤ D`, we have `S_i^⋆(v) = S_i^⋆(v) ∩ S_{i-1}^⋆(w)`. -/
theorem distLayer_eq_inter_pred_of_forall_ge_empty {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {i : ℕ} (hi1 : 1 ≤ i)
    (hempty : ∀ j, i ≤ j → j ≤ D →
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j = ∅) :
    (networkDigraph kind α D).distLayer v i =
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w (i - 1) := by
  have hpart := distLayer_eq_biUnion_inter_ge_pred hw hi1
  ext z
  constructor
  · intro hzv
    have hzv' := hzv
    rw [hpart, Set.mem_iUnion₂] at hzv'
    obtain ⟨j, hjIcc, hmem⟩ := hzv'
    rw [Finset.mem_Icc] at hjIcc
    by_cases hjp : j = i - 1
    · rwa [← hjp]
    · exfalso
      have hbad := hempty j (by omega) hjIcc.2
      rw [hbad] at hmem
      exact hmem
  · intro hmem; exact hmem.1

end PropositionV2First

end Papers.arxiv_2203_09918
