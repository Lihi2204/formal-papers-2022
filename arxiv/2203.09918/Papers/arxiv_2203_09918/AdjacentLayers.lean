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

public import Papers.arxiv_2203_09918.LayerInclusion

/-!
# Adjacent-Vertex Minimal Walk-Layer Structure

This module formalizes the technical comparison lemmas relating minimal walk layers
`S_{k,j}(w)` from an out-neighbor `w ∈ S_1(v)` to the walk and minimal layers from `v`,
corresponding to Section 3.1 (`Lemma tech-5` and `Lemma tech-6`).

## Main declarations

- `minimalWalkLayer_dim_inter_walkLayer`, `minimalWalkLayer_inter_walkLayer_of_lt_dim`,
  `minimalWalkLayer_inter_walkLayer_eq`, `minimalWalkLayer_inter_walkLayer_pred_self`,
  `minimalWalkLayer_inter_walkLayer_pred_of_lt`, `minimalWalkLayer_inter_walkLayer_pred_dim`,
  `minimalWalkLayer_inter_walkLayer_lt_pred`: `Lemma tech-5` (parts (1), (2), and (2.a)–(2.e)).
- `minimalWalkLayer_pred_subset_minimalWalkLayer`: `Lemma tech-6`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 3.1:
- `Lemma tech-5` (lines 684–730): `minimalWalkLayer_dim_inter_walkLayer`,
  `minimalWalkLayer_inter_walkLayer_of_lt_dim`, `minimalWalkLayer_inter_walkLayer_eq`,
  `minimalWalkLayer_inter_walkLayer_pred_self`, `minimalWalkLayer_inter_walkLayer_pred_of_lt`,
  `minimalWalkLayer_inter_walkLayer_pred_dim`, `minimalWalkLayer_inter_walkLayer_lt_pred`.
  (The standard index precondition `1 ≤ i` in parts `(2.c)` and `(2.d)` for `k = i - 1` is made
  explicit in Lean.)
- `Lemma tech-6` (lines 732–739): `minimalWalkLayer_pred_subset_minimalWalkLayer`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section AdjacentMinimalLayers

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma walkLayer_subset_minimalWalkLayer_of_lt
    (v : NetworkVertex kind α D) {a i : ℕ} (ha : a < i) (hi : i ≤ D)
    (hsub : walkLayer kind D v a ⊆ walkLayer kind D v i) :
    ∃ k' ≤ i - 1,
      minimalWalkLayer kind D v k' i = walkLayer kind D v k' ∧
        walkLayer kind D v a ⊆ minimalWalkLayer kind D v k' i := by
  classical
  let S : Finset ℕ := (Finset.range i).filter (fun l ↦
    a ≤ l ∧ walkLayer kind D v a ⊆ walkLayer kind D v l ∧
      walkLayer kind D v l ⊆ walkLayer kind D v i)
  have haS : a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ha, le_refl a, Set.Subset.rfl, hsub⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  let k' := S.max' hSne
  have hk'_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hk'_lt : k' < i := Finset.mem_range.mp hk'_mem.1
  have hmin : minimalWalkLayer kind D v k' i = walkLayer kind D v k' := by
    refine minimalWalkLayer_eq_walkLayer_of_cond hk'_lt.le hi hk'_mem.2.2.2
      fun j hkj hji hji_sub hkj_sub ↦ ?_
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hji, hk'_mem.2.1.trans hkj.le, hk'_mem.2.2.1.trans hkj_sub, hji_sub⟩
    have hle := Finset.le_max' S j hjS
    omega
  refine ⟨k', by omega, hmin, ?_⟩
  rw [hmin]
  exact hk'_mem.2.2.1

/-- **Lemma `tech-5` (part 1)**: Assume `k = D` (`k ≤ j ≤ D`), `w ∈ S_1(v)`, and
`S_{k,j}(w) ∩ S_i(v) ≠ ∅`. Then `S_{k,j}(w) = S_D(w)`; if `i = D`, then `S_{k,j}(w) = S_i(v)` in
`B(d, D)` and `S_{k,j}(w) ≠ S_i(v)` in `K(d, D)`; and if `i < D`, then `S_i(v) ⊆ S_{k,j}(w)`. -/
theorem minimalWalkLayer_dim_inter_walkLayer [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hj_ge : D ≤ j) (hj_le : j ≤ D)
    (hne : (minimalWalkLayer kind D w D j ∩ walkLayer kind D v i).Nonempty) :
    minimalWalkLayer kind D w D j = walkLayer kind D w D ∧
      (i = D → (kind = .deBruijn → minimalWalkLayer kind D w D j = walkLayer kind D v i) ∧
        (kind = .kautz → minimalWalkLayer kind D w D j ≠ walkLayer kind D v i)) ∧
      (i < D → walkLayer kind D v i ⊆ minimalWalkLayer kind D w D j) := by
  classical
  have hj_eq : j = D := le_antisymm hj_le hj_ge
  rw [hj_eq] at hne ⊢
  have hmin : minimalWalkLayer kind D w D D = walkLayer kind D w D :=
    minimalWalkLayer_self (le_refl D)
  refine ⟨hmin, ?_, ?_⟩
  · intro hi_eq
    rw [hmin, hi_eq]
    constructor
    · intro hkind
      subst hkind
      rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D),
        walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
    · intro hkind
      subst hkind
      have hvw_last : v.seq.getLast? ≠ w.seq.getLast? := by
        rcases eq_or_lt_of_le hD with hD1 | hD2
        · rw [mem_walkLayer_iff_of_le hD hD] at hw
          have hlast := hw.2 rfl hD1
          have hw_head_last : w.seq.head? = w.seq.getLast? := by
            rw [head?_eq_some_getElem w hD, getLast?_eq_some_getElem w hD]
            congr 2; omega
          rwa [← hw_head_last]
        · have hadj := getElem_of_mem_walkLayer_one hD hw (j := D - 2) (by omega)
          have hchain := List.isChain_iff_getElem.mp w.isChain_seq_of_kautz (D - 2)
            (by rw [w.length_seq]; omega)
          rw [getLast?_eq_some_getElem v hD, getLast?_eq_some_getElem w hD, ne_eq,
            Option.some.injEq]
          intro heq
          apply hchain
          rw [hadj]
          convert heq using 2 <;> omega
      exact ((walkLayer_kautz_dim_inter hd hcard hD v w).2.2 hvw_last).1.symm
  · intro hilt
    rw [hmin]
    cases kind with
    | deBruijn =>
      rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D)]
      exact Set.subset_univ _
    | kautz =>
      obtain ⟨z, hzw, hzv⟩ := id hne
      rw [hmin] at hzw
      rcases walkLayer_subset_or_disjoint_of_lt_dim hD v w hilt with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hzv hzw)

/-- **Lemma `tech-5` (part 2, general inclusion dichotomy)**: Assume `k ≠ D` (`k ≤ j ≤ D`),
`i ≤ D`, and `S_{k,j}(w) ∩ S_i(v) ≠ ∅`. Then `S_{k,j}(w) = S_k(w)`; if `i ≤ k`, then
`S_i(v) ⊆ S_{k,j}(w)`; and if `k < i`, then `S_{k,j}(w) ⊆ S_i(v)`. -/
theorem minimalWalkLayer_inter_walkLayer_of_lt_dim (hD : 1 ≤ D)
    (v w : NetworkVertex kind α D) {i j k : ℕ} (hi : i ≤ D) (hk_lt : k < D)
    (hne : (minimalWalkLayer kind D w k j ∩ walkLayer kind D v i).Nonempty) :
    minimalWalkLayer kind D w k j = walkLayer kind D w k ∧
      (i ≤ k → walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j) ∧
      (k < i → minimalWalkLayer kind D w k j ⊆ walkLayer kind D v i) := by
  obtain ⟨z, hzw, hzv⟩ := id hne
  have hmin : minimalWalkLayer kind D w k j = walkLayer kind D w k :=
    minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzw⟩
  rw [hmin] at hzw ⊢
  refine ⟨rfl, ?_, ?_⟩
  · intro hik
    rcases walkLayer_subset_or_disjoint_of_lt hD v w hik hk_lt with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hzv hzw)
  · intro hki
    rcases eq_or_lt_of_le hi with hi_eq | hi_lt
    · rw [hi_eq] at hzv ⊢
      cases kind with
      | deBruijn =>
        rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
        exact Set.subset_univ _
      | kautz =>
        rcases walkLayer_subset_or_disjoint_of_lt_dim hD w v hk_lt with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hzw hzv)
    · rcases walkLayer_subset_or_disjoint_of_lt hD w v hki.le hi_lt with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hzw hzv)

/-- **Lemma `tech-5` (part 2.a)**: When `w ∈ S_1(v)`, `k = i < D`, and
`S_{i,j}(w) ∩ S_i(v) ≠ ∅`, we have `kind = .deBruijn`, `S_i(v) = S_i(w)`, and either `j = i` or
`j = i + 1`. -/
theorem minimalWalkLayer_inter_walkLayer_eq [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ} (hi : i < D)
    (hne : (minimalWalkLayer kind D w i j ∩ walkLayer kind D v i).Nonempty) :
    kind = .deBruijn ∧ walkLayer kind D v i = walkLayer kind D w i ∧ (j = i ∨ j = i + 1) := by
  obtain ⟨z, hzw, _⟩ := id hne
  have hk_le_j : i ≤ j := hzw.1
  have hj_le_D : j ≤ D := hzw.2.1
  have hmin : minimalWalkLayer kind D w i j = walkLayer kind D w i :=
    minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzw⟩
  have hsub_vw : walkLayer kind D v i ⊆ walkLayer kind D w i := by
    have h := (minimalWalkLayer_inter_walkLayer_of_lt_dim hD v w hi.le hi hne).2.1 (le_refl i)
    rwa [hmin] at h
  have hseq_drop : v.seq.drop i = w.seq.drop i := by
    rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w (le_refl i) hi] at hsub_vw
    simpa [NetworkVertex.subseq_succ_tail] using hsub_vw
  have hcoord : ∀ m (hm1 : i ≤ m) (hm2 : m < D),
      v.seq[m]'(by rw [v.length_seq]; exact hm2) =
        w.seq[m]'(by rw [w.length_seq]; exact hm2) := by
    intro m hm1 hm2
    have ha : (v.seq.drop i)[m - i]? =
        some (v.seq[m]'(by rw [v.length_seq]; exact hm2)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [v.length_seq]; omega)]
      congr 2; omega
    have hb : (w.seq.drop i)[m - i]? =
        some (w.seq[m]'(by rw [w.length_seq]; exact hm2)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [w.length_seq]; omega)]
      congr 2; omega
    rw [hseq_drop, hb, Option.some.injEq] at ha
    exact ha.symm
  have hdb : kind = .deBruijn := by
    cases kind with
    | deBruijn => rfl
    | kautz =>
      exfalso
      rcases lt_or_eq_of_le (show i + 1 ≤ D by omega) with hi1 | hi1
      · have hchain := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz i
          (by rw [v.length_seq]; exact hi1)
        have hstep := getElem_of_mem_walkLayer_one hD hw (j := i) hi1
        exact hchain ((hcoord i (le_refl i) hi).trans hstep)
      · rcases eq_or_lt_of_le hD with hD1 | hD2
        · rw [mem_walkLayer_iff_of_le hD hD] at hw
          have hlast := hw.2 rfl hD1
          rw [getLast?_eq_some_getElem v hD, head?_eq_some_getElem w hD, ne_eq,
            Option.some.injEq] at hlast
          have heq := hcoord 0 (by omega) hD
          apply hlast
          convert heq using 2; omega
        · have hchain := List.isChain_iff_getElem.mp w.isChain_seq_of_kautz (D - 2)
            (by rw [w.length_seq]; omega)
          have hstep := getElem_of_mem_walkLayer_one hD hw (j := D - 2) (by omega)
          have heq := hcoord (D - 1) (by omega) (by omega)
          apply hchain
          have h1 : w.seq[D - 2]'(by rw [w.length_seq]; omega) =
              v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
            convert hstep using 2; omega
          have h2 : w.seq[D - 2 + 1]'(by rw [w.length_seq]; omega) =
              w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
            congr 1; omega
          rw [h1, h2, heq]
  have hsub_wv : walkLayer kind D w i ⊆ walkLayer kind D v i := by
    rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w v (le_refl i) hi]
    simpa [NetworkVertex.subseq_succ_tail] using hseq_drop.symm
  have hlayer_eq : walkLayer kind D v i = walkLayer kind D w i :=
    Set.Subset.antisymm hsub_vw hsub_wv
  refine ⟨hdb, hlayer_eq, ?_⟩
  by_cases hj_big : i + 1 < j
  · exfalso
    have hi1_lt : i + 1 < D := lt_of_lt_of_le hj_big hj_le_D
    have hconst_w : ∀ m (hm1 : i ≤ m) (hm2 : m < D),
        w.seq[m]'(by rw [w.length_seq]; exact hm2) =
          w.seq[i]'(by rw [w.length_seq]; exact hi) := by
      intro m hm1 hm2
      induction m with
      | zero =>
        have hi0 : i = 0 := by omega
        congr 1; exact hi0.symm
      | succ m ih =>
        rcases eq_or_lt_of_le hm1 with hmeq | hmlt
        · congr 1; exact hmeq.symm
        · have h1 := getElem_of_mem_walkLayer_one hD hw (j := m) hm2
          have h2 := hcoord (m + 1) (by omega) hm2
          exact (h1.trans h2).symm.trans (ih (by omega) (by omega))
    have hsub_i_i1 : walkLayer kind D w i ⊆ walkLayer kind D w (i + 1) := by
      rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w w (by omega) hi1_lt]
      apply List.ext_getElem
      · rw [w.length_subseq (by omega) (by omega) (by omega),
          w.length_subseq (by omega) (by omega) (le_refl D)]
        omega
      · intro r hr1 _
        rw [w.length_subseq (by omega) (by omega) (by omega)] at hr1
        rw [w.getElem_subseq (a := i + 1) (b := D - (i + 1 - i)) (by omega) (by omega),
          w.getElem_subseq (a := i + 1 + 1) (b := D) (by omega) (by omega)]
        rw [hconst_w (i + 1 - 1 + r) (by omega) (by omega),
          hconst_w (i + 1 + 1 - 1 + r) (by omega) (by omega)]
    have hsub_i1_j : walkLayer kind D w (i + 1) ⊆ walkLayer kind D w j := by
      rcases eq_or_lt_of_le hj_le_D with hjD | hj_lt
      · rw [hjD]
        subst hdb
        rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D)]
        exact Set.subset_univ _
      · rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w w hj_big.le hj_lt]
        apply List.ext_getElem
        · rw [w.length_subseq (by omega) (by omega) (by omega),
            w.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [w.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [w.getElem_subseq (a := i + 1 + 1) (b := D - (j - (i + 1))) (by omega) (by omega),
            w.getElem_subseq (a := j + 1) (b := D) (by omega) (by omega)]
          rw [hconst_w (i + 1 + 1 - 1 + r) (by omega) (by omega),
            hconst_w (j + 1 - 1 + r) (by omega) (by omega)]
    exact hzw.2.2.2.2 (i + 1) (lt_add_one i) hj_big hsub_i1_j hsub_i_i1
  · omega

/-- **Lemma `tech-5` (part 2.b)**: For `w ∈ S_1(v)` and `1 ≤ i ≤ D`,
`S_{i-1,i-1}(w) ∩ S_i(v) = S_{i-1}(w)`. -/
theorem minimalWalkLayer_inter_walkLayer_pred_self
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    minimalWalkLayer kind D w (i - 1) (i - 1) ∩ walkLayer kind D v i =
      walkLayer kind D w (i - 1) := by
  rw [minimalWalkLayer_self (by omega)]
  exact Set.inter_eq_left.mpr (by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw)

/-- **Lemma `tech-5` (part 2.c)**: For `w ∈ S_1(v)` and `1 ≤ i ≤ j < D` (`2 ≤ d`), if
`S_{i-1,j}(w) ∩ S_i(v) ≠ ∅`, then either `S_{i-1,i}(v) = ∅` or `G = B(d, D)` and `j = i`;
moreover, when `S_{i-1,i}(v) ≠ ∅`, we have
`S_{i-1,i}(v) = S_{i-1,i}(w) = S_{i-1}(v) = S_{i-1}(w)`. -/
theorem minimalWalkLayer_inter_walkLayer_pred_of_lt [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hjD : j < D)
    (hne : (minimalWalkLayer kind D w (i - 1) j ∩ walkLayer kind D v i).Nonempty) :
    (minimalWalkLayer kind D v (i - 1) i = ∅ ∨ (kind = .deBruijn ∧ j = i)) ∧
      ((minimalWalkLayer kind D v (i - 1) i).Nonempty →
        minimalWalkLayer kind D v (i - 1) i = minimalWalkLayer kind D w (i - 1) i ∧
          minimalWalkLayer kind D w (i - 1) i = walkLayer kind D v (i - 1) ∧
          walkLayer kind D v (i - 1) = walkLayer kind D w (i - 1)) := by
  obtain ⟨z, hzw, hzv⟩ := hne
  have hmin_w : minimalWalkLayer kind D w (i - 1) j = walkLayer kind D w (i - 1) :=
    minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzw⟩
  have hcore : (minimalWalkLayer kind D v (i - 1) i).Nonempty →
      kind = .deBruijn ∧ j = i ∧
        minimalWalkLayer kind D v (i - 1) i = minimalWalkLayer kind D w (i - 1) i ∧
        minimalWalkLayer kind D w (i - 1) i = walkLayer kind D v (i - 1) ∧
        walkLayer kind D v (i - 1) = walkLayer kind D w (i - 1) := by
    intro hne_v
    have hmin_v : minimalWalkLayer kind D v (i - 1) i = walkLayer kind D v (i - 1) :=
      minimalWalkLayer_eq_walkLayer_of_nonempty hne_v
    have hi_lt : i < D := lt_of_le_of_lt hij hjD
    have hseq_v := (minimalWalkLayer_pred_eq_walkLayer_iff hd hcard hD v hi1 hi_lt.le).mp hmin_v
    have hdb : kind = .deBruijn := hseq_v.1
    have hcoord_v := hseq_v.2
    have hzwj : z ∈ walkLayer kind D w j := minimalWalkLayer_subset_target w (i - 1) j hzw
    have hsub_vw : walkLayer kind D v i ⊆ walkLayer kind D w j := by
      rcases walkLayer_subset_or_disjoint_of_lt hD v w hij hjD with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hzv hzwj)
    rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w hij hjD] at hsub_vw
    have hlast_eq : w.seq[D - 1]'(by rw [w.length_seq]; omega) =
        v.seq[i - 1]'(by rw [v.length_seq]; omega) := by
      have hlen1 : D - j - 1 < (v.subseq (i + 1) (D - (j - i))).length := by
        rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
      have hlen2 : D - j - 1 < (w.subseq (j + 1) D).length := by
        rw [w.length_subseq (by omega) (by omega) (le_refl D)]; omega
      have ha := v.getElem_subseq (a := i + 1) (b := D - (j - i)) (k := D - j - 1)
        (by omega) (by omega)
      have hb := w.getElem_subseq (a := j + 1) (b := D) (k := D - j - 1) (by omega) (by omega)
      have hget : (v.subseq (i + 1) (D - (j - i)))[D - j - 1]'hlen1 =
          (w.subseq (j + 1) D)[D - j - 1]'hlen2 := by
        simp only [hsub_vw]
      rw [ha, hb] at hget
      have hleft : v.seq[i + 1 - 1 + (D - j - 1)]'(by rw [v.length_seq]; omega) =
          v.seq[i - 1]'(by rw [v.length_seq]; omega) :=
        hcoord_v (i + 1 - 1 + (D - j - 1)) (by omega) (by omega)
      rw [hleft] at hget
      convert hget.symm using 2
      omega
    have hcoord_w : ∀ m (hm1 : i - 1 ≤ m) (hm2 : m < D),
        w.seq[m]'(by rw [w.length_seq]; exact hm2) =
          v.seq[i - 1]'(by rw [v.length_seq]; omega) := by
      intro m hm1 hm2
      by_cases hmD : m + 1 < D
      · exact (getElem_of_mem_walkLayer_one hD hw (j := m) hmD).trans
          (hcoord_v (m + 1) (by omega) hmD)
      · have hm_eq : m = D - 1 := by omega
        subst hm_eq
        exact hlast_eq
    have hj_eq : j = i := by
      by_contra hne_ji
      have hij_lt : i < j := lt_of_le_of_ne hij (Ne.symm hne_ji)
      have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D w i := by
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w w (by omega) hi_lt]
        apply List.ext_getElem
        · rw [w.length_subseq (by omega) (by omega) (by omega),
            w.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [w.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [w.getElem_subseq (a := i - 1 + 1) (b := D - (i - (i - 1))) (by omega) (by omega),
            w.getElem_subseq (a := i + 1) (b := D) (by omega) (by omega)]
          rw [hcoord_w (i - 1 + 1 - 1 + r) (by omega) (by omega),
            hcoord_w (i + 1 - 1 + r) (by omega) (by omega)]
      have hsub_ij : walkLayer kind D w i ⊆ walkLayer kind D w j := by
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w w hij hjD]
        apply List.ext_getElem
        · rw [w.length_subseq (by omega) (by omega) (by omega),
            w.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [w.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [w.getElem_subseq (a := i + 1) (b := D - (j - i)) (by omega) (by omega),
            w.getElem_subseq (a := j + 1) (b := D) (by omega) (by omega)]
          rw [hcoord_w (i + 1 - 1 + r) (by omega) (by omega),
            hcoord_w (j + 1 - 1 + r) (by omega) (by omega)]
      exact hzw.2.2.2.2 i (by omega) hij_lt hsub_ij hsub_wi
    have hlayer_eq : walkLayer kind D v (i - 1) = walkLayer kind D w (i - 1) := by
      have hsub_1 : walkLayer kind D v (i - 1) ⊆ walkLayer kind D w (i - 1) := by
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w (le_refl _) (by omega)]
        apply List.ext_getElem
        · rw [v.length_subseq (by omega) (by omega) (by omega),
            w.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [v.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [v.getElem_subseq (a := i - 1 + 1) (b := D - (i - 1 - (i - 1)))
              (by omega) (by omega),
            w.getElem_subseq (a := i - 1 + 1) (b := D) (by omega) (by omega)]
          rw [hcoord_v (i - 1 + 1 - 1 + r) (by omega) (by omega),
            hcoord_w (i - 1 + 1 - 1 + r) (by omega) (by omega)]
      have hsub_2 : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v (i - 1) := by
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w v (le_refl _) (by omega)]
        apply List.ext_getElem
        · rw [w.length_subseq (by omega) (by omega) (by omega),
            v.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [w.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [w.getElem_subseq (a := i - 1 + 1) (b := D - (i - 1 - (i - 1)))
              (by omega) (by omega),
            v.getElem_subseq (a := i - 1 + 1) (b := D) (by omega) (by omega)]
          rw [hcoord_w (i - 1 + 1 - 1 + r) (by omega) (by omega),
            hcoord_v (i - 1 + 1 - 1 + r) (by omega) (by omega)]
      exact Set.Subset.antisymm hsub_1 hsub_2
    have hmin_w_eq : minimalWalkLayer kind D w (i - 1) i = walkLayer kind D w (i - 1) := by
      rwa [hj_eq] at hmin_w
    refine ⟨hdb, hj_eq, ?_, ?_, hlayer_eq⟩
    · rw [hmin_v, hmin_w_eq, hlayer_eq]
    · rw [hmin_w_eq, hlayer_eq]
  refine ⟨?_, ?_⟩
  · by_cases hne_v : (minimalWalkLayer kind D v (i - 1) i).Nonempty
    · obtain ⟨hdb, hj_eq, _⟩ := hcore hne_v
      exact Or.inr ⟨hdb, hj_eq⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne_v)
  · intro hne_v
    exact (hcore hne_v).2.2

/-- **Lemma `tech-5` (part 2.d)**: For `w ∈ S_1(v)` and `1 ≤ i ≤ D` (`2 ≤ d`), if
`S_{i-1,D}(w) ∩ S_i(v) ≠ ∅`, then either `S_{i-1,i}(v) = ∅` or `G = B(d, D)`; moreover, when
`S_{i-1,i}(v) ≠ ∅` and `w_D = v_D`, we have `i = D` and
`S_{D-1,D}(v) = S_{D-1,D}(w) = S_{D-1}(v) = S_{D-1}(w)`. -/
theorem minimalWalkLayer_inter_walkLayer_pred_dim [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D)
    (hne : (minimalWalkLayer kind D w (i - 1) D ∩ walkLayer kind D v i).Nonempty) :
    (minimalWalkLayer kind D v (i - 1) i = ∅ ∨ kind = .deBruijn) ∧
      ((minimalWalkLayer kind D v (i - 1) i).Nonempty →
        w.seq[D - 1]'(by rw [w.length_seq]; omega) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) →
        i = D ∧
          minimalWalkLayer kind D v (D - 1) D = minimalWalkLayer kind D w (D - 1) D ∧
          minimalWalkLayer kind D w (D - 1) D = walkLayer kind D v (D - 1) ∧
          walkLayer kind D v (D - 1) = walkLayer kind D w (D - 1)) := by
  obtain ⟨z, hzw, _⟩ := hne
  have hmin_w : minimalWalkLayer kind D w (i - 1) D = walkLayer kind D w (i - 1) :=
    minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzw⟩
  have hkind : (minimalWalkLayer kind D v (i - 1) i).Nonempty → kind = .deBruijn := by
    intro hne_v
    cases kind with
    | deBruijn => rfl
    | kautz =>
      rw [minimalWalkLayer_pred_kautz hd hcard hD v hi1 hiD] at hne_v
      simp at hne_v
  refine ⟨?_, ?_⟩
  · by_cases hne_v : (minimalWalkLayer kind D v (i - 1) i).Nonempty
    · exact Or.inr (hkind hne_v)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne_v)
  · intro hne_v hwv
    have hdb := hkind hne_v
    subst hdb
    have hi_eq : i = D := by
      by_contra hne_iD
      have hi_lt : i < D := lt_of_le_of_ne hiD hne_iD
      have hmin_v : minimalWalkLayer .deBruijn D v (i - 1) i = walkLayer .deBruijn D v (i - 1) :=
        minimalWalkLayer_eq_walkLayer_of_nonempty hne_v
      have hcoord_v := ((minimalWalkLayer_pred_eq_walkLayer_iff hd hcard hD v hi1 hiD).mp hmin_v).2
      have hcoord_w : ∀ m (hm1 : i - 1 ≤ m) (hm2 : m < D),
          w.seq[m]'(by rw [w.length_seq]; exact hm2) =
            v.seq[i - 1]'(by rw [v.length_seq]; omega) := by
        intro m hm1 hm2
        by_cases hmD : m + 1 < D
        · exact (getElem_of_mem_walkLayer_one hD hw (j := m) hmD).trans
            (hcoord_v (m + 1) (by omega) hmD)
        · have hm_eq : m = D - 1 := by omega
          subst hm_eq
          exact hwv.trans (hcoord_v (D - 1) (by omega) (by omega))
      have hsub_wi : walkLayer .deBruijn D w (i - 1) ⊆ walkLayer .deBruijn D w i := by
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD w w (by omega) hi_lt]
        apply List.ext_getElem
        · rw [w.length_subseq (by omega) (by omega) (by omega),
            w.length_subseq (by omega) (by omega) (le_refl D)]
          omega
        · intro r hr1 _
          rw [w.length_subseq (by omega) (by omega) (by omega)] at hr1
          rw [w.getElem_subseq (a := i - 1 + 1) (b := D - (i - (i - 1))) (by omega) (by omega),
            w.getElem_subseq (a := i + 1) (b := D) (by omega) (by omega)]
          rw [hcoord_w (i - 1 + 1 - 1 + r) (by omega) (by omega),
            hcoord_w (i + 1 - 1 + r) (by omega) (by omega)]
      have hsub_iD : walkLayer .deBruijn D w i ⊆ walkLayer .deBruijn D w D := by
        rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D)]
        exact Set.subset_univ _
      exact hzw.2.2.2.2 i (by omega) hi_lt hsub_iD hsub_wi
    refine ⟨hi_eq, ?_⟩
    have hlayer_eq : walkLayer .deBruijn D v (D - 1) = walkLayer .deBruijn D w (D - 1) := by
      have hdrop_eq : v.seq.drop (D - 1) = w.seq.drop (D - 1) := by
        have hv1 : (v.seq.drop (D - 1)).length = 1 := by simp [v.length_seq]; omega
        have hw1 : (w.seq.drop (D - 1)).length = 1 := by simp [w.length_seq]; omega
        apply List.ext_getElem (hv1.trans hw1.symm)
        intro r hr1 hr2
        rw [hv1] at hr1
        have hr0 : r = 0 := by omega
        subst hr0
        simp only [List.getElem_drop, Nat.add_zero]
        exact hwv.symm
      ext u
      simp only [mem_walkLayer_iff_of_le hD (show D - 1 ≤ D by omega), hdrop_eq,
        reduceCtorEq, false_implies, and_true]
    rw [minimalWalkLayer_pred_deBruijn_dim hD v, minimalWalkLayer_pred_deBruijn_dim hD w]
    exact ⟨hlayer_eq, hlayer_eq.symm, hlayer_eq⟩

/-- **Lemma `tech-5` (part 2.e)**: For `w ∈ S_1(v)`, `k + 1 < i ≤ D`, and `k ≤ j ≤ D`, if
`S_{k,j}(w) ∩ S_i(v) ≠ ∅`, then there exists `k' ≤ i - 1` such that `S_{k,j}(w) ⊆ S_{k',i}(v)`. -/
theorem minimalWalkLayer_inter_walkLayer_lt_pred (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j k : ℕ}
    (hi : i ≤ D) (hki : k + 1 < i)
    (hne : (minimalWalkLayer kind D w k j ∩ walkLayer kind D v i).Nonempty) :
    ∃ k' ≤ i - 1, minimalWalkLayer kind D w k j ⊆ minimalWalkLayer kind D v k' i := by
  have hk_lt_D : k < D := by omega
  obtain ⟨z, hzw, hzv⟩ := hne
  have hmin_w : minimalWalkLayer kind D w k j = walkLayer kind D w k :=
    minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzw⟩
  rw [hmin_w] at hzw ⊢
  have hzk1 : z ∈ walkLayer kind D v (k + 1) := walkLayer_succ_subset_of_mem_one hw hzw
  have hsub_k1_i : walkLayer kind D v (k + 1) ⊆ walkLayer kind D v i := by
    rcases eq_or_lt_of_le hi with hi_eq | hi_lt
    · rw [hi_eq] at hzv ⊢
      cases kind with
      | deBruijn =>
        rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
        exact Set.subset_univ _
      | kautz =>
        rcases walkLayer_subset_or_disjoint_of_lt_dim hD v v (k := k + 1) (by omega) with
          hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hzk1 hzv)
    · rcases walkLayer_subset_or_disjoint_of_lt hD v v hki.le hi_lt with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hzk1 hzv)
  obtain ⟨k', hk'_le, _, hsub_min⟩ :=
    walkLayer_subset_minimalWalkLayer_of_lt v hki hi hsub_k1_i
  exact ⟨k', hk'_le, (walkLayer_succ_subset_of_mem_one hw).trans hsub_min⟩

/-- **Lemma `tech-6`**: For `w ∈ S_1(v)`, `1 ≤ i ≤ D`, and `k + 1 < i`, if `S_{k,i-1}(w) ≠ ∅`,
then there exists `k' ≤ i - 1` such that `S_{k,i-1}(w) ⊆ S_{k',i}(v)`. -/
theorem minimalWalkLayer_pred_subset_minimalWalkLayer (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i k : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) (hki : k + 1 < i)
    (hne : (minimalWalkLayer kind D w k (i - 1)).Nonempty) :
    ∃ k' ≤ i - 1, minimalWalkLayer kind D w k (i - 1) ⊆ minimalWalkLayer kind D v k' i := by
  obtain ⟨z, hzw⟩ := hne
  have hzw_pred : z ∈ walkLayer kind D w (i - 1) :=
    minimalWalkLayer_subset_target w k (i - 1) hzw
  have hmin_w : minimalWalkLayer kind D w k (i - 1) = walkLayer kind D w k :=
    minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzw⟩
  rw [hmin_w] at hzw ⊢
  have hzk1 : z ∈ walkLayer kind D v (k + 1) := walkLayer_succ_subset_of_mem_one hw hzw
  have hsub_k1_pred : walkLayer kind D v (k + 1) ⊆ walkLayer kind D w (i - 1) := by
    rcases walkLayer_subset_or_disjoint_of_lt hD v w (k := k + 1) (i := i - 1) (by omega)
        (by omega) with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hzk1 hzw_pred)
  have hsub_pred_i : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
  obtain ⟨k', hk'_le, _, hsub_min⟩ :=
    walkLayer_subset_minimalWalkLayer_of_lt v hki hiD (hsub_k1_pred.trans hsub_pred_i)
  exact ⟨k', hk'_le, (walkLayer_succ_subset_of_mem_one hw).trans hsub_min⟩

end AdjacentMinimalLayers

end Papers.arxiv_2203_09918
