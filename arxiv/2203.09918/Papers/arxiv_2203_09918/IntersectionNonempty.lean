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

public import Papers.arxiv_2203_09918.LayerIntersection

import Mathlib.Data.Fintype.BigOperators

/-!
# Nonemptiness Characterizations for Intersecting Distance Layers

This module formalizes `Proposition v2-second` (`d ≥ 3`) and `Proposition v2-second-cas 2`
(`d = 2`), completely characterizing when `S_i^⋆(v) ∩ S_j^⋆(w)` is nonempty or empty for an
out-neighbor `w ∈ S_1(v)` (`j ≥ i - 1`).

## Main declarations

- `distLayer_inter_dim_nonempty_of_three_le`, `distLayer_inter_dim_nonempty_iff_two`:
  part (1) of `Proposition v2-second` and `Proposition v2-second-cas 2` (`i = j = D`).
- `distLayer_inter_nonempty_iff_of_three_le`, `distLayer_inter_nonempty_iff_of_two`:
  part (2) of `Proposition v2-second` (`0 ≤ i ≤ j`, `i < D`) and `Proposition v2-second-cas 2`
  (`1 ≤ i ≤ j`, `i < D`).
- `distLayer_inter_pred_eq_empty_iff`, `distLayer_inter_self_nonempty_of_inter_pred_empty`:
  part (3) of `Proposition v2-second` and `Proposition v2-second-cas 2`.
- `existsUnique_distLayer_inter_nonempty_of_three_le`,
  `forall_ge_distLayer_inter_eq_empty_iff_of_two`:
  part (4) of `Proposition v2-second` and `Proposition v2-second-cas 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Sections 2.2,
3.4, 3.5, 3.6, and 3.7:
- `Proposition v2-second` (lines 228–237, proofs lines 917–1134).
- `Proposition v2-second-cas 2` (lines 265–278, proofs lines 917–1134).
  (Standard index preconditions `1 ≤ i` for `S_{i-1}^⋆(w)`, `S_{i-1,j}(w)`, `v_{[i,D-1]}`, and
  `v_i = ⋯ = v_D` are stated explicitly in Lean.)

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section AuxiliaryCardBounds

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma sum_pow_lt_pow {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∑ k ∈ Finset.range m, d ^ k < d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : d ^ m + d ^ m ≤ d ^ m * d := by
      rw [← mul_two]
      exact Nat.mul_le_mul_left _ hd
    omega

private lemma card_biUnion_minimalWalkLayer_le [Fintype α] [DecidableEq α] {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) {v : NetworkVertex kind α D}
    {m i : ℕ} :
    ((Finset.range m).biUnion (fun k ↦ minimalWalkLayerFinset kind D v k i)).card ≤
      ∑ k ∈ Finset.range m, d ^ k := by
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  by_cases hne : (minimalWalkLayer kind D v k i).Nonempty
  · rw [card_minimalWalkLayerFinset_of_nonempty hcard hne]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : minimalWalkLayerFinset kind D v k i = ∅ := by ext u; simp [hne]
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_sdiff_nonempty_of_lt_card {β : Type*} [Fintype β]
    {A B : Set β} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hcard : ((Finset.univ : Finset β).filter (· ∈ B)).card <
      ((Finset.univ : Finset β).filter (· ∈ A)).card) :
    (A \ B).Nonempty := by
  classical
  have hpos : 0 < ((Finset.univ.filter (· ∈ A)) \ (Finset.univ.filter (· ∈ B))).card := by
    have hle := Finset.card_sdiff_add_card_inter
      (Finset.univ.filter (· ∈ A)) (Finset.univ.filter (· ∈ B))
    have hinter_le : ((Finset.univ.filter (· ∈ A)) ∩ (Finset.univ.filter (· ∈ B))).card ≤
        (Finset.univ.filter (· ∈ B)).card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact ⟨z, hz⟩

private lemma getLast_ne_of_mem_walkLayer_one_kautz (hD : 1 ≤ D)
    {v w : NetworkVertex .kautz α D} (hw : w ∈ walkLayer .kautz D v 1) :
    v.seq[D - 1]'(by rw [v.length_seq]; omega) ≠
      w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
  rcases eq_or_lt_of_le hD with hD1 | hD2
  · rw [mem_walkLayer_iff_of_le hD hD] at hw
    have hlast := hw.2 rfl hD1
    rw [getLast?_eq_some_getElem v hD, head?_eq_some_getElem w hD, ne_eq, Option.some.injEq]
      at hlast
    convert hlast using 2; omega
  · have hadj := getElem_of_mem_walkLayer_one hD hw (j := D - 2) (by omega)
    have hchain := List.isChain_iff_getElem.mp w.isChain_seq_of_kautz (D - 2)
      (by rw [w.length_seq]; omega)
    intro heq
    apply hchain
    rw [hadj]
    convert heq using 2 <;> omega

private lemma union_walkLayer_pred_eq_of_two [Fintype α]
    (hcard : Fintype.card α = alphabetCard .deBruijn 2) (hD : 1 ≤ D)
    {v w : NetworkVertex .deBruijn α D} (hw : w ∈ walkLayer .deBruijn D v 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hi_lt : i < D)
    (hconst : ∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
      v.seq[m]'(by rw [v.length_seq]; exact hm2) =
        v.seq[D - 1]'(by rw [v.length_seq]; omega))
    (hwv_ne : w.seq[D - 1]'(by rw [w.length_seq]; omega) ≠
      v.seq[D - 1]'(by rw [v.length_seq]; omega)) :
    walkLayer .deBruijn D v (i - 1) ∪ walkLayer .deBruijn D w (i - 1) =
      walkLayer .deBruijn D v i := by
  classical
  have hsub_v : walkLayer .deBruijn D v (i - 1) ⊆ walkLayer .deBruijn D v i := by
    rw [walkLayer_subset_iff_seq_of_lt (le_refl 2) hcard hD v v (by omega) hi_lt]
    apply List.ext_getElem
    · rw [v.length_subseq (by omega) (by omega) (by omega),
        v.length_subseq (by omega) (by omega) (le_refl D)]
      omega
    · intro r hr1 _
      rw [v.length_subseq (by omega) (by omega) (by omega)] at hr1
      rw [v.getElem_subseq (a := i - 1 + 1) (b := D - (i - (i - 1))) (by omega) (by omega),
        v.getElem_subseq (a := i + 1) (b := D) (by omega) (by omega)]
      rw [hconst (i - 1 + 1 - 1 + r) (by omega) (by omega),
        hconst (i + 1 - 1 + r) (by omega) (by omega)]
  have hsub_w : walkLayer .deBruijn D w (i - 1) ⊆ walkLayer .deBruijn D v i := by
    simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
  refine Set.Subset.antisymm (Set.union_subset hsub_v hsub_w) fun z hz ↦ ?_
  rw [mem_walkLayer_iff_of_le hD hi_lt.le] at hz
  let c : α := z.seq[D - i]'(by rw [z.length_seq]; omega)
  have hcard2 : Fintype.card α = 2 := by rw [hcard, alphabetCard_deBruijn]
  let a := v.seq[D - 1]'(by rw [v.length_seq]; omega)
  let b := w.seq[D - 1]'(by rw [w.length_seq]; omega)
  have hpair : ({a, b} : Finset α) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hwv_ne.symm, hcard2]
  have hc_mem : c = a ∨ c = b := by
    have hm : c ∈ ({a, b} : Finset α) := by rw [hpair]; exact Finset.mem_univ c
    simpa using hm
  have hsplit : z.seq.take (D - (i - 1)) = z.seq.take (D - i) ++ [c] := by
    have hidx : D - (i - 1) = (D - i) + 1 := by omega
    rw [hidx, List.take_succ_eq_append_getElem (by rw [z.length_seq]; omega)]
  rcases hc_mem with hca | hcb
  · left
    rw [mem_walkLayer_iff_of_le hD (by omega)]
    refine ⟨?_, fun h _ ↦ by cases h⟩
    rw [hsplit, ← hz.1]
    apply List.ext_getElem
    · simp [v.length_seq]; omega
    · intro r hr1 _
      simp only [List.length_drop, v.length_seq] at hr1
      rw [List.getElem_drop]
      by_cases hr_last : r < D - i
      · rw [List.getElem_append_left (by simp [v.length_seq]; omega), List.getElem_drop]
        rw [hconst (i - 1 + r) (by omega) (by omega), hconst (i + r) (by omega) (by omega)]
      · have hr_eq : r = D - i := by omega
        subst hr_eq
        rw [List.getElem_append_right (by simp [v.length_seq])]
        have hidx0 : D - i - (v.seq.drop i).length = 0 := by simp [v.length_seq]
        simp only [hidx0, List.getElem_singleton]
        rw [hconst (i - 1 + (D - i)) (by omega) (by omega)]
        exact hca.symm
  · right
    rw [mem_walkLayer_iff_of_le hD (by omega)]
    refine ⟨?_, fun h _ ↦ by cases h⟩
    rw [hsplit, ← hz.1]
    apply List.ext_getElem
    · simp [w.length_seq, v.length_seq]; omega
    · intro r hr1 _
      simp only [List.length_drop, w.length_seq] at hr1
      rw [List.getElem_drop]
      by_cases hr_last : r < D - i
      · rw [List.getElem_append_left (by simp [v.length_seq]; omega), List.getElem_drop]
        have hstep := getElem_of_mem_walkLayer_one hD hw (j := i - 1 + r) (by omega)
        convert hstep using 2; omega
      · have hr_eq : r = D - i := by omega
        subst hr_eq
        rw [List.getElem_append_right (by simp [v.length_seq])]
        have hidx0 : D - i - (v.seq.drop i).length = 0 := by simp [v.length_seq]
        simp only [hidx0, List.getElem_singleton]
        convert hcb.symm using 2; omega

end AuxiliaryCardBounds

section PropositionV2SecondPart1

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- **Proposition `v2-second` (part 1)**: When `3 ≤ d` (`1 ≤ D`, `w ∈ S_1(v)`),
`S_D^⋆(v) ∩ S_D^⋆(w) ≠ ∅`. -/
theorem distLayer_inter_dim_nonempty_of_three_le [Fintype α] {d : ℕ} (hd : 3 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) :
    ((networkDigraph kind α D).distLayer v D ∩
      (networkDigraph kind α D).distLayer w D).Nonempty := by
  classical
  cases kind with
  | kautz =>
    rw [distLayer_inter_dim_kautz hD hw]
    apply card_sdiff_nonempty_of_lt_card
    have hvw : v.seq.getLast? ≠ w.seq.getLast? := by
      rw [getLast?_eq_some_getElem v hD, getLast?_eq_some_getElem w hD, ne_eq, Option.some.injEq]
      exact getLast_ne_of_mem_walkLayer_one_kautz hD hw
    have hinter := ((walkLayer_kautz_dim_inter (by omega) hcard hD v w).2.2 hvw).2
    have hA : (Finset.univ.filter (· ∈ walkLayer .kautz D v D ∩ walkLayer .kautz D w D)).card =
        d ^ D - d ^ (D - 1) := by
      rw [← hinter]
      congr 1; ext u; simp
    have hB : (Finset.univ.filter
        (· ∈ ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .kautz D v k D)).card ≤
        ∑ k ∈ Finset.range (D - 1), d ^ k := by
      have hset : Finset.univ.filter
          (· ∈ ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .kautz D v k D) =
          (Finset.range (D - 1)).biUnion (fun k ↦ minimalWalkLayerFinset .kautz D v k D) := by
        ext u; simp
      rw [hset]
      exact card_biUnion_minimalWalkLayer_le hcard
    have hlt := sum_pow_lt_pow (by omega : 2 ≤ d) (D - 1)
    have hge : d ^ (D - 1) ≤ d ^ D - d ^ (D - 1) := by
      have hpow : d ^ D = d * d ^ (D - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ']
      have : 2 * d ^ (D - 1) ≤ d * d ^ (D - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  | deBruijn =>
    rw [distLayer_inter_dim_deBruijn hD hw]
    apply card_sdiff_nonempty_of_lt_card
    have hA : (Finset.univ.filter (· ∈ (Set.univ : Set (NetworkVertex .deBruijn α D)))).card =
        d ^ D := by
      rw [Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Finset.card_univ,
        card_networkVertex .deBruijn hD hcard, vertexCount_deBruijn]
    have hB_le : (Finset.univ.filter
        (· ∈ walkLayer .deBruijn D v (D - 1) ∪ walkLayer .deBruijn D w (D - 1) ∪
          ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .deBruijn D v k D)).card ≤
        d ^ (D - 1) + d ^ (D - 1) + ∑ k ∈ Finset.range (D - 1), d ^ k := by
      let Av := walkLayerFinset .deBruijn D v (D - 1)
      let Aw := walkLayerFinset .deBruijn D w (D - 1)
      let U := (Finset.range (D - 1)).biUnion (fun k ↦ minimalWalkLayerFinset .deBruijn D v k D)
      have hset : Finset.univ.filter
          (· ∈ walkLayer .deBruijn D v (D - 1) ∪ walkLayer .deBruijn D w (D - 1) ∪
            ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .deBruijn D v k D) = Av ∪ Aw ∪ U := by
        ext u; simp [Av, Aw, U, or_assoc]
      rw [hset]
      have h1 := Finset.card_union_le (Av ∪ Aw) U
      have h2 := Finset.card_union_le Av Aw
      have hv : Av.card = d ^ (D - 1) := card_walkLayerFinset hcard v (by omega)
      have hw' : Aw.card = d ^ (D - 1) := card_walkLayerFinset hcard w (by omega)
      have hu : U.card ≤ ∑ k ∈ Finset.range (D - 1), d ^ k :=
        card_biUnion_minimalWalkLayer_le hcard
      omega
    have hlt := sum_pow_lt_pow (by omega : 2 ≤ d) (D - 1)
    have hle : 3 * d ^ (D - 1) ≤ d ^ D := by
      have hpow : d ^ D = d * d ^ (D - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ']
      rw [hpow]
      exact Nat.mul_le_mul_right _ hd
    omega

/-- **Proposition `v2-second-cas 2` (part 1)**: When `d = 2` (`1 ≤ D`, `w ∈ S_1(v)`),
`S_D^⋆(v) ∩ S_D^⋆(w) ≠ ∅` if and only if `G = K(2, D)` or `v_D = w_D`. -/
theorem distLayer_inter_dim_nonempty_iff_two [Fintype α]
    (hcard : Fintype.card α = alphabetCard kind 2) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) :
    ((networkDigraph kind α D).distLayer v D ∩
      (networkDigraph kind α D).distLayer w D).Nonempty ↔
      kind = .kautz ∨
        v.seq[D - 1]'(by rw [v.length_seq]; omega) =
          w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
  classical
  cases kind with
  | kautz =>
    simp only [true_or, iff_true]
    rw [distLayer_inter_dim_kautz hD hw]
    apply card_sdiff_nonempty_of_lt_card
    have hvw : v.seq.getLast? ≠ w.seq.getLast? := by
      rw [getLast?_eq_some_getElem v hD, getLast?_eq_some_getElem w hD, ne_eq, Option.some.injEq]
      exact getLast_ne_of_mem_walkLayer_one_kautz hD hw
    have hinter := ((walkLayer_kautz_dim_inter (le_refl 2) hcard hD v w).2.2 hvw).2
    have hA : (Finset.univ.filter (· ∈ walkLayer .kautz D v D ∩ walkLayer .kautz D w D)).card =
        2 ^ D - 2 ^ (D - 1) := by
      rw [← hinter]
      congr 1; ext u; simp
    have hB : (Finset.univ.filter
        (· ∈ ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .kautz D v k D)).card ≤
        ∑ k ∈ Finset.range (D - 1), 2 ^ k := by
      have hset : Finset.univ.filter
          (· ∈ ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .kautz D v k D) =
          (Finset.range (D - 1)).biUnion (fun k ↦ minimalWalkLayerFinset .kautz D v k D) := by
        ext u; simp
      rw [hset]
      exact card_biUnion_minimalWalkLayer_le hcard
    have hlt := sum_pow_lt_pow (le_refl 2) (D - 1)
    have hge : 2 ^ (D - 1) ≤ 2 ^ D - 2 ^ (D - 1) := by
      have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ']
      omega
    omega
  | deBruijn =>
    simp only [reduceCtorEq, false_or]
    rw [distLayer_inter_dim_deBruijn hD hw]
    constructor
    · intro hne
      by_contra hne_vw
      obtain ⟨z, _, hz_not⟩ := hne
      apply hz_not
      left
      have hcard2 : Fintype.card α = 2 := by rw [hcard, alphabetCard_deBruijn]
      let a := v.seq[D - 1]'(by rw [v.length_seq]; omega)
      let b := w.seq[D - 1]'(by rw [w.length_seq]; omega)
      have hpair : ({a, b} : Finset α) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hne_vw, hcard2]
      let c := z.seq[0]'(by rw [z.length_seq]; omega)
      have hc : c = a ∨ c = b := by
        have hm : c ∈ ({a, b} : Finset α) := by rw [hpair]; exact Finset.mem_univ c
        simpa using hm
      have hdrop_take : ∀ u : NetworkVertex .deBruijn α D,
          u.seq[D - 1]'(by rw [u.length_seq]; omega) = c →
            z ∈ walkLayer .deBruijn D u (D - 1) := by
        intro u huc
        rw [mem_walkLayer_iff_of_le hD (by omega)]
        refine ⟨?_, fun h _ ↦ by cases h⟩
        apply List.ext_getElem
        · simp [u.length_seq, z.length_seq]
        · intro r hr1 _
          simp only [List.length_drop, u.length_seq] at hr1
          have hr0 : r = 0 := by omega
          subst hr0
          simp only [List.getElem_drop, Nat.add_zero, List.getElem_take]
          exact huc
      rcases hc with hca | hcb
      · left; exact hdrop_take v hca.symm
      · right; exact hdrop_take w hcb.symm
    · intro heq
      have hlayer_eq : walkLayer .deBruijn D v (D - 1) = walkLayer .deBruijn D w (D - 1) := by
        have hdrop_eq : v.seq.drop (D - 1) = w.seq.drop (D - 1) := by
          have hv1 : (v.seq.drop (D - 1)).length = 1 := by simp [v.length_seq]; omega
          have hw1 : (w.seq.drop (D - 1)).length = 1 := by simp [w.length_seq]; omega
          apply List.ext_getElem (hv1.trans hw1.symm)
          intro r hr1 _
          rw [hv1] at hr1
          have hr0 : r = 0 := by omega
          subst hr0
          simp only [List.getElem_drop, Nat.add_zero]
          exact heq
        ext u
        simp only [mem_walkLayer_iff_of_le hD (show D - 1 ≤ D by omega), hdrop_eq,
          reduceCtorEq, false_implies, and_true]
      rw [hlayer_eq, Set.union_self]
      apply card_sdiff_nonempty_of_lt_card
      have hA : (Finset.univ.filter (· ∈ (Set.univ : Set (NetworkVertex .deBruijn α D)))).card =
          2 ^ D := by
        rw [Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _), Finset.card_univ,
          card_networkVertex .deBruijn hD hcard, vertexCount_deBruijn]
      have hB_le : (Finset.univ.filter
          (· ∈ walkLayer .deBruijn D w (D - 1) ∪
            ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .deBruijn D v k D)).card ≤
          2 ^ (D - 1) + ∑ k ∈ Finset.range (D - 1), 2 ^ k := by
        let Aw := walkLayerFinset .deBruijn D w (D - 1)
        let U := (Finset.range (D - 1)).biUnion (fun k ↦ minimalWalkLayerFinset .deBruijn D v k D)
        have hset : Finset.univ.filter
            (· ∈ walkLayer .deBruijn D w (D - 1) ∪
              ⋃ k ∈ Finset.range (D - 1), minimalWalkLayer .deBruijn D v k D) = Aw ∪ U := by
          ext u; simp [Aw, U]
        rw [hset]
        have h1 := Finset.card_union_le Aw U
        have hw' : Aw.card = 2 ^ (D - 1) := card_walkLayerFinset hcard w (by omega)
        have hu : U.card ≤ ∑ k ∈ Finset.range (D - 1), 2 ^ k :=
          card_biUnion_minimalWalkLayer_le hcard
        omega
      have hlt := sum_pow_lt_pow (le_refl 2) (D - 1)
      have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ']
      omega

end PropositionV2SecondPart1

section PropositionV2SecondPart2

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma distLayer_inter_fwd_conds (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D)
    (hne : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty) :
    (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty ∧
      ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j) := by
  obtain ⟨z, hzv, hzw⟩ := hne
  have hzv' := hzv
  have hzw' := hzw
  rw [distLayer_eq_walkLayer_sdiff] at hzv' hzw'
  have hne_w : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty := ⟨z, hzv'.1, hzw'.1⟩
  refine ⟨hne_w, fun k hik hkj hsub ↦ ?_⟩
  have hdesc := distLayer_inter_of_le_of_lt_dim hD hw hij hi_lt hjD hne_w
  have hmem : z ∈ (networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j := ⟨hzv, hzw⟩
  rw [hdesc] at hmem
  apply hmem.2
  right
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨by omega, hkj⟩, hsub hzv'.1⟩

/-- **Proposition `v2-second` (part 2)**: When `3 ≤ d` and `i ≤ j ≤ D` with `i < D`
(`w ∈ S_1(v)`), `S_i^⋆(v) ∩ S_j^⋆(w) ≠ ∅` iff `S_i(v) ∩ S_j(w) ≠ ∅` and
`S_i(v) ⊈ S_{k,j}(w)` for all `i ≤ k < j`. -/
theorem distLayer_inter_nonempty_iff_of_three_le [Fintype α] {d : ℕ} (hd : 3 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D) :
    ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty ↔
      (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty ∧
        ∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j) := by
  classical
  constructor
  · exact distLayer_inter_fwd_conds hD hw hij hi_lt hjD
  · rintro ⟨hne, hnsub⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · obtain ⟨z, hzv, hzw⟩ := hne
      rw [walkLayer_zero, Set.mem_singleton_iff] at hzv
      subst hzv
      refine ⟨z, by simp [Digraph.distLayer_zero], ?_⟩
      rw [distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD w hjD]
      refine ⟨hzw, fun hmem ↦ ?_⟩
      obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp hmem
      rw [Finset.mem_range] at hk
      exact hnsub k (Nat.zero_le k) hk (by rw [walkLayer_zero, Set.singleton_subset_iff]; exact hzk)
    · obtain ⟨S', _, hdesc, h1, h2, h3, h4, h5⟩ :=
        distLayer_inter_refined (by omega) hcard hD hw hi1 hij hi_lt hjD hne hnsub
      have hS'_sub : S' ⊆ walkLayer kind D v (i - 1) ∪ walkLayer kind D w (i - 1) := by
        by_cases hw_empty : minimalWalkLayer kind D w (i - 1) j = ∅
        · by_cases hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D
          · rw [h2 hw_empty hv_eq]; exact Set.subset_union_left
          · rw [h1 hw_empty hv_eq]; exact Set.empty_subset _
        · have hw_ne : (minimalWalkLayer kind D w (i - 1) j).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr hw_empty
          by_cases hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D
          · rcases eq_or_lt_of_le hjD with hj_eq | hj_lt
            · rw [(h5 hw_ne hv_eq hj_eq).1]
            · rw [(h4 hw_ne hv_eq hj_lt).1]; exact Set.subset_union_left
          · rw [h3 hw_ne hv_eq]; exact Set.subset_union_right
      rw [hdesc]
      apply card_sdiff_nonempty_of_lt_card
      have hA : (Finset.univ.filter (· ∈ walkLayer kind D v i)).card = d ^ i := by
        rw [← card_walkLayerFinset hcard v hi_lt.le]
        congr 1
      let U := (Finset.range (i - 1)).biUnion (fun k ↦ minimalWalkLayerFinset kind D v k i)
      let S'f := Finset.univ.filter (· ∈ S')
      have hS'f_le : S'f.card ≤ 2 * d ^ (i - 1) := by
        have hsub : S'f ⊆ walkLayerFinset kind D v (i - 1) ∪ walkLayerFinset kind D w (i - 1) := by
          intro z hz
          simp only [S'f, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          simpa using hS'_sub hz
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_union_le
          (walkLayerFinset kind D v (i - 1)) (walkLayerFinset kind D w (i - 1))
        rw [card_walkLayerFinset hcard v (by omega), card_walkLayerFinset hcard w (by omega)] at hc2
        omega
      have hB_le : (Finset.univ.filter
          (· ∈ (⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪ S')).card ≤
          (∑ k ∈ Finset.range (i - 1), d ^ k) + 2 * d ^ (i - 1) := by
        have hset : Finset.univ.filter
            (· ∈ (⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪ S') = U ∪ S'f := by
          ext z; simp [U, S'f]
        rw [hset]
        have h1 := Finset.card_union_le U S'f
        have hu : U.card ≤ ∑ k ∈ Finset.range (i - 1), d ^ k :=
          card_biUnion_minimalWalkLayer_le hcard
        omega
      have hlt := sum_pow_lt_pow (by omega : 2 ≤ d) (i - 1)
      have hle : 3 * d ^ (i - 1) ≤ d ^ i := by
        have hpow : d ^ i = d * d ^ (i - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
        rw [hpow]
        exact Nat.mul_le_mul_right _ hd
      omega

/-- **Proposition `v2-second-cas 2` (part 2)**: When `d = 2` and `1 ≤ i ≤ j ≤ D` with `i < D`
(`w ∈ S_1(v)`), `S_i^⋆(v) ∩ S_j^⋆(w) ≠ ∅` iff `S_i(v) ∩ S_j(w) ≠ ∅`, `S_i(v) ⊈ S_{k,j}(w)` for
all `i ≤ k < j`, and either `j < D`, or `j = D` with `v_{[i,D-1]} ≠ v_{[i+1,D]}` or
`S_{i-1,j}(w) = ∅`. -/
theorem distLayer_inter_nonempty_iff_of_two [Fintype α]
    (hcard : Fintype.card α = alphabetCard kind 2) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hi_lt : i < D) (hjD : j ≤ D) :
    ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty ↔
      (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty ∧
        (∀ k, i ≤ k → k < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k j)) ∧
        (j < D ∨ v.subseq i (D - 1) ≠ v.subseq (i + 1) D ∨
          minimalWalkLayer kind D w (i - 1) j = ∅) := by
  classical
  constructor
  · intro hne_inter
    obtain ⟨hne_w, hnsub⟩ := distLayer_inter_fwd_conds hD hw hij hi_lt hjD hne_inter
    refine ⟨hne_w, hnsub, ?_⟩
    by_contra hbad
    push Not at hbad
    obtain ⟨hj_ge, hv_eq, hw_ne_eq⟩ := hbad
    have hj_eq : j = D := le_antisymm hjD hj_ge
    rw [hj_eq] at hw_ne_eq hne_w hnsub hne_inter
    have hw_ne : (minimalWalkLayer kind D w (i - 1) D).Nonempty := hw_ne_eq
    have h5 := distLayer_inter_refined_nonempty_eq_dim (le_refl 2) hcard hD hw hi1 hi_lt hne_w
      hnsub hw_ne hv_eq
    have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
      (minimalWalkLayer_pred_nonempty_iff_subseq (le_refl 2) hcard hD v hi1 hi_lt).mpr hv_eq
    have hseq_v := (minimalWalkLayer_pred_eq_walkLayer_iff (le_refl 2) hcard hD v hi1
      hi_lt.le).mp (minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne)
    have hdb : kind = .deBruijn := hseq_v.1
    subst hdb
    have hconst : ∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
        v.seq[m]'(by rw [v.length_seq]; exact hm2) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := fun m hm1 hm2 ↦
      (hseq_v.2 m hm1 hm2).trans (hseq_v.2 (D - 1) (by omega) (by omega)).symm
    have hsub_wi : walkLayer .deBruijn D w (i - 1) ⊆ walkLayer .deBruijn D v i := by
      simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
    obtain ⟨z_w, hzw⟩ := hw_ne
    have hne_iw : (minimalWalkLayer .deBruijn D w (i - 1) D ∩ walkLayer .deBruijn D v i).Nonempty :=
      ⟨z_w, hzw, hsub_wi (minimalWalkLayer_subset_walkLayer w (i - 1) D hzw)⟩
    have h5d := minimalWalkLayer_inter_walkLayer_pred_dim (le_refl 2) hcard hD hw hi1 hi_lt.le
      hne_iw
    have hwv_ne : w.seq[D - 1]'(by rw [w.length_seq]; omega) ≠
        v.seq[D - 1]'(by rw [v.length_seq]; omega) := fun heq ↦
      absurd (h5d.2 hv_ne heq).1 hi_lt.ne
    have hunion := union_walkLayer_pred_eq_of_two hcard hD hw hi1 hi_lt hconst hwv_ne
    obtain ⟨z, hz⟩ := hne_inter
    rw [h5.1] at hz
    apply hz.2
    right
    rw [hunion]
    exact hz.1
  · rintro ⟨hne, hnsub, hcond⟩
    obtain ⟨S', _, hdesc, h1, h2, h3, h4, _⟩ :=
      distLayer_inter_refined (le_refl 2) hcard hD hw hi1 hij hi_lt hjD hne hnsub
    have hS'_card : (Finset.univ.filter (· ∈ S')).card ≤ 2 ^ (i - 1) := by
      have hopt : S' = ∅ ∨ S' = walkLayer kind D v (i - 1) ∨ S' = walkLayer kind D w (i - 1) := by
        by_cases hw_empty : minimalWalkLayer kind D w (i - 1) j = ∅
        · by_cases hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D
          · right; left; exact h2 hw_empty hv_eq
          · left; exact h1 hw_empty hv_eq
        · have hw_ne : (minimalWalkLayer kind D w (i - 1) j).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr hw_empty
          by_cases hv_eq : v.subseq i (D - 1) = v.subseq (i + 1) D
          · have hj_lt : j < D := by
              rcases hcond with h | h | h
              · exact h
              · exact absurd hv_eq h
              · exact absurd h hw_empty
            right; left; exact (h4 hw_ne hv_eq hj_lt).1
          · right; right; exact h3 hw_ne hv_eq
      rcases hopt with hS' | hS' | hS'
      · simp [hS']
      · rw [hS']
        change (walkLayerFinset kind D v (i - 1)).card ≤ 2 ^ (i - 1)
        rw [card_walkLayerFinset hcard v (by omega)]
      · rw [hS']
        change (walkLayerFinset kind D w (i - 1)).card ≤ 2 ^ (i - 1)
        rw [card_walkLayerFinset hcard w (by omega)]
    rw [hdesc]
    apply card_sdiff_nonempty_of_lt_card
    have hA : (Finset.univ.filter (· ∈ walkLayer kind D v i)).card = 2 ^ i := by
      rw [← card_walkLayerFinset hcard v hi_lt.le]
      congr 1
    let U := (Finset.range (i - 1)).biUnion (fun k ↦ minimalWalkLayerFinset kind D v k i)
    let S'f := Finset.univ.filter (· ∈ S')
    have hB_le : (Finset.univ.filter
        (· ∈ (⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪ S')).card ≤
        (∑ k ∈ Finset.range (i - 1), 2 ^ k) + 2 ^ (i - 1) := by
      have hset : Finset.univ.filter
          (· ∈ (⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i) ∪ S') = U ∪ S'f := by
        ext z; simp [U, S'f]
      rw [hset]
      have h1' := Finset.card_union_le U S'f
      have hS'f_le : S'f.card ≤ 2 ^ (i - 1) := hS'_card
      have hu : U.card ≤ ∑ k ∈ Finset.range (i - 1), 2 ^ k :=
        card_biUnion_minimalWalkLayer_le hcard
      omega
    have hlt := sum_pow_lt_pow (le_refl 2) (i - 1)
    have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
    omega

end PropositionV2SecondPart2

section PropositionV2SecondParts3And4

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- **Proposition `v2-second` & `v2-second-cas 2` (part 3a)**: For `2 ≤ d`, `1 ≤ i ≤ D`, and
`w ∈ S_1(v)`, `S_i^⋆(v) ∩ S_{i-1}^⋆(w) = ∅` iff `G = B(d, D)` and `v_i = ⋯ = v_D = w_D`. -/
theorem distLayer_inter_pred_eq_empty_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w (i - 1) = ∅ ↔
      kind = .deBruijn ∧
        (∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
          v.seq[m]'(by rw [v.length_seq]; exact hm2) =
            v.seq[D - 1]'(by rw [v.length_seq]; omega)) ∧
        w.seq[D - 1]'(by rw [w.length_seq]; omega) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
  classical
  rw [distLayer_inter_pred hD hw hi1 hiD]
  constructor
  · intro hempty
    have hsub : walkLayer kind D w (i - 1) ⊆
        ⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i := by
      intro z hz
      by_contra hz_not
      have hbad : z ∈ (∅ : Set (NetworkVertex kind α D)) := hempty ▸ ⟨hz, hz_not⟩
      exact hbad
    have hne_inter :
        (minimalWalkLayer kind D v (i - 1) i ∩ walkLayer kind D w (i - 1)).Nonempty := by
      by_contra hnone
      have heq_empty : minimalWalkLayer kind D v (i - 1) i ∩ walkLayer kind D w (i - 1) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hnone
      have hsub_lt : walkLayer kind D w (i - 1) ⊆
          ⋃ k ∈ Finset.range (i - 1), minimalWalkLayer kind D v k i := by
        intro z hz
        obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rw [Finset.mem_range] at hk
        by_cases hkeq : k = i - 1
        · exfalso
          have hbad : z ∈ (∅ : Set (NetworkVertex kind α D)) :=
            heq_empty ▸ ⟨hkeq ▸ hzk, hz⟩
          exact hbad
        · exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), hzk⟩
      have hcA : (walkLayerFinset kind D w (i - 1)).card = d ^ (i - 1) :=
        card_walkLayerFinset hcard w (by omega)
      have hcB_le : ((Finset.range (i - 1)).biUnion
          (fun k ↦ minimalWalkLayerFinset kind D v k i)).card ≤
          ∑ k ∈ Finset.range (i - 1), d ^ k :=
        card_biUnion_minimalWalkLayer_le hcard
      have hsub_f : walkLayerFinset kind D w (i - 1) ⊆
          (Finset.range (i - 1)).biUnion (fun k ↦ minimalWalkLayerFinset kind D v k i) := by
        intro z hz
        rw [mem_walkLayerFinset] at hz
        obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp (hsub_lt hz)
        exact Finset.mem_biUnion.mpr ⟨k, hk, mem_minimalWalkLayerFinset.mpr hzk⟩
      have hc_le := Finset.card_le_card hsub_f
      have hlt := sum_pow_lt_pow hd (i - 1)
      omega
    obtain ⟨z, hzv_min, hzw⟩ := hne_inter
    have hmin_v := minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzv_min⟩
    have hkind : kind = .deBruijn := by
      cases kind with
      | deBruijn => rfl
      | kautz =>
        rw [minimalWalkLayer_pred_kautz hd hcard hD v hi1 hiD] at hzv_min
        exact False.elim hzv_min
    have hsub_vw : walkLayer kind D v (i - 1) ⊆ walkLayer kind D w (i - 1) := by
      rcases walkLayer_subset_or_disjoint_of_lt hD v w (le_refl (i - 1)) (by omega) with
        h | hdisj
      · exact h
      · exact False.elim (Set.disjoint_left.mp hdisj
          (minimalWalkLayer_subset_walkLayer v (i - 1) i hzv_min) hzw)
    rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w (le_refl (i - 1)) (by omega)] at hsub_vw
    have hdrop_eq : v.seq.drop (i - 1) = w.seq.drop (i - 1) := by
      rw [show D - (i - 1 - (i - 1)) = D by omega, v.subseq_succ_tail, w.subseq_succ_tail]
        at hsub_vw
      exact hsub_vw
    have hvw_coord : ∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
        v.seq[m]'(by rw [v.length_seq]; exact hm2) =
          w.seq[m]'(by rw [w.length_seq]; exact hm2) := by
      intro m hm1 hm2
      have ha : (v.seq.drop (i - 1))[m - (i - 1)]? =
          some (v.seq[m]'(by rw [v.length_seq]; exact hm2)) := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [v.length_seq]; omega)]
        congr 2; omega
      have hb : (w.seq.drop (i - 1))[m - (i - 1)]? =
          some (w.seq[m]'(by rw [w.length_seq]; exact hm2)) := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [w.length_seq]; omega)]
        congr 2; omega
      rw [hdrop_eq, hb, Option.some.injEq] at ha
      exact ha.symm
    have hlast_eq : w.seq[D - 1]'(by rw [w.length_seq]; omega) =
        v.seq[D - 1]'(by rw [v.length_seq]; omega) :=
      (hvw_coord (D - 1) (by omega) (by omega)).symm
    have hconst : ∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
        v.seq[m]'(by rw [v.length_seq]; exact hm2) =
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
      have hseq_v := (minimalWalkLayer_pred_eq_walkLayer_iff hd hcard hD v hi1 hiD).mp hmin_v
      intro m hm1 hm2
      exact (hseq_v.2 m hm1 hm2).trans (hseq_v.2 (D - 1) (by omega) (by omega)).symm
    exact ⟨hkind, hconst, hlast_eq⟩
  · rintro ⟨hkind, hconst, hlast⟩
    subst hkind
    have hdrop_eq : v.seq.drop (i - 1) = w.seq.drop (i - 1) := by
      apply List.ext_getElem
      · simp [v.length_seq, w.length_seq]
      · intro r hr1 _
        simp only [List.length_drop, v.length_seq] at hr1
        rw [List.getElem_drop, List.getElem_drop]
        by_cases hrl : i - 1 + r + 1 < D
        · rw [getElem_of_mem_walkLayer_one hD hw (j := i - 1 + r) hrl,
            hconst (i - 1 + r) (by omega) (by omega), hconst (i - 1 + r + 1) (by omega) hrl]
        · have hr_eq : i - 1 + r = D - 1 := by omega
          have h1 := hconst (i - 1 + r) (by omega) (by omega)
          rw [h1]
          convert hlast.symm using 2
    have hlayer_eq : walkLayer .deBruijn D v (i - 1) = walkLayer .deBruijn D w (i - 1) := by
      ext u
      simp only [mem_walkLayer_iff_of_le hD (show i - 1 ≤ D by omega), hdrop_eq,
        reduceCtorEq, false_implies, and_true]
    have hmin_v : minimalWalkLayer .deBruijn D v (i - 1) i =
        walkLayer .deBruijn D w (i - 1) := by
      have h := (minimalWalkLayer_pred_eq_walkLayer_iff hd hcard hD v hi1 hiD).mpr
        ⟨rfl, fun m hm1 hm2 ↦ (hconst m hm1 hm2).trans (hconst (i - 1) (le_refl _) (by omega)).symm⟩
      exact h.trans hlayer_eq
    rw [Set.sdiff_eq_empty]
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [hmin_v]

/-- **Proposition `v2-second` & `v2-second-cas 2` (part 3b)**: For `2 ≤ d`, `1 ≤ i ≤ D`, and
`w ∈ S_1(v)`, if `S_i^⋆(v) ∩ S_{i-1}^⋆(w) = ∅`, then `S_i^⋆(v) ∩ S_i^⋆(w) ≠ ∅`. -/
theorem distLayer_inter_self_nonempty_of_inter_pred_empty [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D)
    (hempty : (networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w (i - 1) = ∅) :
    ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w i).Nonempty := by
  obtain ⟨hkind, hconst, hlast⟩ :=
    (distLayer_inter_pred_eq_empty_iff hd hcard hD hw hi1 hiD).mp hempty
  subst hkind
  rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
  · subst hi_eq
    rcases lt_or_eq_of_le hd with hd3 | rfl
    · exact distLayer_inter_dim_nonempty_of_three_le hd3 hcard hD hw
    · exact (distLayer_inter_dim_nonempty_iff_two hcard hD hw).mpr (Or.inr hlast.symm)
  · have hdrop_eq : v.seq.drop i = w.seq.drop i := by
      apply List.ext_getElem
      · simp [v.length_seq, w.length_seq]
      · intro r hr1 _
        simp only [List.length_drop, v.length_seq] at hr1
        rw [List.getElem_drop, List.getElem_drop]
        by_cases hrl : i + r + 1 < D
        · rw [getElem_of_mem_walkLayer_one hD hw (j := i + r) hrl,
            hconst (i + r) (by omega) (by omega), hconst (i + r + 1) (by omega) hrl]
        · have hr_eq : i + r = D - 1 := by omega
          rw [hconst (i + r) (by omega) (by omega)]
          convert hlast.symm using 2
    have hlayer_eq : walkLayer .deBruijn D v i = walkLayer .deBruijn D w i := by
      ext u
      simp only [mem_walkLayer_iff_of_le hD hi_lt.le, hdrop_eq,
        reduceCtorEq, false_implies, and_true]
    have hne_w : (walkLayer .deBruijn D v i ∩ walkLayer .deBruijn D w i).Nonempty := by
      rw [hlayer_eq, Set.inter_self]
      exact walkLayer_nonempty_of_deBruijn hD w i
    rcases lt_or_eq_of_le hd with hd3 | rfl
    · exact (distLayer_inter_nonempty_iff_of_three_le hd3 hcard hD hw (le_refl i)
        hi_lt hi_lt.le).mpr ⟨hne_w, fun k hk1 hk2 ↦ by omega⟩
    · exact (distLayer_inter_nonempty_iff_of_two hcard hD hw hi1 (le_refl i)
        hi_lt hi_lt.le).mpr ⟨hne_w, fun k hk1 hk2 ↦ by omega, Or.inl hi_lt⟩

private lemma exists_le_walkLayer_inter_nonempty [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ} (hi_lt : i < D) :
    ∃ l, i ≤ l ∧ l ≤ D ∧ (walkLayer kind D v i ∩ walkLayer kind D w l).Nonempty := by
  have hne_i : (walkLayer kind D v i).Nonempty :=
    walkLayer_nonempty_of_mem_walkLayer_one hD hw v i
  cases kind with
  | deBruijn =>
    refine ⟨D, hi_lt.le, le_refl D, ?_⟩
    rw [walkLayer_deBruijn_eq_univ_of_le hD w (le_refl D), Set.inter_univ]
    exact hne_i
  | kautz =>
    by_cases heq : v.seq[i]'(by rw [v.length_seq]; exact hi_lt) =
        w.seq[D - 1]'(by rw [w.length_seq]; omega)
    · refine ⟨D - 1, by omega, by omega, ?_⟩
      have hsub : walkLayer .kautz D v i ⊆ walkLayer .kautz D w (D - 1) := by
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w (by omega) (by omega)]
        have h1 : v.subseq (i + 1) (D - (D - 1 - i)) = v.subseq (i + 1) (i + 1) := by
          congr 1; omega
        rw [h1, v.subseq_singleton (by omega) (by omega)]
        conv_rhs => rw [Nat.sub_add_cancel hD, w.subseq_singleton hD (le_refl D)]
        exact congrArg (fun x ↦ [x]) heq
      obtain ⟨z, hz⟩ := hne_i
      exact ⟨z, hz, hsub hz⟩
    · refine ⟨D, hi_lt.le, le_refl D, ?_⟩
      have hsub : walkLayer .kautz D v i ⊆ walkLayer .kautz D w D :=
        (walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v w hi_lt).mpr heq
      obtain ⟨z, hz⟩ := hne_i
      exact ⟨z, hz, hsub hz⟩

/-- **Proposition `v2-second` (part 4)**: When `3 ≤ d`, `i ≤ D`, and `w ∈ S_1(v)`, there
exists a unique `j` with `i ≤ j ≤ D` such that `S_i^⋆(v) ∩ S_j^⋆(w) ≠ ∅`. -/
theorem existsUnique_distLayer_inter_nonempty_of_three_le [Fintype α] {d : ℕ} (hd : 3 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ} (hiD : i ≤ D) :
    ∃! j, i ≤ j ∧ j ≤ D ∧ ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty := by
  classical
  suffices h : ∃ j, i ≤ j ∧ j ≤ D ∧ ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty by
    obtain ⟨j₀, hij₀, hj₀D, hne₀⟩ := h
    exact ⟨j₀, ⟨hij₀, hj₀D, hne₀⟩, fun j ⟨hij, hjD, hne_j⟩ ↦
      distLayer_inter_unique_ge hD v w hij hij₀ hjD hj₀D hne_j hne₀⟩
  rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
  · rw [hi_eq]
    exact ⟨D, le_refl D, le_refl D, distLayer_inter_dim_nonempty_of_three_le hd hcard hD hw⟩
  · let L := (Finset.Icc i D).filter
      (fun l ↦ (walkLayer kind D v i ∩ walkLayer kind D w l).Nonempty)
    obtain ⟨l, hil, hlD, hl_ne⟩ :=
      exists_le_walkLayer_inter_nonempty (by omega) hcard hD hw hi_lt
    have hLne : L.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hil, hlD⟩, hl_ne⟩⟩
    let l₀ := L.min' hLne
    have hl₀_mem := Finset.mem_filter.mp (Finset.min'_mem L hLne)
    have hl₀_Icc := Finset.mem_Icc.mp hl₀_mem.1
    refine ⟨l₀, hl₀_Icc.1, hl₀_Icc.2, ?_⟩
    refine (distLayer_inter_nonempty_iff_of_three_le hd hcard hD hw hl₀_Icc.1 hi_lt
      hl₀_Icc.2).mpr ⟨hl₀_mem.2, fun k hik hkl hsub ↦ ?_⟩
    have hnot_in : k ∉ L := fun hkL ↦
      Nat.not_lt_of_ge (Finset.min'_le L k hkL) hkl
    apply hnot_in
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hik, (hkl.trans_le hl₀_Icc.2).le⟩, ?_⟩
    have hne_i : (walkLayer kind D v i).Nonempty :=
      walkLayer_nonempty_of_mem_walkLayer_one hD hw v i
    obtain ⟨z, hzv⟩ := hne_i
    exact ⟨z, hzv, minimalWalkLayer_subset_walkLayer w k l₀ (hsub hzv)⟩

/-- **Proposition `v2-second-cas 2` (part 4)**: When `d = 2`, `1 ≤ i ≤ D`, and `w ∈ S_1(v)`,
`S_i^⋆(v) ∩ S_j^⋆(w) = ∅` for all `i ≤ j ≤ D` iff `G = B(2, D)` and
`v_i = ⋯ = v_D ≠ w_D`. -/
theorem forall_ge_distLayer_inter_eq_empty_iff_of_two [Fintype α]
    (hcard : Fintype.card α = alphabetCard kind 2) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (∀ j, i ≤ j → j ≤ D →
      (networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w j = ∅) ↔
      kind = .deBruijn ∧
        (∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
          v.seq[m]'(by rw [v.length_seq]; exact hm2) =
            v.seq[D - 1]'(by rw [v.length_seq]; omega)) ∧
        w.seq[D - 1]'(by rw [w.length_seq]; omega) ≠
          v.seq[D - 1]'(by rw [v.length_seq]; omega) := by
  classical
  constructor
  · intro hall
    rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
    · have hD_empty := hall D (by omega) (le_refl D)
      rw [hi_eq] at hD_empty
      have hne_cond : ¬ ((networkDigraph kind α D).distLayer v D ∩
          (networkDigraph kind α D).distLayer w D).Nonempty := by
        rw [Set.not_nonempty_iff_eq_empty]; exact hD_empty
      rw [distLayer_inter_dim_nonempty_iff_two hcard hD hw] at hne_cond
      push Not at hne_cond
      have hdb : kind = .deBruijn := by
        cases kind with
        | deBruijn => rfl
        | kautz => exact (hne_cond.1 rfl).elim
      refine ⟨hdb, fun m hm1 hm2 ↦ ?_, hne_cond.2.symm⟩
      have hm_eq : m = D - 1 := by omega
      subst hm_eq; rfl
    · let L := (Finset.Icc i D).filter
        (fun l ↦ (walkLayer kind D v i ∩ walkLayer kind D w l).Nonempty)
      obtain ⟨l, hil, hlD, hl_ne⟩ :=
        exists_le_walkLayer_inter_nonempty (le_refl 2) hcard hD hw hi_lt
      have hLne : L.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hil, hlD⟩, hl_ne⟩⟩
      let l₀ := L.min' hLne
      have hl₀_mem := Finset.mem_filter.mp (Finset.min'_mem L hLne)
      have hl₀_Icc := Finset.mem_Icc.mp hl₀_mem.1
      have hnsub : ∀ k, i ≤ k → k < l₀ →
          ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w k l₀) := by
        intro k hik hkl hsub
        have hnot_in : k ∉ L := fun hkL ↦ Nat.not_lt_of_ge (Finset.min'_le L k hkL) hkl
        apply hnot_in
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hik, (hkl.trans_le hl₀_Icc.2).le⟩, ?_⟩
        obtain ⟨z, hzv⟩ := walkLayer_nonempty_of_mem_walkLayer_one hD hw v i
        exact ⟨z, hzv, minimalWalkLayer_subset_walkLayer w k l₀ (hsub hzv)⟩
      have hl₀_empty : ¬ ((networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w l₀).Nonempty := by
        rw [Set.not_nonempty_iff_eq_empty]
        exact hall l₀ hl₀_Icc.1 hl₀_Icc.2
      rw [distLayer_inter_nonempty_iff_of_two hcard hD hw hi1 hl₀_Icc.1 hi_lt hl₀_Icc.2]
        at hl₀_empty
      push Not at hl₀_empty
      obtain ⟨hl₀_ge, hv_eq, hw_ne_eq⟩ := hl₀_empty hl₀_mem.2 hnsub
      have hl₀_eq : l₀ = D := le_antisymm hl₀_Icc.2 hl₀_ge
      change (minimalWalkLayer kind D w (i - 1) l₀).Nonempty at hw_ne_eq
      rw [hl₀_eq] at hw_ne_eq
      have hw_ne := hw_ne_eq
      have hv_ne : (minimalWalkLayer kind D v (i - 1) i).Nonempty :=
        (minimalWalkLayer_pred_nonempty_iff_subseq (le_refl 2) hcard hD v hi1 hi_lt).mpr hv_eq
      have hseq_v := (minimalWalkLayer_pred_eq_walkLayer_iff (le_refl 2) hcard hD v hi1
        hi_lt.le).mp (minimalWalkLayer_eq_walkLayer_of_nonempty hv_ne)
      have hsub_wi : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v i := by
        simpa [Nat.sub_add_cancel hi1] using walkLayer_succ_subset_of_mem_one (l := i - 1) hw
      obtain ⟨z_w, hzw⟩ := hw_ne
      have hne_iw : (minimalWalkLayer kind D w (i - 1) D ∩ walkLayer kind D v i).Nonempty :=
        ⟨z_w, hzw, hsub_wi (minimalWalkLayer_subset_walkLayer w (i - 1) D hzw)⟩
      have h5d := minimalWalkLayer_inter_walkLayer_pred_dim (le_refl 2) hcard hD hw hi1 hi_lt.le
        hne_iw
      refine ⟨hseq_v.1, fun m hm1 hm2 ↦
        (hseq_v.2 m hm1 hm2).trans (hseq_v.2 (D - 1) (by omega) (by omega)).symm, ?_⟩
      intro heq
      exact absurd (h5d.2 hv_ne heq).1 hi_lt.ne
  · rintro ⟨hkind, hconst, hne_last⟩ j hij hjD
    subst hkind
    rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
    · have hj_eq : j = D := by omega
      rw [hi_eq, hj_eq]
      rw [← Set.not_nonempty_iff_eq_empty, distLayer_inter_dim_nonempty_iff_two hcard hD hw]
      simp [hne_last.symm]
    · rcases eq_or_lt_of_le hjD with hj_eq | hj_lt
      · rw [hj_eq]
        have hunion := union_walkLayer_pred_eq_of_two hcard hD hw hi1 hi_lt hconst hne_last
        rw [Set.eq_empty_iff_forall_notMem]
        intro z ⟨hzv, hzw⟩
        have hzv' := hzv
        have hzw' := hzw
        rw [distLayer_eq_walkLayer_sdiff] at hzv' hzw'
        have hz_union : z ∈ walkLayer .deBruijn D v (i - 1) ∪ walkLayer .deBruijn D w (i - 1) := by
          rw [hunion]; exact hzv'.1
        rcases hz_union with hz_vp | hz_wp
        · exact hzv'.2 (Set.mem_iUnion₂.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), hz_vp⟩)
        · exact hzw'.2 (Set.mem_iUnion₂.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), hz_wp⟩)
      · rw [Set.eq_empty_iff_forall_notMem]
        intro z ⟨hzv, hzw⟩
        rw [distLayer_eq_walkLayer_sdiff] at hzv hzw
        have hsub : walkLayer .deBruijn D v i ⊆ walkLayer .deBruijn D w j := by
          rcases walkLayer_subset_or_disjoint_of_lt hD v w hij hj_lt with h | hdisj
          · exact h
          · exact False.elim (Set.disjoint_left.mp hdisj hzv.1 hzw.1)
        rw [walkLayer_subset_iff_seq_of_lt (le_refl 2) hcard hD v w hij hj_lt] at hsub
        have hlen1 : D - j - 1 < (v.subseq (i + 1) (D - (j - i))).length := by
          rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
        have hlen2 : D - j - 1 < (w.subseq (j + 1) D).length := by
          rw [w.length_subseq (by omega) (by omega) (le_refl D)]; omega
        have ha := v.getElem_subseq (a := i + 1) (b := D - (j - i)) (k := D - j - 1)
          (by omega) (by omega)
        have hb := w.getElem_subseq (a := j + 1) (b := D) (k := D - j - 1) (by omega) (by omega)
        have hget : (v.subseq (i + 1) (D - (j - i)))[D - j - 1]? =
            (w.subseq (j + 1) D)[D - j - 1]? := congrArg (fun l : List α ↦ l[D - j - 1]?) hsub
        rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, ha, hb,
          Option.some.injEq] at hget
        have hv_eq := hconst (i + 1 - 1 + (D - j - 1)) (by omega) (by omega)
        rw [hv_eq] at hget
        apply hne_last
        convert hget.symm using 2; omega

end PropositionV2SecondParts3And4

end Papers.arxiv_2203_09918
