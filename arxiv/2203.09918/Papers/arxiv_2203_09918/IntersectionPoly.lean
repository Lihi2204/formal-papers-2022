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

public import Papers.arxiv_2203_09918.IntersectionNonempty

import Mathlib.Data.Fintype.BigOperators

/-!
# Polynomial Cardinality Formulas for Intersecting Distance Layers

This module formalizes `Theorem propo 2.9-v2-cas 1`, `Theorem propo 2.9-v2-cas 2`,
`Theorem propo 2.9-v2-cas 3`, and their accompanying coefficient remarks from Section 2.2 and
Sections 3.8–3.10 of the paper.

## Main declarations

- `interPredCoeff`, `interPredCoeff_eq_one_iff`, `interPredCoeff_le_distLayerCoeff`,
  `interPredCoeff_mem_zero_one`: polynomial coefficients `b_k ∈ {0, 1}` for
  `|S_i^⋆(v) ∩ S_{i-1}^⋆(w)|` and their `a_k - b_k ∈ {0, 1}` bounds.
- `distLayer_inter_card_cas1`: `Theorem propo 2.9-v2-cas 1` and its coefficient remark
  (`S_i^⋆(v) ∩ S_{i-1}^⋆(w) ≠ ∅` and `S_i^⋆(v) ∩ S_{j₀}^⋆(w) ≠ ∅`).
- `distLayer_inter_card_cas2`: `Theorem propo 2.9-v2-cas 2` (`S_i^⋆(v) ∩ S_{i-1}^⋆(w) = ∅`).
- `distLayer_inter_card_cas3`: `Theorem propo 2.9-v2-cas 3` and its degree-`2` bound remark
  (`S_i^⋆(v) ∩ S_j^⋆(w) = ∅` for all `i ≤ j ≤ D`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Sections 2.2
and 3.8–3.10:
- `Theorem propo 2.9-v2-cas 1` & Remark (lines 286–311, proof lines 1137–1168):
  `interPredCoeff`, `distLayer_inter_card_cas1`, `distLayerCoeff_sub_interPredCoeff_mem`,
  `distLayerCoeff_pred_add_one_eq_two_iff`.
- `Theorem propo 2.9-v2-cas 2` (lines 313–320, proof lines 1171–1176):
  `distLayer_inter_card_cas2`.
- `Theorem propo 2.9-v2-cas 3` & Remark (lines 322–336, proof lines 1179–1193):
  `distLayer_inter_card_cas3`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section InterPredCoeff

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Coefficient `b_k ∈ {0, 1}` appearing in `Theorem propo 2.9-v2-cas 1`: `b_k = 1` iff
`a_k = 1` and `v_{D - i + k + 1} = w_D` (0-indexed `v.seq[D - i + k]? = w.seq[D - 1]?`). -/
noncomputable def interPredCoeff (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v w : NetworkVertex kind α D) (i k : ℕ) : ℕ := by
  classical
  exact if distLayerCoeff kind D v i k = 1 ∧ v.seq[D - i + k]? = w.seq[D - 1]? then 1 else 0

lemma interPredCoeff_le_one (v w : NetworkVertex kind α D) (i k : ℕ) :
    interPredCoeff kind D v w i k ≤ 1 := by
  classical
  simp only [interPredCoeff]
  split_ifs <;> omega

lemma interPredCoeff_mem_zero_one (v w : NetworkVertex kind α D) (i k : ℕ) :
    interPredCoeff kind D v w i k = 0 ∨ interPredCoeff kind D v w i k = 1 := by
  have h := interPredCoeff_le_one v w i k
  omega

lemma interPredCoeff_le_distLayerCoeff (v w : NetworkVertex kind α D) (i k : ℕ) :
    interPredCoeff kind D v w i k ≤ distLayerCoeff kind D v i k := by
  classical
  simp only [interPredCoeff]
  split_ifs with h
  · rw [h.1]
  · exact Nat.zero_le _

lemma interPredCoeff_eq_one_iff (hD : 1 ≤ D) (v w : NetworkVertex kind α D)
    {i k : ℕ} (hiD : i ≤ D) (hki : k + 1 < i) :
    interPredCoeff kind D v w i k = 1 ↔
      distLayerCoeff kind D v i k = 1 ∧
        v.seq[D - i + k]'(by rw [v.length_seq]; omega) =
          w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
  classical
  simp only [interPredCoeff]
  have hv_opt : v.seq[D - i + k]? =
      some (v.seq[D - i + k]'(by rw [v.length_seq]; omega)) :=
    List.getElem?_eq_getElem _
  have hw_opt : w.seq[D - 1]? =
      some (w.seq[D - 1]'(by rw [w.length_seq]; omega)) :=
    List.getElem?_eq_getElem _
  rw [hv_opt, hw_opt]
  simp only [Option.some.injEq]
  split_ifs with h <;> simp [h]

lemma interPredCoeff_eq_zero_iff (hD : 1 ≤ D) (v w : NetworkVertex kind α D)
    {i k : ℕ} (hiD : i ≤ D) (hki : k + 1 < i) :
    interPredCoeff kind D v w i k = 0 ↔
      ¬ (distLayerCoeff kind D v i k = 1 ∧
        v.seq[D - i + k]'(by rw [v.length_seq]; omega) =
          w.seq[D - 1]'(by rw [w.length_seq]; omega)) := by
  rw [← interPredCoeff_eq_one_iff hD v w hiD hki]
  rcases interPredCoeff_mem_zero_one v w i k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Remark after `Theorem propo 2.9-v2-cas 1` (coefficient `a_k - b_k`)**: For all `k`,
`a_k - b_k ∈ {0, 1}`. -/
theorem distLayerCoeff_sub_interPredCoeff_mem (v w : NetworkVertex kind α D) (i k : ℕ) :
    distLayerCoeff kind D v i k - interPredCoeff kind D v w i k = 0 ∨
      distLayerCoeff kind D v i k - interPredCoeff kind D v w i k = 1 := by
  have h1 := distLayerCoeff_le_one v i k
  have h2 := interPredCoeff_le_distLayerCoeff v w i k
  omega

/-- **Remark after `Theorem propo 2.9-v2-cas 1` (leading coefficient `a_{i-1} + 1`)**: For
`1 ≤ i ≤ D` (`2 ≤ d`), `a_{i-1} + 1 ∈ {1, 2}` and `a_{i-1} + 1 = 2` iff `G = B(d, D)` and
`v_i = ⋯ = v_D`. -/
theorem distLayerCoeff_pred_add_one_eq_two_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (distLayerCoeff kind D v i (i - 1) + 1 = 1 ∨ distLayerCoeff kind D v i (i - 1) + 1 = 2) ∧
      (distLayerCoeff kind D v i (i - 1) + 1 = 2 ↔
        kind = .deBruijn ∧ ∀ m, i - 1 ≤ m → ∀ (hmD : m < D),
          v.seq[m]'(by rw [v.length_seq]; exact hmD) =
            v.seq[i - 1]'(by rw [v.length_seq]; omega)) := by
  have h01 := distLayerCoeff_mem_zero_one v i (i - 1)
  refine ⟨by rcases h01 with h | h <;> simp [h], ?_⟩
  rw [← distLayerCoeff_pred_eq_one_iff hd hcard hD v hi1 hiD]
  omega

end InterPredCoeff

section TheoremsPropo29

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma walkLayer_subset_pred_iff_coord [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i k : ℕ}
    (hiD : i ≤ D) (hki : k + 1 < i)
    (hne : (minimalWalkLayer kind D v k i).Nonempty) :
    walkLayer kind D v k ⊆ walkLayer kind D w (i - 1) ↔
      v.seq[D - i + k]'(by rw [v.length_seq]; omega) =
        w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
  have hi1 : 1 ≤ i := by omega
  have hi_pred_lt : i - 1 < D := by omega
  rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v w (by omega) hi_pred_lt]
  have hidx_eq : D - (i - 1 - k) = D - i + k + 1 := by omega
  rw [hidx_eq]
  constructor
  · intro heq
    have hlen1 : D - i < (v.subseq (k + 1) (D - i + k + 1)).length := by
      rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
    have hlen2 : D - i < (w.subseq (i - 1 + 1) D).length := by
      rw [w.length_subseq (by omega) (by omega) (le_refl D)]; omega
    have ha := v.getElem_subseq (a := k + 1) (b := D - i + k + 1) (k := D - i)
      (by omega) (by omega)
    have hb := w.getElem_subseq (a := i - 1 + 1) (b := D) (k := D - i) (by omega) (by omega)
    have hget : (v.subseq (k + 1) (D - i + k + 1))[D - i]'hlen1 =
        (w.subseq (i - 1 + 1) D)[D - i]'hlen2 := by
      simp only [heq]
    rw [ha, hb] at hget
    convert hget using 2 <;> omega
  · intro hlast
    have hmin_eq := minimalWalkLayer_eq_walkLayer_of_nonempty hne
    obtain ⟨_, _, _, _, hsub_ki, _⟩ := hne
    apply List.ext_getElem
    · rw [v.length_subseq (by omega) (by omega) (by omega),
        w.length_subseq (by omega) (by omega) (le_refl D)]
      omega
    · intro r hr1 _
      rw [v.length_subseq (by omega) (by omega) (by omega)] at hr1
      rw [v.getElem_subseq (a := k + 1) (b := D - i + k + 1) (by omega) (by omega),
        w.getElem_subseq (a := i - 1 + 1) (b := D) (by omega) (by omega)]
      by_cases hr_lt : r < D - i
      · have hi_lt : i < D := by omega
        rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v (by omega) hi_lt] at hsub_ki
        have hlen1 : r < (v.subseq (k + 1) (D - (i - k))).length := by
          rw [v.length_subseq (by omega) (by omega) (by omega)]; omega
        have hlen2 : r < (v.subseq (i + 1) D).length := by
          rw [v.length_subseq (by omega) (by omega) (le_refl D)]; omega
        have ha := v.getElem_subseq (a := k + 1) (b := D - (i - k)) (k := r)
          (by omega) (by omega)
        have hb := v.getElem_subseq (a := i + 1) (b := D) (k := r) (by omega) (by omega)
        have hget : (v.subseq (k + 1) (D - (i - k)))[r]'hlen1 =
            (v.subseq (i + 1) D)[r]'hlen2 := by
          simp only [hsub_ki]
        rw [ha, hb] at hget
        have hstep := getElem_of_mem_walkLayer_one hD hw (j := i - 1 + r) (by omega)
        have hidx1 : k + 1 - 1 + r = k + r := by omega
        have hidx2 : i + 1 - 1 + r = i - 1 + r + 1 := by omega
        calc v.seq[k + 1 - 1 + r]'(by rw [v.length_seq]; omega)
            = v.seq[i + 1 - 1 + r]'(by rw [v.length_seq]; omega) := by
              convert hget using 2
          _ = w.seq[i - 1 + 1 - 1 + r]'(by rw [w.length_seq]; omega) := by
              convert hstep.symm using 2; omega
      · have hr_eq : r = D - i := by omega
        subst hr_eq
        convert hlast using 2 <;> omega

/-- **Theorem `propo 2.9-v2-cas 1`**: Let `1 ≤ i ≤ D`, `i ≤ j₀ ≤ D`, `w ∈ S_1(v)`, and suppose
`S_i^⋆(v) ∩ S_{i-1}^⋆(w) ≠ ∅` and `S_i^⋆(v) ∩ S_{j₀}^⋆(w) ≠ ∅`. Then `S_i^⋆(v)` is their
disjoint union, `|S_i^⋆(v)| = |S_i^⋆(v) ∩ S_{i-1}^⋆(w)| + |S_i^⋆(v) ∩ S_{j₀}^⋆(w)|`, and the
two intersections satisfy the `b_k` and `(a_k - b_k)` polynomial formulas. -/
theorem distLayer_inter_card_cas1 [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i j₀ : ℕ}
    (hi1 : 1 ≤ i) (hij₀ : i ≤ j₀) (hj₀D : j₀ ≤ D)
    (hne_pred : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w (i - 1)).Nonempty)
    (hne_ge : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j₀).Nonempty) :
    (networkDigraph kind α D).distLayer v i =
        ((networkDigraph kind α D).distLayer v i ∩
            (networkDigraph kind α D).distLayer w (i - 1)) ∪
          ((networkDigraph kind α D).distLayer v i ∩
            (networkDigraph kind α D).distLayer w j₀) ∧
      (distLayerFinset kind D v i).card =
        (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card +
          (distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀).card ∧
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card +
          ∑ k ∈ Finset.range (i - 1), interPredCoeff kind D v w i k * d ^ k = d ^ (i - 1) ∧
        (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card =
          d ^ (i - 1) - ∑ k ∈ Finset.range (i - 1), interPredCoeff kind D v w i k * d ^ k) ∧
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀).card +
          ((distLayerCoeff kind D v i (i - 1) + 1) * d ^ (i - 1) +
            ∑ k ∈ Finset.range (i - 1),
              (distLayerCoeff kind D v i k - interPredCoeff kind D v w i k) * d ^ k) = d ^ i ∧
        (distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀).card =
          d ^ i - ((distLayerCoeff kind D v i (i - 1) + 1) * d ^ (i - 1) +
            ∑ k ∈ Finset.range (i - 1),
              (distLayerCoeff kind D v i k - interPredCoeff kind D v w i k) * d ^ k)) := by
  classical
  have hiD : i ≤ D := hij₀.trans hj₀D
  have hunion := (distLayer_eq_union_inter_pred_or_unique hD hw hi1 hij₀ hj₀D hne_ge).2.1
  have hfin_union : distLayerFinset kind D v i =
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)) ∪
        (distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, mem_distLayerFinset]
    have hmem : z ∈ (networkDigraph kind α D).distLayer v i ↔
        (z ∈ (networkDigraph kind α D).distLayer v i ∧
          z ∈ (networkDigraph kind α D).distLayer w (i - 1)) ∨
        (z ∈ (networkDigraph kind α D).distLayer v i ∧
          z ∈ (networkDigraph kind α D).distLayer w j₀) := by
      conv_lhs => rw [hunion]
      rfl
    exact hmem
  have hdisj_f : Disjoint (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1))
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_inter] at hz1 hz2
    exact Finset.disjoint_left.mp (disjoint_distLayerFinset w (show i - 1 ≠ j₀ by omega))
      hz1.2 hz2.2
  have hcard_split : (distLayerFinset kind D v i).card =
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card +
        (distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀).card := by
    conv_lhs => rw [hfin_union, Finset.card_union_of_disjoint hdisj_f]
  have hpred_disj : minimalWalkLayer kind D v (i - 1) i ∩ walkLayer kind D w (i - 1) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z ⟨hzv, hzw⟩
    have hne_inter : (minimalWalkLayer kind D v (i - 1) i ∩ walkLayer kind D w (i - 1)).Nonempty :=
      ⟨z, hzv, hzw⟩
    have hsub_vw : walkLayer kind D v (i - 1) ⊆ walkLayer kind D w (i - 1) := by
      rcases walkLayer_subset_or_disjoint_of_lt hD v w (le_refl (i - 1)) (by omega) with
        h | hdisj
      · exact h
      · exact False.elim (Set.disjoint_left.mp hdisj
          (minimalWalkLayer_subset_walkLayer v (i - 1) i hzv) hzw)
    have hsub_wv : walkLayer kind D w (i - 1) ⊆ walkLayer kind D v (i - 1) := by
      rcases walkLayer_subset_or_disjoint_of_lt hD w v (le_refl (i - 1)) (by omega) with
        h | hdisj
      · exact h
      · exact False.elim (Set.disjoint_left.mp hdisj hzw
          (minimalWalkLayer_subset_walkLayer v (i - 1) i hzv))
    have hlayer_eq : walkLayer kind D v (i - 1) = walkLayer kind D w (i - 1) :=
      Set.Subset.antisymm hsub_vw hsub_wv
    have hmin_eq : minimalWalkLayer kind D v (i - 1) i = walkLayer kind D v (i - 1) :=
      minimalWalkLayer_eq_walkLayer_of_nonempty ⟨z, hzv⟩
    have hbad : (networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w (i - 1) = ∅ := by
      rw [distLayer_inter_pred hD hw hi1 hiD, Set.sdiff_eq_empty]
      intro u hu
      exact Set.mem_iUnion₂.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by
        rwa [hmin_eq, hlayer_eq]⟩
    obtain ⟨u, hu⟩ := hne_pred
    rw [hbad] at hu
    exact hu
  have hdesc_pred : (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)) =
      walkLayerFinset kind D w (i - 1) \
        (Finset.range (i - 1)).biUnion
          (fun k ↦ minimalWalkLayerFinset kind D v k i ∩ walkLayerFinset kind D w (i - 1)) := by
    ext z
    simp only [Finset.mem_inter, mem_distLayerFinset, Finset.mem_sdiff, mem_walkLayerFinset,
      mem_minimalWalkLayerFinset, Finset.mem_biUnion, Finset.mem_range]
    have hset : (z ∈ (networkDigraph kind α D).distLayer v i ∧
        z ∈ (networkDigraph kind α D).distLayer w (i - 1)) ↔
        z ∈ walkLayer kind D w (i - 1) ∧
          ¬ ∃ k < i, z ∈ minimalWalkLayer kind D v k i := by
      simpa using Set.ext_iff.mp (distLayer_inter_pred hD hw hi1 hiD) z
    rw [hset]
    constructor
    · rintro ⟨hzw, hno⟩
      exact ⟨hzw, fun ⟨k, hk, hzk, _⟩ ↦ hno ⟨k, by omega, hzk⟩⟩
    · rintro ⟨hzw, hno⟩
      refine ⟨hzw, fun ⟨k, hk, hzk⟩ ↦ ?_⟩
      by_cases hkeq : k = i - 1
      · have hbad : z ∈ (∅ : Set (NetworkVertex kind α D)) := hpred_disj ▸ ⟨hkeq ▸ hzk, hzw⟩
        exact hbad
      · exact hno ⟨k, by omega, hzk, hzw⟩
  let f : ℕ → Finset (NetworkVertex kind α D) := fun k ↦
    minimalWalkLayerFinset kind D v k i ∩ walkLayerFinset kind D w (i - 1)
  have hf_sub : (Finset.range (i - 1)).biUnion f ⊆ walkLayerFinset kind D w (i - 1) := by
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, f] at hz
    exact hz.choose_spec.2.2
  have hf_disj : (Finset.range (i - 1) : Set ℕ).PairwiseDisjoint f := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    simp only [f, Finset.mem_inter, mem_minimalWalkLayerFinset] at hz1 hz2
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_minimalWalkLayer hD v hiD
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hne)
      hz1.1 hz2.1
  have hb_card : ∀ k ∈ Finset.range (i - 1),
      (f k).card = interPredCoeff kind D v w i k * d ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hne_k : (minimalWalkLayer kind D v k i ∩ walkLayer kind D w (i - 1)).Nonempty
    · have hne_min : (minimalWalkLayer kind D v k i).Nonempty := ⟨hne_k.some, hne_k.some_mem.1⟩
      have hmin_eq := minimalWalkLayer_eq_walkLayer_of_nonempty hne_min
      have hsub_kw : walkLayer kind D v k ⊆ walkLayer kind D w (i - 1) := by
        rcases walkLayer_subset_or_disjoint_of_lt hD v w (k := k) (i := i - 1)
            (by omega) (by omega) with h | hdisj
        · exact h
        · exact False.elim (Set.disjoint_left.mp hdisj
            (minimalWalkLayer_subset_walkLayer v k i hne_k.some_mem.1) hne_k.some_mem.2)
      have ha_one : distLayerCoeff kind D v i k = 1 := distLayerCoeff_eq_one_iff.mpr hne_min
      have hcoord := (walkLayer_subset_pred_iff_coord hd hcard hD hw hiD (by omega) hne_min).mp
        hsub_kw
      have hb_one : interPredCoeff kind D v w i k = 1 :=
        (interPredCoeff_eq_one_iff hD v w hiD (by omega)).mpr ⟨ha_one, hcoord⟩
      rw [hb_one, one_mul]
      have hf_eq : f k = walkLayerFinset kind D v k := by
        ext z
        simp only [f, Finset.mem_inter, mem_minimalWalkLayerFinset, mem_walkLayerFinset, hmin_eq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub_kw h⟩⟩
      rw [hf_eq, card_walkLayerFinset hcard v (by omega)]
    · have hempty_k : minimalWalkLayer kind D v k i ∩ walkLayer kind D w (i - 1) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne_k
      have hf_empty : f k = ∅ := by
        ext z
        simp only [f, Finset.mem_inter, mem_minimalWalkLayerFinset, mem_walkLayerFinset,
          Finset.notMem_empty, iff_false]
        intro h
        have hbad : z ∈ (∅ : Set (NetworkVertex kind α D)) := hempty_k ▸ h
        exact hbad
      have hb_zero : interPredCoeff kind D v w i k = 0 := by
        rw [interPredCoeff_eq_zero_iff hD v w hiD (by omega)]
        rintro ⟨ha_one, hcoord⟩
        have hne_min := distLayerCoeff_eq_one_iff.mp ha_one
        have hsub_kw :=
          (walkLayer_subset_pred_iff_coord hd hcard hD hw hiD (by omega) hne_min).mpr hcoord
        obtain ⟨z, hz⟩ := hne_min
        exact hne_k ⟨z, hz, hsub_kw (minimalWalkLayer_subset_walkLayer v k i hz)⟩
      rw [hf_empty, Finset.card_empty, hb_zero, zero_mul]
  have hpred_add : (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card +
      ∑ k ∈ Finset.range (i - 1), interPredCoeff kind D v w i k * d ^ k = d ^ (i - 1) := by
    rw [hdesc_pred]
    have hsum : ∑ k ∈ Finset.range (i - 1), interPredCoeff kind D v w i k * d ^ k =
        ((Finset.range (i - 1)).biUnion f).card := by
      rw [Finset.card_biUnion hf_disj]
      exact (Finset.sum_congr rfl hb_card).symm
    rw [hsum, Finset.card_sdiff_add_card_eq_card hf_sub, card_walkLayerFinset hcard w (by omega)]
  have hmain_add := card_distLayerFinset_add_sum hcard hD v hiD
  have hrange_split : ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k =
      distLayerCoeff kind D v i (i - 1) * d ^ (i - 1) +
        ∑ k ∈ Finset.range (i - 1), distLayerCoeff kind D v i k * d ^ k := by
    have hr : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi1, Finset.range_add_one]
    rw [hr, Finset.sum_insert Finset.notMem_range_self]
  have hsum_split :
      ∑ k ∈ Finset.range (i - 1), distLayerCoeff kind D v i k * d ^ k =
        ∑ k ∈ Finset.range (i - 1), interPredCoeff kind D v w i k * d ^ k +
        ∑ k ∈ Finset.range (i - 1),
          (distLayerCoeff kind D v i k - interPredCoeff kind D v w i k) * d ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle := interPredCoeff_le_distLayerCoeff v w i k
    have hsub_add : interPredCoeff kind D v w i k +
        (distLayerCoeff kind D v i k - interPredCoeff kind D v w i k) =
        distLayerCoeff kind D v i k := by omega
    rw [← Nat.add_mul, hsub_add]
  have hge_add : (distLayerFinset kind D v i ∩ distLayerFinset kind D w j₀).card +
      ((distLayerCoeff kind D v i (i - 1) + 1) * d ^ (i - 1) +
        ∑ k ∈ Finset.range (i - 1),
          (distLayerCoeff kind D v i k - interPredCoeff kind D v w i k) * d ^ k) = d ^ i := by
    have hmul : (distLayerCoeff kind D v i (i - 1) + 1) * d ^ (i - 1) =
        distLayerCoeff kind D v i (i - 1) * d ^ (i - 1) + d ^ (i - 1) := by ring
    rw [hmul]
    omega
  exact ⟨hunion, hcard_split, ⟨hpred_add, by omega⟩, ⟨hge_add, by omega⟩⟩

/-- **Theorem `propo 2.9-v2-cas 2`**: Let `1 ≤ i ≤ D`, `w ∈ S_1(v)`, and suppose
`S_i^⋆(v) ∩ S_{i-1}^⋆(w) = ∅`. Then `S_i^⋆(v) = S_i^⋆(v) ∩ S_i^⋆(w)`, and
`|S_i^⋆(v) ∩ S_i^⋆(w)| = |S_i^⋆(v)| = d^i - ∑_{k=0}^{i-1} a_k d^k`. -/
theorem distLayer_inter_card_cas2 [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D)
    (hempty : (networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w (i - 1) = ∅) :
    (networkDigraph kind α D).distLayer v i =
        (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w i ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w i).card =
        (distLayerFinset kind D v i).card ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w i).card +
        ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k = d ^ i ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w i).card =
        d ^ i - ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k := by
  have hne_self := distLayer_inter_self_nonempty_of_inter_pred_empty hd hcard hD hw hi1 hiD hempty
  have hunion := distLayer_eq_union_inter_pred_or_unique hD hw hi1 (le_refl i) hiD hne_self
  have hset : (networkDigraph kind α D).distLayer v i =
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w i :=
    hunion.2.2 hempty
  have hfin : distLayerFinset kind D v i ∩ distLayerFinset kind D w i =
      distLayerFinset kind D v i := by
    ext z
    simp only [mem_distLayerFinset, Finset.mem_inter]
    exact ⟨fun h ↦ h.1, fun h ↦ And.intro h (hset ▸ h).2⟩
  have hadd := card_distLayerFinset_add_sum hcard hD v hiD
  rw [← hfin] at hadd
  exact ⟨hset, congrArg Finset.card hfin, hadd, by omega⟩

/-- **Theorem `propo 2.9-v2-cas 3`**: Let `1 ≤ i ≤ D`, `w ∈ S_1(v)`, and suppose
`S_i^⋆(v) ∩ S_j^⋆(w) = ∅` for all `i ≤ j ≤ D`. Then `S_i^⋆(v) = S_i^⋆(v) ∩ S_{i-1}^⋆(w)`,
`d = 2`, `a_{i-1} = 1`, `|S_i^⋆(v) ∩ S_{i-1}^⋆(w)| = d^{i-1} - ∑_{k=0}^{i-2} a_k d^k`, and
`|S_i^⋆(v) ∩ S_{i-1}^⋆(w)| ≤ d^{i-1}`. -/
theorem distLayer_inter_card_cas3 [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D)
    (hempty : ∀ j, i ≤ j → j ≤ D →
      (networkDigraph kind α D).distLayer v i ∩ (networkDigraph kind α D).distLayer w j = ∅) :
    (networkDigraph kind α D).distLayer v i =
        (networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w (i - 1) ∧
      d = 2 ∧
      distLayerCoeff kind D v i (i - 1) = 1 ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card =
        (distLayerFinset kind D v i).card ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card +
        ∑ k ∈ Finset.range (i - 1), distLayerCoeff kind D v i k * d ^ k = d ^ (i - 1) ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card =
        d ^ (i - 1) - ∑ k ∈ Finset.range (i - 1), distLayerCoeff kind D v i k * d ^ k ∧
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card ≤ d ^ (i - 1) := by
  have hd2 : d = 2 := by
    by_contra hne_d
    have hd3 : 3 ≤ d := by omega
    obtain ⟨j, ⟨hij, hjD, hne_j⟩, _⟩ :=
      existsUnique_distLayer_inter_nonempty_of_three_le hd3 hcard hD hw hiD
    rw [hempty j hij hjD] at hne_j
    exact hne_j.ne_empty rfl
  subst hd2
  have hset := distLayer_eq_inter_pred_of_forall_ge_empty hw hi1 hempty
  have hcond := (forall_ge_distLayer_inter_eq_empty_iff_of_two hcard hD hw hi1 hiD).mp hempty
  have ha_pred : distLayerCoeff kind D v i (i - 1) = 1 := by
    rw [distLayerCoeff_pred_eq_one_iff (le_refl 2) hcard hD v hi1 hiD]
    refine ⟨hcond.1, fun m hm1 hmD ↦ ?_⟩
    exact (hcond.2.1 m hm1 hmD).trans (hcond.2.1 (i - 1) (le_refl _) (by omega)).symm
  have hfin : distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1) =
      distLayerFinset kind D v i := by
    ext z
    simp only [mem_distLayerFinset, Finset.mem_inter]
    exact ⟨fun h ↦ h.1, fun h ↦ And.intro h (hset ▸ h).2⟩
  have hadd := card_distLayerFinset_add_sum hcard hD v hiD
  have hrange_split : ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * 2 ^ k =
      distLayerCoeff kind D v i (i - 1) * 2 ^ (i - 1) +
        ∑ k ∈ Finset.range (i - 1), distLayerCoeff kind D v i k * 2 ^ k := by
    have hr : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi1, Finset.range_add_one]
    rw [hr, Finset.sum_insert Finset.notMem_range_self]
  have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
  rw [← hfin, hrange_split, ha_pred, one_mul, hpow] at hadd
  have hpred_add : (distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card +
      ∑ k ∈ Finset.range (i - 1), distLayerCoeff kind D v i k * 2 ^ k = 2 ^ (i - 1) := by
    omega
  exact ⟨hset, rfl, ha_pred, congrArg Finset.card hfin, hpred_add, by omega, by omega⟩

end TheoremsPropo29

end Papers.arxiv_2203_09918
