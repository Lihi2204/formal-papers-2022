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

public import Papers.arxiv_2204_08251.ThresholdApexCases

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Extremal Threshold Graphs Given Clique Number and Size

This module proves that among all finite threshold graphs of clique number `k ≥ 2` and size
`m ≥ \binom{k}{2}`, the adapted colex graph `\C(m, k)` uniquely maximizes `degreeEntropySum` (up
to isolated vertices).

## Main declarations

* `Papers.arxiv_2204_08251.degreeEntropySum_le_adaptedColex_of_isThresholdGraph`: extremality of
  `adaptedColex m k` among threshold graphs with clique number `k ≥ 2` and `m ≥ \binom{k}{2}`
  edges.
* `Papers.arxiv_2204_08251.degreeEntropySum_le_adaptedColex_of_decomp`: extremality of
  `adaptedColexGraph k a b` in the explicit decomposition `m = \binom{k-1}{2} + a(k - 1) + b` with
  `a > 0` and `b ≤ k - 2`.
* `Papers.arxiv_2204_08251.degreeEntropySum_eq_adaptedColex_iff_of_isThresholdGraph`,
  `Papers.arxiv_2204_08251.degreeEntropySum_eq_adaptedColex_iff_of_pos_degree`: uniqueness of
  the extremal threshold graph up to isolated vertices (and up to isomorphism when isolated-free).

## Source correspondence

* Section 3 (, `arXiv:2204.08251`): Theorem 12 and uniqueness of `\C(m, k)`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

private lemma choose_two_pred_sub {k : ℕ} (hk : 2 ≤ k) :
    k.choose 2 = (k - 1).choose 2 + (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  simp only [show n + 2 - 1 = n + 1 by omega]
  ring

private lemma choose_two_twice (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm, mul_add, ih]
    rcases k with _ | k'
    · simp
    · simp only [Nat.add_one_sub_one]; ring

private lemma card_filter_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  refine (Finset.card_bij
    (fun i (hi : i ∈ Finset.univ.filter fun i : Fin n ↦ i.val < k) ↦
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)).trans (by simp)

private lemma card_filter_fin_not_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < k).card = n - k := by
  have hpart := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i : Fin n ↦ i.val < k)
  rw [Finset.card_univ, Fintype.card_fin, card_filter_fin_lt n k hk] at hpart
  omega

private lemma all_ge_of_sum_ge_of_diff_le_one {n : ℕ} (hn : 0 < n) (z : Fin n → ℕ)
    (B : ℕ) (hsum : n * B ≤ ∑ j : Fin n, z j)
    (hdiff : ∀ j₁ j₂ : Fin n, z j₁ - z j₂ ≤ 1) (j : Fin n) : B ≤ z j := by
  by_contra hlt
  have hzj_le : z j + 1 ≤ B := by omega
  have h1 : ∑ j' ∈ Finset.univ.erase j, z j' ≤ (n - 1) * B := by
    calc ∑ j' ∈ Finset.univ.erase j, z j'
        ≤ ∑ _j' ∈ Finset.univ.erase j, B :=
          Finset.sum_le_sum fun j' _ ↦ by have := hdiff j' j; omega
      _ = (n - 1) * B := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)] at hsum
  have hmul : (n : ℤ) * B = B + (n - 1 : ℕ) * B := by
    zify [hn]; ring
  zify [hn] at hsum h1 hzj_le
  linarith

private lemma adaptedColex_neighbor_sum_eq {k m a b : ℕ} (hk : 2 ≤ k) (ha : 0 < a)
    (hm : (k - 1).choose 2 + a * (k - 1) + b = m) :
    m + (k - 1).choose 2 - (k - 1) = (k - 1) * (k + a - 3) + b := by
  have hch2 := choose_two_twice (k - 1)
  rw [show k - 1 - 1 = k - 2 by omega] at hch2
  have hle1 : k - 1 ≤ m + (k - 1).choose 2 := by
    have h1 : k - 1 ≤ a * (k - 1) := Nat.le_mul_of_pos_left (k - 1) ha
    omega
  have hle3 : 3 ≤ k + a := by omega
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := hk
  zify [hk1, hk2, hle1, hle3] at hm hch2 ⊢
  linarith

section ExtremalThreshold

private lemma sum_degree_neighborFinset_of_cover {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (v : W) (hS_clique : H.IsClique (H.neighborFinset v : Set W))
    (hcover : ∀ x y : W, H.Adj x y → x ∈ H.neighborFinset v ∨ y ∈ H.neighborFinset v) :
    ∑ u : {w : W // w ∈ H.neighborFinset v}, H.degree u.1 =
      #H.edgeFinset + (H.degree v).choose 2 := by
  classical
  let S := H.neighborFinset v
  let H' := H.induce (S : Set W)
  have hS_top : H' ≃g (⊤ : SimpleGraph S) :=
    { toEquiv := Equiv.refl S
      map_rel_iff' {u₁ u₂} := by
        rw [SimpleGraph.top_adj]
        exact ⟨fun hne ↦ hS_clique u₁.2 u₂.2 (Subtype.coe_ne_coe.mpr hne),
          fun hadj ↦ Subtype.coe_ne_coe.mp (H.ne_of_adj hadj)⟩ }
  have hH'_edges : #H'.edgeFinset = (H.degree v).choose 2 := by
    rw [card_edgeFinset_congr_iso hS_top, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_coe, ← SimpleGraph.card_neighborFinset_eq_degree]
  have h2H := H.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ w : W, H.degree w =
      (∑ u : S, H.degree u.1) + ∑ w ∈ Finset.univ \ S, H.degree w := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm,
      ← Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun w ↦ H.degree w)]
  have hdeg_in : ∀ u : S, H.degree u.1 = H'.degree u +
      #(Finset.univ.filter fun w : W ↦ w ∉ S ∧ H.Adj u.1 w) := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hpart := (H.neighborFinset u.1).card_filter_add_card_filter_not (fun w ↦ w ∈ S)
    rw [← hpart]
    congr 1
    · refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩)
        (fun w hw ↦ (H'.mem_neighborFinset u ⟨w, (Finset.mem_filter.mp hw).2⟩).mpr
          ((H.mem_neighborFinset u.1 w).mp (Finset.mem_filter.mp hw).1))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr
          ⟨(H.mem_neighborFinset u.1 w.1).mpr ((H'.mem_neighborFinset u w).mp hw), w.2⟩, rfl⟩)
    · refine Finset.card_bij (fun w _ ↦ w)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hw).2, (H.mem_neighborFinset u.1 w).mp (Finset.mem_filter.mp hw).1⟩)
        (fun _ _ _ _ h ↦ h)
        (fun w hw ↦ ⟨w, Finset.mem_filter.mpr
          ⟨(H.mem_neighborFinset u.1 w).mpr (Finset.mem_filter.mp hw).2.2,
            (Finset.mem_filter.mp hw).2.1⟩, rfl⟩)
  have hdeg_out : ∀ w ∈ Finset.univ \ S,
      H.degree w = #(Finset.univ.filter fun u : S ↦ H.Adj u.1 w) := fun w hw ↦ by
    have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx ↦ ⟨x, ?_⟩)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((H.mem_neighborFinset w x).mp hx).symm⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.1, (H.mem_neighborFinset w u.1).mpr (Finset.mem_filter.mp hu).2.symm, rfl⟩)
    rcases hcover w x ((H.mem_neighborFinset w x).mp hx) with hw' | hx'
    · exact False.elim (hwS hw')
    · exact hx'
  have hbipartite : (∑ u : S, #(Finset.univ.filter fun w : W ↦ w ∉ S ∧ H.Adj u.1 w)) =
      ∑ w ∈ Finset.univ \ S, #(Finset.univ.filter fun u : S ↦ H.Adj u.1 w) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hS0 : (∑ w ∈ S, ∑ u : S, if w ∉ S ∧ H.Adj u.1 w then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hw]
    have hcompl : (∑ w ∈ Finset.univ \ S, ∑ u : S, if w ∉ S ∧ H.Adj u.1 w then 1 else 0) =
        ∑ w ∈ Finset.univ \ S, ∑ u : S, if H.Adj u.1 w then 1 else 0 :=
      Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun u _ ↦ by
        simp [(Finset.mem_sdiff.mp hw).2]
    omega
  have hsum_in : (∑ u : S, H.degree u.1) =
      (∑ u : S, H'.degree u) + ∑ u : S, #(Finset.univ.filter fun w : W ↦ w ∉ S ∧ H.Adj u.1 w) := by
    simp_rw [hdeg_in]; exact Finset.sum_add_distrib
  have hsum_out : (∑ w ∈ Finset.univ \ S, H.degree w) =
      ∑ w ∈ Finset.univ \ S, #(Finset.univ.filter fun u : S ↦ H.Adj u.1 w) :=
    Finset.sum_congr rfl hdeg_out
  have h2H'_eq : ∑ u : S, H'.degree u = 2 * (H.degree v).choose 2 := by
    calc ∑ u : S, H'.degree u = ∑ u : S, (H.induce (S : Set W)).degree u := rfl
      _ = 2 * #(H.induce (S : Set W)).edgeFinset := H'.sum_degrees_eq_twice_card_edges
      _ = 2 * (H.degree v).choose 2 := by rw [hH'_edges]
  have h2H_split : (∑ u : S, H.degree u.1) + ∑ w ∈ Finset.univ \ S, H.degree w =
      2 * #H.edgeFinset := hsplit.symm.trans h2H
  rw [hsum_in, hsum_out, h2H'_eq, ← hbipartite] at h2H_split
  have hB : (∑ u : S, #(Finset.univ.filter fun w : W ↦ w ∉ S ∧ H.Adj u.1 w)) +
      (H.degree v).choose 2 = #H.edgeFinset := by omega
  rw [hsum_in, h2H'_eq]
  omega

private lemma degree_induce_compl_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (v : W) (u : {w : W // w ≠ v}) :
    (H.induce {w : W | w ≠ v}).degree u =
      if u.1 ∈ H.neighborFinset v then H.degree u.1 - 1 else H.degree u.1 := by
  let H' := H.induce {w : W | w ≠ v}
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (H'.neighborFinset u).card = ((H.neighborFinset u.1).erase v).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    · rw [Finset.mem_erase, H.mem_neighborFinset]
      exact ⟨x.2, (H'.mem_neighborFinset u x).mp hx⟩
    · rw [Finset.mem_erase, H.mem_neighborFinset] at hw
      exact ⟨⟨w, hw.1⟩, (H'.mem_neighborFinset u ⟨w, hw.1⟩).mpr hw.2, rfl⟩
  rw [hcard]
  split_ifs with huv
  · exact Finset.card_erase_of_mem ((H.mem_neighborFinset u.1 v).mpr
      ((H.mem_neighborFinset v u.1).mp huv).symm)
  · rw [Finset.erase_eq_of_notMem fun hvu ↦
      huv ((H.mem_neighborFinset v u.1).mpr ((H.mem_neighborFinset u.1 v).mp hvu).symm)]

private lemma degreeEntropySum_delete_vertex {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W)
    (hge1 : ∀ u : {w : W // w ≠ v}, u.1 ∈ H.neighborFinset v → 1 ≤ H.degree u.1) :
    degreeEntropySum H =
      degreeEntropySum (H.induce {w : W | w ≠ v}) + entropyTerm (H.degree v) +
        ∑ u : {w : W // w ∈ H.neighborFinset v},
          (entropyTerm ((((H.induce {w : W | w ≠ v}).degree
              ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ) + 1) -
            entropyTerm (((H.induce {w : W | w ≠ v}).degree
              ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ)) := by
  let H' := H.induce {w : W | w ≠ v}
  rw [degreeEntropySum_eq_sum, degreeEntropySum_eq_sum]
  have hsplit_v : ∑ w : W, entropyTerm (H.degree w) =
      entropyTerm (H.degree v) + ∑ u : {w : W // w ≠ v}, entropyTerm (H.degree u.1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ entropyTerm (H.degree w)) (Finset.mem_univ v),
      ← Finset.sum_subtype (Finset.univ.erase v)
        (fun w ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ w)))
        (fun w ↦ entropyTerm (H.degree w))]
  have hdiff_H' : (∑ u : {w : W // w ≠ v}, entropyTerm (H.degree u.1)) -
      (∑ u : {w : W // w ≠ v}, entropyTerm (H'.degree u)) =
      ∑ u : {w : W // w ∈ H.neighborFinset v},
        (entropyTerm ((((H'.degree
            ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ) + 1)) -
          entropyTerm (((H'.degree
            ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    let S' : Finset {w : W // w ≠ v} := Finset.univ.filter fun u ↦ u.1 ∈ H.neighborFinset v
    have hcompl0 : ∑ u ∈ Finset.univ \ S',
        (entropyTerm (H.degree u.1) - entropyTerm (H'.degree u)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hnot : u.1 ∉ H.neighborFinset v := fun h ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hdeg : H'.degree u = H.degree u.1 := by
          rw [degree_induce_compl_eq, ite_eq_right hnot]
        rw [hdeg, sub_self]
    rw [← Finset.sum_sdiff (Finset.subset_univ S'), hcompl0, zero_add]
    let eS : {w : W // w ∈ H.neighborFinset v} ≃ {u : {w : W // w ≠ v} // u ∈ S'} :=
      { toFun := fun u ↦ ⟨⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
        invFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [← Finset.sum_coe_sort S']
    refine (Fintype.sum_equiv eS _ _ fun u ↦ ?_).symm
    let u' : {w : W // w ≠ v} := ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩
    have hdeg_u' : H'.degree u' = H.degree u.1 - 1 := by
      rw [degree_induce_compl_eq, ite_eq_left u.2]
    have hcast : ((H'.degree u' : ℕ) : ℝ) + 1 = (H.degree u.1 : ℝ) := by
      rw [hdeg_u']; exact_mod_cast Nat.sub_add_cancel (hge1 u' u.2)
    change entropyTerm ((H'.degree u' : ℝ) + 1) - entropyTerm (H'.degree u') =
      entropyTerm (H.degree u.1) - entropyTerm (H'.degree u')
    rw [hcast]
  have h1 : (∑ u : {w : W // w ≠ v}, entropyTerm (H.degree u.1)) =
      (∑ u : {w : W // w ≠ v}, entropyTerm (H'.degree u)) +
        ∑ u : {w : W // w ∈ H.neighborFinset v},
          (entropyTerm ((((H'.degree
              ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ) + 1)) -
            entropyTerm (((H'.degree
              ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ))) :=
    eq_add_of_sub_eq' hdiff_H'
  rw [hsplit_v, h1]
  dsimp only [H']
  rw [← add_assoc, add_comm (entropyTerm (H.degree v)), add_assoc, ← add_assoc]
  convert rfl

private lemma induce_compl_edges_and_degrees {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k m : ℕ) (hk : 3 ≤ k) (hm : k.choose 2 ≤ m)
    (hH_pos : ∀ w : W, 0 < H.degree w) (hH_clique : H.cliqueNum = k)
    (hH_edges : #H.edgeFinset = m) (v : W) (hdeg_v : H.degree v = H.cliqueNum - 1)
    (hNv_clique : H.IsClique (H.neighborFinset v : Set W))
    (hcover : ∀ x y : W, H.Adj x y → x ∈ H.neighborFinset v ∨ y ∈ H.neighborFinset v)
    (eqvN : Fin (k - 1) ≃ {w : W // w ∈ H.neighborFinset v}) :
    let H' := H.induce {w : W | w ≠ v}
    #H'.edgeFinset = m - (k - 1) ∧
      (∀ u : {w : W // w ≠ v}, 0 < H'.degree u) ∧
      ∑ j : Fin (k - 1), H'.degree ⟨(eqvN j).1,
        (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ =
        m + (k - 1).choose 2 - (k - 1) := by
  intro H'
  rw [← hH_clique] at hk hm
  subst hH_clique
  have hge1_N : ∀ u : {w : W // w ≠ v}, u.1 ∈ H.neighborFinset v → 2 ≤ H.degree u.1 := fun u hu ↦ by
    have hcard_ge2 : 2 ≤ (insert v ((H.neighborFinset v).erase u.1)).card := by
      have hv_not : v ∉ (H.neighborFinset v).erase u.1 := fun h ↦
        H.notMem_neighborFinset_self v (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_v]
      omega
    have hsub : insert v ((H.neighborFinset v).erase u.1) ⊆ H.neighborFinset u.1 := by
      intro w hw
      rw [H.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with hwv | hw'
      · rw [hwv]; exact ((H.mem_neighborFinset v u.1).mp hu).symm
      · exact hNv_clique hu (Finset.mem_of_mem_erase hw') (Finset.ne_of_mem_erase hw').symm
    rw [← H.card_neighborFinset_eq_degree]
    exact hcard_ge2.trans (Finset.card_le_card hsub)
  have hH'_pos : ∀ u : {w : W // w ≠ v}, 0 < H'.degree u := fun u ↦ by
    rw [degree_induce_compl_eq]
    split_ifs with hu
    · have := hge1_N u hu; omega
    · exact hH_pos u.1
  have hSN_card : (H.neighborFinset v).card = H.cliqueNum - 1 := by
    rw [← hdeg_v, H.card_neighborFinset_eq_degree]
  have hH'_edges : #H'.edgeFinset = m - (H.cliqueNum - 1) := by
    have h2H := H.sum_degrees_eq_twice_card_edges
    have h2H' : (∑ u : {w : W // w ≠ v}, H'.degree u) = 2 * #H'.edgeFinset := by
      convert H'.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ w : W, H.degree w =
        H.degree v + ∑ u : {w : W // w ≠ v}, H.degree u.1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ H.degree w) (Finset.mem_univ v),
        ← Finset.sum_subtype (Finset.univ.erase v)
          (fun w ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ w)))
          (fun w ↦ H.degree w)]
    have hsum_H' : ∑ u : {w : W // w ≠ v}, H.degree u.1 =
        (∑ u : {w : W // w ≠ v}, H'.degree u) + (H.cliqueNum - 1) := by
      let P : {w : W // w ≠ v} → Prop := fun u ↦ u.1 ∈ H.neighborFinset v
      have hfilt_card : (Finset.univ.filter P).card = H.cliqueNum - 1 := by
        rw [← hSN_card]
        refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
          ⟨⟨w, (H.ne_of_adj ((H.mem_neighborFinset v w).mp hw)).symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      have h1 : ∑ u : {w : W // w ≠ v}, H'.degree u =
          (∑ u ∈ Finset.univ.filter P, (H.degree u.1 - 1)) +
            ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ P u), H.degree u.1 := by
        rw [← (Finset.univ : Finset {w : W // w ≠ v}).sum_filter_add_sum_filter_not
          P (fun u ↦ H'.degree u)]
        congr 1
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [degree_induce_compl_eq, ite_eq_left (Finset.mem_filter.mp hu).2]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [degree_induce_compl_eq, ite_eq_right (Finset.mem_filter.mp hu).2]
      have hsum_sub : (∑ u ∈ Finset.univ.filter P, (H.degree u.1 - 1)) +
          (Finset.univ.filter P).card = ∑ u ∈ Finset.univ.filter P, H.degree u.1 := by
        rw [← mul_one (Finset.univ.filter P).card, ← smul_eq_mul, ← Finset.sum_const,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel
          (by have := hge1_N u (Finset.mem_filter.mp hu).2; omega)
      have hpart := (Finset.univ : Finset {w : W // w ≠ v}).sum_filter_add_sum_filter_not
        P (fun u ↦ H.degree u.1)
      rw [← hpart, ← hsum_sub, hfilt_card]
      omega
    have hk_choose_pos : H.cliqueNum - 1 ≤ m :=
      (Nat.le_add_left _ _).trans
        ((choose_two_pred_sub (by omega : 2 ≤ H.cliqueNum)).symm.trans_le hm)
    rw [hsplit, hsum_H', h2H', hdeg_v, hH_edges] at h2H
    omega
  have hz_sum : ∑ j : Fin (H.cliqueNum - 1), H'.degree ⟨(eqvN j).1,
      (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ =
      m + (H.cliqueNum - 1).choose 2 - (H.cliqueNum - 1) := by
    have hsum_N := sum_degree_neighborFinset_of_cover H v hNv_clique hcover
    rw [hdeg_v, hH_edges] at hsum_N
    have h1 : (∑ j : Fin (H.cliqueNum - 1), H'.degree ⟨(eqvN j).1,
          (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩) =
        ∑ u : {w : W // w ∈ H.neighborFinset v}, H'.degree
          ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ :=
      Fintype.sum_equiv eqvN _ _ fun _ ↦ rfl
    have h2 : (∑ u : {w : W // w ∈ H.neighborFinset v}, H'.degree
          ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩) +
        (H.cliqueNum - 1) =
        ∑ u : {w : W // w ∈ H.neighborFinset v}, H.degree u.1 := by
      have hadd : (∑ u : {w : W // w ∈ H.neighborFinset v},
          (H'.degree ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ + 1)) =
          (∑ u : {w : W // w ∈ H.neighborFinset v},
            H'.degree ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩) +
          (H.cliqueNum - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          hSN_card, smul_eq_mul, mul_one]
      rw [← hadd]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      let u' : {w : W // w ≠ v} :=
        ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩
      have hdeg : H'.degree u' = H.degree u.1 - 1 := by
        rw [degree_induce_compl_eq, ite_eq_left u.2]
      have hge : 2 ≤ H.degree u.1 := hge1_N u' u.2
      rw [hdeg]; exact Nat.sub_add_cancel (by omega)
    have h12 : (∑ j : Fin (H.cliqueNum - 1), H'.degree ⟨(eqvN j).1,
          (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩) +
        (H.cliqueNum - 1) =
        ∑ u : {w : W // w ∈ H.neighborFinset v}, H.degree u.1 := h1 ▸ h2
    rw [hsum_N] at h12
    omega
  exact ⟨hH'_edges, hH'_pos, hz_sum⟩

private lemma cliqueNum_induce_compl_of_lt_choose_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) (k : ℕ)
    (hge : k - 1 ≤ (H.induce {w : W | w ≠ v}).cliqueNum)
    (hle : (H.induce {w : W | w ≠ v}).cliqueNum ≤ k)
    (hedges : #(H.induce {w : W | w ≠ v}).edgeFinset < k.choose 2) :
    (H.induce {w : W | w ≠ v}).cliqueNum = k - 1 := by
  by_contra hne
  have hH'_k : (H.induce {w : W | w ≠ v}).cliqueNum = k := by omega
  obtain ⟨T', hT'⟩ := (H.induce {w : W | w ≠ v}).exists_isNClique_cliqueNum
  rw [hH'_k] at hT'
  have hch := choose_two_le_card_edgeFinset_of_isNClique (H.induce {w : W | w ≠ v}) hT'
  omega

private lemma neighbor_diff_sum_le_adaptedColex (k m a b : ℕ) (hk : 2 ≤ k) (ha : 0 < a)
    (hb : b ≤ k - 2) (hm : (k - 1).choose 2 + a * (k - 1) + b = m) (z : Fin (k - 1) → ℕ)
    (hz_sum : ∑ j : Fin (k - 1), z j = m + (k - 1).choose 2 - (k - 1)) :
    let target :=
      (b : ℝ) * (entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ)) +
      ((k - 1 - b : ℕ) : ℝ) *
        (entropyTerm ((k + a - 2 : ℕ) : ℝ) - entropyTerm ((k + a - 3 : ℕ) : ℝ))
    (∑ j : Fin (k - 1),
      (entropyTerm (((z j : ℕ) : ℝ) + 1) - entropyTerm ((z j : ℕ) : ℝ))) ≤ target ∧
      ((∑ j : Fin (k - 1),
        (entropyTerm (((z j : ℕ) : ℝ) + 1) - entropyTerm ((z j : ℕ) : ℝ))) = target →
        ∀ j₁ j₂ : Fin (k - 1), z j₁ - z j₂ ≤ 1) := by
  intro target
  let t := (k - 1) * (k + a - 3) + b
  have ht_eq : m + (k - 1).choose 2 - (k - 1) = t := adaptedColex_neighbor_sum_eq hk ha hm
  rw [ht_eq] at hz_sum
  have hdiv_t : t / (k - 1) = k + a - 3 := by
    rw [Nat.mul_add_div (by omega : 0 < k - 1), Nat.div_eq_of_lt (by omega : b < k - 1), add_zero]
  have hmod_t : t % (k - 1) = b := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b < k - 1)]
  have hbal_sum : ∑ j : Fin (k - 1),
      (entropyTerm (((balancedNatSeq (k - 1) t j : ℕ) : ℝ) + 1) -
        entropyTerm ((balancedNatSeq (k - 1) t j : ℕ) : ℝ)) = target := by
    have hpt : ∀ j : Fin (k - 1),
        (entropyTerm (((balancedNatSeq (k - 1) t j : ℕ) : ℝ) + 1) -
          entropyTerm ((balancedNatSeq (k - 1) t j : ℕ) : ℝ)) =
        if j.val < b then
          entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ)
        else
          entropyTerm ((k + a - 2 : ℕ) : ℝ) - entropyTerm ((k + a - 3 : ℕ) : ℝ) := fun j ↦ by
      rw [balancedNatSeq_apply, hdiv_t, hmod_t]
      split_ifs with hj
      · rw [show k + a - 3 + 1 = k + a - 2 by omega,
          show ((k + a - 2 : ℕ) : ℝ) + 1 = ((k + a - 1 : ℕ) : ℝ) by
            exact_mod_cast (by omega : k + a - 2 + 1 = k + a - 1)]
      · rw [add_zero, show ((k + a - 3 : ℕ) : ℝ) + 1 = ((k + a - 2 : ℕ) : ℝ) by
            exact_mod_cast (by omega : k + a - 3 + 1 = k + a - 2)]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const,
      card_filter_fin_lt (k - 1) b (by omega),
      card_filter_fin_not_lt (k - 1) b (by omega), nsmul_eq_mul]
    rfl
  have hz_le := sum_entropyDiff_le_balanced_nat (by omega : 0 < k - 1) zero_lt_one z hz_sum
  refine ⟨by linarith, fun heq j₁ j₂ ↦ ?_⟩
  have hdiff := (sum_entropyDiff_eq_balanced_nat_iff (by omega : 0 < k - 1) zero_lt_one z hz_sum).mp
    (heq.trans hbal_sum.symm) j₁ j₂
  omega

private lemma degreeEntropySum_adaptedColex_target_a1 (k m b : ℕ) (hk : 3 ≤ k) (hb : b ≤ k - 2)
    (hm : (k - 1).choose 2 + 1 * (k - 1) + b = m) :
    degreeEntropySum (adaptedColex (m - (k - 1)) (k - 1)) + entropyTerm ((k - 1 : ℕ) : ℝ) +
      ((b : ℝ) * (entropyTerm ((k + 1 - 1 : ℕ) : ℝ) - entropyTerm ((k + 1 - 2 : ℕ) : ℝ)) +
      ((k - 1 - b : ℕ) : ℝ) *
        (entropyTerm ((k + 1 - 2 : ℕ) : ℝ) - entropyTerm ((k + 1 - 3 : ℕ) : ℝ))) =
      degreeEntropySum (adaptedColex m k) := by
  let m' := m - (k - 1)
  obtain ⟨hq, hr⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) hb hm.symm
  rw [degreeEntropySum_adaptedColex m k (by omega), hq, hr,
    show k - 1 + 1 = k by omega, show k - 2 + 1 = k - 1 by omega,
    show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega,
    show k + 1 - 3 = k - 2 by omega]
  by_cases hb_lt : b < k - 2
  · obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1)
      (by omega : b ≤ (k - 1) - 2)
      (show m' = ((k - 1) - 1).choose 2 + 1 * ((k - 1) - 1) + b by
        have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
        omega)
    rw [degreeEntropySum_adaptedColex m' (k - 1) (by omega), hq', hr',
      show (k - 1) - 1 + 1 = k - 1 by omega,
      show (k - 1) - 2 + 1 = k - 2 by omega,
      show (k - 1) - 1 = k - 2 by omega,
      show k - 2 - b = k - 1 - b - 1 by omega]
    have hcast : ((k - 1 - b - 1 : ℕ) : ℝ) + 1 = ((k - 1 - b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k - 1 - b - 1 + 1 = k - 1 - b)
    rw [← hcast]
    ring
  · have hb_eq : b = k - 2 := by omega
    subst hb_eq
    obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1)
      (by omega : 0 ≤ (k - 1) - 2)
      (show m' = ((k - 1) - 1).choose 2 + 2 * ((k - 1) - 1) + 0 by
        have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
        omega)
    rw [degreeEntropySum_adaptedColex m' (k - 1) (by omega), hq', hr',
      show (k - 1) - 2 + 2 = k - 1 by omega,
      show (k - 1) - 1 - 0 = k - 2 by omega,
      show (k - 1) - 1 = k - 2 by omega,
      show k - 1 - (k - 2) = 1 by omega]
    simp only [CharP.cast_eq_zero, zero_mul, entropyTerm_zero, add_zero, Nat.cast_one, one_mul]
    ring

private lemma degreeEntropySum_adaptedColex_target_ge2 (k m a b : ℕ) (hk : 3 ≤ k) (ha : 2 ≤ a)
    (hb : b ≤ k - 2) (hm : (k - 1).choose 2 + a * (k - 1) + b = m) :
    degreeEntropySum (adaptedColex (m - (k - 1)) k) + entropyTerm ((k - 1 : ℕ) : ℝ) +
      ((b : ℝ) * (entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ)) +
      ((k - 1 - b : ℕ) : ℝ) *
        (entropyTerm ((k + a - 2 : ℕ) : ℝ) - entropyTerm ((k + a - 3 : ℕ) : ℝ))) =
      degreeEntropySum (adaptedColex m k) := by
  let m' := m - (k - 1)
  obtain ⟨hq, hr⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) hb hm.symm
  obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) hb
    (show m' = (k - 1).choose 2 + (a - 1) * (k - 1) + b by
      have : (a - 1) * (k - 1) + (k - 1) = a * (k - 1) := by
        zify [show 1 ≤ a by omega]; ring
      omega)
  rw [degreeEntropySum_adaptedColex m k (by omega), hq, hr,
    degreeEntropySum_adaptedColex m' k (by omega), hq', hr',
    show k - 1 + a = k + a - 1 by omega,
    show k - 2 + a = k + a - 2 by omega,
    show k - 1 + (a - 1) = k + a - 2 by omega,
    show k - 2 + (a - 1) = k + a - 3 by omega]
  have ha_cast : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ a)).symm
  rw [ha_cast]
  ring

private lemma degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree :
    ∀ (k m : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      2 ≤ k → k.choose 2 ≤ m →
      H.IsThresholdGraph → (∀ w : W, 0 < H.degree w) →
      H.cliqueNum = k → #H.edgeFinset = m →
      degreeEntropySum H ≤ degreeEntropySum (adaptedColex m k) ∧
        (degreeEntropySum H = degreeEntropySum (adaptedColex m k) →
          Nonempty (H ≃g adaptedColex m k))
  | k, m, W, _, H, _, hk, hm, hH_thresh, hH_pos, hH_clique, hH_edges => by
    classical
    rcases eq_or_lt_of_le hk with rfl | hk3
    · obtain ⟨e⟩ := iso_adaptedColex_of_cliqueNum_two H hH_thresh hH_pos hH_clique hH_edges
      exact ⟨(degreeEntropySum_congr_iso e).le, fun _ ↦ ⟨e⟩⟩
    · rcases eq_or_lt_of_le hm with rfl | hm_gt
      · obtain ⟨e⟩ := iso_adaptedColex_of_eq_choose_two H hH_pos hk hH_clique hH_edges
        exact ⟨(degreeEntropySum_congr_iso e).le, fun _ ↦ ⟨e⟩⟩
      · obtain ⟨v, hdeg_v, hNv_clique, hcover, hH'_ge, hH'_le⟩ :=
          exists_simplicial_degree_sub_one_of_isThresholdGraph H hH_thresh hH_pos (hH_clique ▸ hk)
        rw [hH_clique] at hH'_ge hH'_le
        let H' := H.induce {w : W | w ≠ v}
        change k - 1 ≤ H'.cliqueNum at hH'_ge
        change H'.cliqueNum ≤ k at hH'_le
        have hH'_thresh : H'.IsThresholdGraph := hH_thresh.induce _
        have hSN_card : (H.neighborFinset v).card = k - 1 := by
          rw [← hH_clique, ← hdeg_v, H.card_neighborFinset_eq_degree]
        let eqvN : Fin (k - 1) ≃ {w : W // w ∈ H.neighborFinset v} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSN_card])).symm
        obtain ⟨hH'_edges, hH'_pos, hz_sum⟩ := induce_compl_edges_and_degrees
          H k m hk3 hm hH_pos hH_clique hH_edges v hdeg_v hNv_clique hcover eqvN
        let z : Fin (k - 1) → ℕ := fun j ↦ H'.degree ⟨(eqvN j).1,
          (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩
        have hch_le : (k - 1).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
        have hm_eq0 := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k) (hch_le.trans hm)
        have hb0 := adaptedColexRem_le (m := m) (by omega : 2 ≤ k)
        have ha_pos0 : 0 < adaptedColexQuot m k := adaptedColexQuot_pos_of_choose_le (by omega) hm
        obtain ⟨a, ha_eq⟩ : ∃ a, adaptedColexQuot m k = a := ⟨_, rfl⟩
        obtain ⟨b, hb_eq⟩ : ∃ b, adaptedColexRem m k = b := ⟨_, rfl⟩
        rw [ha_eq] at hm_eq0 ha_pos0
        rw [hb_eq] at hm_eq0 hb0
        obtain ⟨hz_le, hz_eq_iff⟩ := neighbor_diff_sum_le_adaptedColex
          k m a b hk ha_pos0 hb0 hm_eq0 z hz_sum
        have hH_decomp := degreeEntropySum_delete_vertex H v (fun u hu ↦ by
          have := hH'_pos u; rw [degree_induce_compl_eq, ite_eq_left hu] at this; omega)
        have hsum_N_eq : (∑ u : {w : W // w ∈ H.neighborFinset v},
            (entropyTerm (((H'.degree
                ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ) + 1) -
              entropyTerm ((H'.degree
                ⟨u.1, (H.ne_of_adj ((H.mem_neighborFinset v u.1).mp u.2)).symm⟩ : ℕ) : ℝ))) =
            ∑ j : Fin (k - 1),
              (entropyTerm (((z j : ℕ) : ℝ) + 1) - entropyTerm ((z j : ℕ) : ℝ)) :=
          (Fintype.sum_equiv eqvN _ _ fun _ ↦ rfl).symm
        rw [hdeg_v, hH_clique, hsum_N_eq] at hH_decomp
        let m' := m - (k - 1)
        have hch_sub := choose_two_pred_sub hk
        have htot_eq := adaptedColex_neighbor_sum_eq hk ha_pos0 hm_eq0
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha_pos0) with ha1 | ha2
        · have ha_eq1 : a = 1 := ha1.symm
          subst ha_eq1
          have hH'_clique : H'.cliqueNum = k - 1 :=
            cliqueNum_induce_compl_of_lt_choose_two H v k hH'_ge hH'_le (by omega)
          obtain ⟨ih_le, ih_eq⟩ := degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree
            (k - 1) m' H' (by omega) (by omega) hH'_thresh hH'_pos hH'_clique hH'_edges
          have htarget_eq := degreeEntropySum_adaptedColex_target_a1 k m b hk3 hb0 hm_eq0
          refine ⟨by linarith, fun heq_sum ↦ ?_⟩
          obtain ⟨e'⟩ := ih_eq (by linarith)
          have hz_ge := all_ge_of_sum_ge_of_diff_le_one (by omega : 0 < k - 1) z (k - 2)
            (by rw [hz_sum, htot_eq, show k + 1 - 3 = k - 2 by omega]; omega)
            (hz_eq_iff (by linarith))
          by_cases hb_lt : b < k - 2
          · obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1)
              (by omega : b ≤ (k - 1) - 2)
              (show m' = ((k - 1) - 1).choose 2 + 1 * ((k - 1) - 1) + b by
                have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
                omega)
            rw [adaptedColex_def, hq', hr'] at e'
            rw [adaptedColex_def, ha_eq, hb_eq]
            exact adaptedColex_apex_glue_a1_lt H k b hk3 hb_lt v eqvN e' hz_ge
          · have hb_eq' : b = k - 2 := by omega
            subst hb_eq'
            obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1)
              (by omega : 0 ≤ (k - 1) - 2)
              (show m' = ((k - 1) - 1).choose 2 + 2 * ((k - 1) - 1) + 0 by
                have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
                omega)
            rw [adaptedColex_def, hq', hr'] at e'
            rw [adaptedColex_def, ha_eq, hb_eq]
            exact adaptedColex_apex_glue_a1_top H k hk3 v hNv_clique eqvN e'
        · have ha_ge2 : 2 ≤ a := by omega
          have hm'_ge : k.choose 2 ≤ m' := by
            have : (k - 1) * 2 ≤ (k - 1) * a := Nat.mul_le_mul_left (k - 1) ha_ge2
            rw [mul_comm (k - 1) a] at this
            omega
          have hH'_ub : degreeEntropySum H' ≤ degreeEntropySum (adaptedColex m' k) ∧
              (H'.cliqueNum = k - 1 →
                degreeEntropySum H' < degreeEntropySum (adaptedColex m' k)) := by
            rcases eq_or_lt_of_le hH'_ge with hH'_eq_k1 | hH'_gt_k1
            · obtain ⟨ih_le, _⟩ := degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree
                (k - 1) m' H' (by omega) (by omega) hH'_thresh hH'_pos hH'_eq_k1.symm hH'_edges
              have hstrict_k := degreeEntropySum_adaptedColex_lt hk3 hm'_ge
              exact ⟨ih_le.trans hstrict_k.le, fun _ ↦ ih_le.trans_lt hstrict_k⟩
            · obtain ⟨ih_le, _⟩ := degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree
                k m' H' hk hm'_ge hH'_thresh hH'_pos (by omega) hH'_edges
              exact ⟨ih_le, fun h ↦ False.elim (by omega)⟩
          have htarget_eq := degreeEntropySum_adaptedColex_target_ge2 k m a b hk3 ha_ge2 hb0 hm_eq0
          refine ⟨by linarith [hH'_ub.1], fun heq_sum ↦ ?_⟩
          have hH'_k : H'.cliqueNum = k := by
            by_contra hne_k
            have := hH'_ub.2 (by omega)
            linarith
          obtain ⟨_, ih_eq⟩ := degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree
            k m' H' hk hm'_ge hH'_thresh hH'_pos hH'_k hH'_edges
          obtain ⟨e'⟩ := ih_eq (by linarith)
          have hz_ge := all_ge_of_sum_ge_of_diff_le_one (by omega : 0 < k - 1) z (k + a - 3)
            (by rw [hz_sum, htot_eq]; omega) (hz_eq_iff (by linarith))
          obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) hb0
            (show m' = (k - 1).choose 2 + (a - 1) * (k - 1) + b by
              have : (a - 1) * (k - 1) + (k - 1) = a * (k - 1) := by
                zify [ha_pos0]; ring
              omega)
          rw [adaptedColex_def, hq', hr'] at e'
          rw [adaptedColex_def, ha_eq, hb_eq]
          rcases eq_or_lt_of_le ha_ge2 with rfl | ha3
          · have hz_sum2 : ∑ j : Fin (k - 1), z j = (k - 1) * (k - 1) + b := by
              rw [hz_sum, htot_eq, show k + 2 - 3 = k - 1 by omega]
            exact adaptedColex_apex_glue_a_eq2 H k b hk3 hb0 v eqvN e' hz_ge hz_sum2
          · have hz_ge' : ∀ j : Fin (k - 1), k - 3 + a ≤ H'.degree ⟨(eqvN j).1,
                (H.ne_of_adj ((H.mem_neighborFinset v (eqvN j).1).mp (eqvN j).2)).symm⟩ :=
              fun j ↦ by have := hz_ge j; dsimp [z] at this; omega
            exact adaptedColex_apex_glue_a_ge3 H k a b hk3 ha3 hb0 v eqvN e' hz_ge'
termination_by k m => (k, m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- Among all finite threshold graphs `G` with clique number `k ≥ 2` and size `m ≥ \binom{k}{2}`,
the adapted colex graph `adaptedColex m k` maximizes `degreeEntropySum`. -/
theorem degreeEntropySum_le_adaptedColex_of_isThresholdGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k m : ℕ) (hk : 2 ≤ k) (hm : k.choose 2 ≤ m)
    (hG_thresh : G.IsThresholdGraph) (hG_clique : G.cliqueNum = k)
    (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G ≤ degreeEntropySum (adaptedColex m k) := by
  let H := nonIsolatedSubgraph G
  have hH_thresh : H.IsThresholdGraph := hG_thresh.induce _
  have hH_pos : ∀ u, 0 < H.degree u := pos_degree_nonIsolatedSubgraph G
  have hH_clique : H.cliqueNum = k := (cliqueNum_nonIsolatedSubgraph G (by omega)).trans hG_clique
  have hH_edges : #H.edgeFinset = m := (card_edgeFinset_nonIsolatedSubgraph G).trans hG_edges
  have h1 := (degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree k m H
    hk hm hH_thresh hH_pos hH_clique hH_edges).1
  rwa [degreeEntropySum_nonIsolatedSubgraph] at h1

/-- For `m = \binom{k-1}{2} + a(k - 1) + b` with `k ≥ 2`, `a > 0`, and `b ≤ k - 2`, every finite
threshold graph `G` with clique number `k` and size `m` satisfies
`degreeEntropySum G ≤ degreeEntropySum (adaptedColexGraph k a b)`. -/
theorem degreeEntropySum_le_adaptedColex_of_decomp
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k m a b : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (hb : b ≤ k - 2)
    (hm : m = (k - 1).choose 2 + a * (k - 1) + b)
    (hG_thresh : G.IsThresholdGraph) (hG_clique : G.cliqueNum = k)
    (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G ≤ degreeEntropySum (adaptedColexGraph k a b) := by
  have hm_ge : k.choose 2 ≤ m := by
    have hch := choose_two_pred_sub hk
    have ha1 : k - 1 ≤ a * (k - 1) := Nat.le_mul_of_pos_left (k - 1) ha
    omega
  obtain ⟨hq, hr⟩ := adaptedColex_unique_decomp hk hb hm
  have hle := degreeEntropySum_le_adaptedColex_of_isThresholdGraph
    G k m hk hm_ge hG_thresh hG_clique hG_edges
  rwa [degreeEntropySum_adaptedColex m k hk, hq, hr,
    ← degreeEntropySum_adaptedColexGraph k a b hk hb] at hle

/-- A finite threshold graph `G` with clique number `k ≥ 2` and size `m ≥ \binom{k}{2}` attains
`degreeEntropySum G = degreeEntropySum (adaptedColex m k)` if and only if its non-isolated induced
subgraph `nonIsolatedSubgraph G` is isomorphic to `adaptedColex m k`. -/
theorem degreeEntropySum_eq_adaptedColex_iff_of_isThresholdGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k m : ℕ) (hk : 2 ≤ k) (hm : k.choose 2 ≤ m)
    (hG_thresh : G.IsThresholdGraph) (hG_clique : G.cliqueNum = k)
    (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G = degreeEntropySum (adaptedColex m k) ↔
      Nonempty (nonIsolatedSubgraph G ≃g adaptedColex m k) := by
  let H := nonIsolatedSubgraph G
  have hH_thresh : H.IsThresholdGraph := hG_thresh.induce _
  have hH_pos : ∀ u, 0 < H.degree u := pos_degree_nonIsolatedSubgraph G
  have hH_clique : H.cliqueNum = k := (cliqueNum_nonIsolatedSubgraph G (by omega)).trans hG_clique
  have hH_edges : #H.edgeFinset = m := (card_edgeFinset_nonIsolatedSubgraph G).trans hG_edges
  rw [← degreeEntropySum_nonIsolatedSubgraph G]
  refine ⟨(degreeEntropySum_le_and_eq_iff_adaptedColex_of_pos_degree k m H
    hk hm hH_thresh hH_pos hH_clique hH_edges).2, fun ⟨e⟩ ↦ degreeEntropySum_congr_iso e⟩

/-- A finite threshold graph `G` without isolated vertices having clique number `k ≥ 2` and size
`m ≥ \binom{k}{2}` attains `degreeEntropySum G = degreeEntropySum (adaptedColex m k)` if and only
if `G ≃g adaptedColex m k`. -/
theorem degreeEntropySum_eq_adaptedColex_iff_of_pos_degree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k m : ℕ) (hk : 2 ≤ k) (hm : k.choose 2 ≤ m)
    (hG_thresh : G.IsThresholdGraph) (hG_pos : ∀ v : V, 0 < G.degree v)
    (hG_clique : G.cliqueNum = k) (hG_edges : #G.edgeFinset = m) :
    degreeEntropySum G = degreeEntropySum (adaptedColex m k) ↔
      Nonempty (G ≃g adaptedColex m k) := by
  rw [degreeEntropySum_eq_adaptedColex_iff_of_isThresholdGraph
    G k m hk hm hG_thresh hG_clique hG_edges]
  obtain ⟨e₀⟩ := iso_nonIsolatedSubgraph_of_pos_degree G hG_pos
  exact ⟨fun ⟨e⟩ ↦ ⟨e₀.trans e⟩, fun ⟨e⟩ ↦ ⟨e₀.symm.trans e⟩⟩

end ExtremalThreshold

end Papers.arxiv_2204_08251
