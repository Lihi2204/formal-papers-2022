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

public import Papers.arxiv_2204_08251.TreesExtremal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Three-Leaf Trees and the Second-Smallest Tree Entropy

This module formalizes the second-smallest tree entropy statement in Proposition 7 and its
general convex extension on line 150 of Cambie and
Mazzamurro (`arXiv:2204.08251`):
1. Exact formulas `generalDegreeSum_of_isTree_of_leafCount_eq_three` and
   `degreeEntropySum_of_isTree_of_leafCount_eq_three`, together with strict separation from the
   path graph (`pathGraph_lt_generalDegreeSum_of_leafCount_eq_three`,
   `pathGraph_lt_degreeEntropySum_of_leafCount_eq_three`).
2. Lower bound `three_le_leafCount_of_isTree_of_isEmpty_iso_pathGraph`, strict majorization
   `majorizedBy_three_leaves_of_three_lt_leafCount`, and minimality of `3`-leaf trees among
   non-path trees for both `generalDegreeSum` and `degreeEntropySum` / `degreeEntropy`.
3. Explicit `3`-leaf tree family `threeLeafTree` for `n ≥ 4` and existence witness
   `exists_isTree_leafCount_eq_three`.

## Main declarations

* `Papers.arxiv_2204_08251.four_le_card_of_isTree_of_leafCount_eq_three`,
  `Papers.arxiv_2204_08251.generalDegreeSum_of_isTree_of_leafCount_eq_three`,
  `Papers.arxiv_2204_08251.degreeEntropySum_of_isTree_of_leafCount_eq_three`
* `Papers.arxiv_2204_08251.pathGraph_lt_generalDegreeSum_of_leafCount_eq_three`,
  `Papers.arxiv_2204_08251.pathGraph_lt_degreeEntropySum_of_leafCount_eq_three`
* `Papers.arxiv_2204_08251.three_le_leafCount_of_isTree_of_isEmpty_iso_pathGraph`,
  `Papers.arxiv_2204_08251.majorizedBy_three_leaves_of_three_lt_leafCount`
* `Papers.arxiv_2204_08251.generalDegreeSum_three_leaves_lt_of_three_lt_leafCount`,
  `Papers.arxiv_2204_08251.generalDegreeSum_three_leaves_le_of_isEmpty_iso_pathGraph`,
  `Papers.arxiv_2204_08251.degreeEntropySum_three_leaves_lt_of_three_lt_leafCount`,
  `Papers.arxiv_2204_08251.degreeEntropySum_three_leaves_le_of_isEmpty_iso_pathGraph`,
  `Papers.arxiv_2204_08251.degreeEntropy_le_three_leaves_of_isEmpty_iso_pathGraph`
* `Papers.arxiv_2204_08251.threeLeafTree`,
  `Papers.arxiv_2204_08251.exists_isTree_leafCount_eq_three`

## Source correspondence

In `EntropyPaper1_update.tex` (`arXiv:2204.08251`):
* **Proposition 7 (, lines 139–149, second-smallest tree value)**:
  `three_le_leafCount_of_isTree_of_isEmpty_iso_pathGraph`,
  `majorizedBy_three_leaves_of_three_lt_leafCount`,
  `degreeEntropySum_of_isTree_of_leafCount_eq_three`,
  `pathGraph_lt_degreeEntropySum_of_leafCount_eq_three`,
  `degreeEntropySum_three_leaves_lt_of_three_lt_leafCount`,
  `degreeEntropySum_three_leaves_le_of_isEmpty_iso_pathGraph`,
  `degreeEntropy_le_three_leaves_of_isEmpty_iso_pathGraph`,
  `exists_isTree_leafCount_eq_three`.
* **Line 150 (general convex degree sum `h_g(G) = ∑_i g(d_i)` on `3`-leaf trees)**:
  `generalDegreeSum_of_isTree_of_leafCount_eq_three`,
  `pathGraph_lt_generalDegreeSum_of_leafCount_eq_three`,
  `generalDegreeSum_three_leaves_lt_of_three_lt_leafCount`,
  `generalDegreeSum_three_leaves_le_of_isEmpty_iso_pathGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2204_08251

section ThreeLeafTrees

private lemma card_filter_fin_lt_threeLeaf {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < m) = m := by
  have h := Finset.card_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < m) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at h

private lemma card_filter_fin_ge_threeLeaf {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m) = n - m := by
  have hAB := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < m)
  rw [card_filter_fin_lt_threeLeaf hm, Finset.card_univ, Fintype.card_fin] at hAB; omega

private lemma sum_ite_lt_two_one {n m : ℕ} (hm : m ≤ n) :
    ∑ j : Fin n, (if j.1 < m then 2 else 1) = 2 * m + (n - m) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin n ↦ j.1 < m) (fun j : Fin n ↦ if j.1 < m then 2 else 1)).symm
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
      (if j.1 < m then 2 else 1) = 2 * m := by
    have hc : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
        (if j.1 < m then 2 else 1) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), 2 :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_filter.mp hj).2
    rw [hc, Finset.sum_const, card_filter_fin_lt_threeLeaf hm, smul_eq_mul, mul_comm]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m),
      (if j.1 < m then 2 else 1) = n - m := by
    have hc : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m),
        (if j.1 < m then 2 else 1) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m), 1 :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_filter.mp hj).2
    rw [hc, Finset.sum_const, card_filter_fin_ge_threeLeaf hm, smul_eq_mul, mul_one]
  rw [hsplit, h1, h2]

private lemma prefixSum_decSort_eq_sub_threeLeaf {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (TauCeti.decSort z) =
      ∑ i : Fin n, z i -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < m), TauCeti.decSort z i := by
  have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ i.1 < m) (TauCeti.decSort z)).symm
  rw [TauCeti.sum_decSort, ← TauCeti.prefixSum_def] at h; linarith

/-- A tree with `3` leaves has at least `4` vertices. -/
theorem four_le_card_of_isTree_of_leafCount_eq_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (h3 : leafCount G = 3) :
    4 ≤ Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  by_contra hlt
  have hle_card : leafCount G ≤ Fintype.card V := by
    rw [leafCount_def]
    exact (Finset.card_filter_le (Finset.univ : Finset V) (fun v ↦ G.degree v = 1)).trans
      (by rw [Finset.card_univ])
  have h3c : Fintype.card V = 3 := by omega
  have hsum := isTree_sum_degrees G hG
  have hall1 : ∀ v ∈ Finset.univ, G.degree v = 1 := fun v _ ↦ by
    have hsub : (Finset.univ.filter fun v : V ↦ G.degree v = 1) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [Finset.card_univ, h3c]; rw [leafCount_def] at h3; exact h3.ge)
    have hv : v ∈ Finset.univ.filter fun v : V ↦ G.degree v = 1 := by
      rw [hsub]; exact Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  have hsum3 : ∑ v : V, G.degree v = 3 := by
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, Finset.card_univ, h3c, smul_eq_mul, mul_one]
  omega

private lemma isTreeSortedDeg_of_leafCount_eq_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (h3 : leafCount G = 3) :
    ∀ i : Fin (Fintype.card V),
      isTreeSortedDeg G i =
        if i.1 = 0 then 3 else if i.1 < Fintype.card V - 3 then 2 else 1 := by
  have hn4 : 4 ≤ Fintype.card V := four_le_card_of_isTree_of_leafCount_eq_three G hG h3
  obtain ⟨hleaf, hnleaf⟩ := isTreeSortedDeg_leaf_split G hG (by omega)
  rw [h3] at hleaf hnleaf
  let target : Fin (Fintype.card V) → ℕ :=
    fun i ↦ if i.1 = 0 then 3 else if i.1 < Fintype.card V - 3 then 2 else 1
  have h0_ge3 : 3 ≤ isTreeSortedDeg G ⟨0, by omega⟩ := by
    by_contra hlt3
    have hle2 : isTreeSortedDeg G ⟨0, by omega⟩ ≤ 2 := by omega
    have hle_sum : ∑ i : Fin (Fintype.card V), isTreeSortedDeg G i ≤
        ∑ i : Fin (Fintype.card V), if i.1 < Fintype.card V - 3 then 2 else 1 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hi
        · exact (isTreeSortedDeg_antitone G (Fin.le_def.mpr (Nat.zero_le i.1))).trans hle2
        · rw [hleaf i (by omega)]
    rw [sum_isTreeSortedDeg G hG, sum_ite_lt_two_one (Nat.sub_le _ 3),
      Nat.sub_sub_self (by omega : 3 ≤ Fintype.card V)] at hle_sum
    omega
  have hpt : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))),
      target i ≤ isTreeSortedDeg G i := fun i _ ↦ by
    dsimp only [target]
    split_ifs with hi0 hin
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact h0_ge3
    · exact hnleaf i hin
    · rw [hleaf i (by omega)]
  have hsum_target : ∑ i : Fin (Fintype.card V), target i = 2 * (Fintype.card V - 1) := by
    have hsplit : ∑ i : Fin (Fintype.card V), target i =
        ∑ i : Fin (Fintype.card V),
          ((if i.1 < Fintype.card V - 3 then 2 else 1) +
            if i = ⟨0, by omega⟩ then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; simp [target, (by omega : 0 < Fintype.card V - 3)]
        · have hi0' : i.1 ≠ 0 := Fin.val_ne_of_ne hi0
          by_cases hin : i.1 < Fintype.card V - 3 <;> simp [target, hi0, hi0', hin]
    rw [hsplit, Finset.sum_add_distrib, sum_ite_lt_two_one (Nat.sub_le _ 3),
      Nat.sub_sub_self (by omega : 3 ≤ Fintype.card V), Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]; omega
  have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))), target i =
      ∑ i ∈ (Finset.univ : Finset (Fin (Fintype.card V))), isTreeSortedDeg G i :=
    hsum_target.trans (sum_isTreeSortedDeg G hG).symm
  exact fun i ↦ ((Finset.sum_eq_sum_iff_of_le hpt).mp hsum_eq i (Finset.mem_univ i)).symm

/-- Generalized degree sum of any tree `G` with `3` leaves:
`h_g(G) = g(3) + (n - 4) g(2) + 3 g(1)`. -/
theorem generalDegreeSum_of_isTree_of_leafCount_eq_three {V : Type*} [Fintype V]
    (g : ℝ → ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) (h3 : leafCount G = 3) :
    generalDegreeSum g G = g 3 + ((Fintype.card V - 4 : ℕ) : ℝ) * g 2 + 3 * g 1 := by
  have hn4 : 4 ≤ Fintype.card V := four_le_card_of_isTree_of_leafCount_eq_three G hG h3
  have hsum_dec : generalDegreeSum g G =
      ∑ i : Fin (Fintype.card V),
        g (TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i) := by
    simp_rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sortDesc (paddedDegreeTuple G (Fintype.card V) le_rfl))
      (fun i ↦ g (paddedDegreeTuple G (Fintype.card V) le_rfl i)),
      sum_comp_paddedDegreeTuple_card]
  rw [hsum_dec]
  simp_rw [decSort_paddedDegreeTuple_eq_nat, isTreeSortedDeg_of_leafCount_eq_three G hG h3]
  set S₂ : Finset (Fin (Fintype.card V)) :=
    (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      j.1 < Fintype.card V - 3).erase ⟨0, by omega⟩
  set S₁ : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun j : Fin (Fintype.card V) ↦ ¬ j.1 < Fintype.card V - 3
  have hterm : ∀ i : Fin (Fintype.card V),
      g ((if i.1 = 0 then 3
        else if i.1 < Fintype.card V - 3 then 2 else 1 : ℕ) : ℝ) =
      (if i = ⟨0, by omega⟩ then g 3 else 0) +
        (if i ∈ S₂ then g 2 else 0) +
        (if i ∈ S₁ then g 1 else 0) := fun i ↦ by
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0
      have h0_mem₂ : (⟨0, by omega⟩ : Fin (Fintype.card V)) ∉ S₂ := Finset.notMem_erase _ _
      have h0_mem₁ : (⟨0, by omega⟩ : Fin (Fintype.card V)) ∉ S₁ := by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp [h0_mem₂, h0_mem₁]
    · have hi0' : i.1 ≠ 0 := Fin.val_ne_of_ne hi0
      by_cases hin : i.1 < Fintype.card V - 3
      · have h_mem₂ : i ∈ S₂ :=
          Finset.mem_erase.mpr ⟨hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩⟩
        have h_mem₁ : i ∉ S₁ := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp [hi0, hi0', hin, h_mem₂, h_mem₁]
      · have h_mem₂ : i ∉ S₂ := fun h ↦ hin (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
        have h_mem₁ : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩
        simp [hi0, hi0', hin, h_mem₂, h_mem₁]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have hcard₂ : S₂.card = Fintype.card V - 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
      card_filter_fin_lt_threeLeaf (Nat.sub_le _ 3)]; omega
  have hcard₁ : S₁.card = 3 := by
    rw [card_filter_fin_ge_threeLeaf (Nat.sub_le _ 3)]; omega
  rw [hcard₂, hcard₁]
  norm_num

/-- Degree-entropy sum of any tree `G` with `3` leaves:
`h(G) = f(3) + (n - 4) f(2)`. -/
theorem degreeEntropySum_of_isTree_of_leafCount_eq_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (h3 : leafCount G = 3) :
    degreeEntropySum G = entropyTerm 3 + ((Fintype.card V - 4 : ℕ) : ℝ) * entropyTerm 2 := by
  have h := generalDegreeSum_of_isTree_of_leafCount_eq_three entropyTerm G hG h3
  rwa [generalDegreeSum_def, ← degreeEntropySum_def, entropyTerm_one, mul_zero, add_zero] at h

/-- Every tree with `3` leaves has strictly larger `generalDegreeSum g` than the path graph of
the same order for any function `g : ℝ → ℝ` strictly convex on `[0, ∞)`. -/
theorem pathGraph_lt_generalDegreeSum_of_leafCount_eq_three {V : Type*} [Fintype V]
    {g : ℝ → ℝ} (hg : StrictConvexOn ℝ (Set.Ici 0) g)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (h3 : leafCount G = 3) :
    generalDegreeSum g (pathGraph (Fintype.card V)) < generalDegreeSum g G := by
  have hn4 : 4 ≤ Fintype.card V := four_le_card_of_isTree_of_leafCount_eq_three G hG h3
  have hmaj := majorizedBy_pathGraph G hG (by omega)
  have hne : TauCeti.decSort
      (paddedDegreeTuple (pathGraph (Fintype.card V)) (Fintype.card V) (Fintype.card_fin _).le) ≠
      TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) := by
    intro heq
    have h0 := congr_fun heq ⟨0, by omega⟩
    rw [decSort_paddedDegreeTuple_pathGraph (by omega), decSort_paddedDegreeTuple_eq_nat,
      isTreeSortedDeg_of_leafCount_eq_three G hG h3] at h0
    simp [(by omega : 0 < Fintype.card V - 2)] at h0
  have hkar := hmaj.sum_comp_lt_of_strictConvexOn hg
    (paddedDegreeTuple_nonneg G (Fintype.card V) le_rfl) hne
  rwa [sum_comp_paddedDegreeTuple_of_card_eq g (pathGraph (Fintype.card V))
      (Fintype.card_fin _).le (Fintype.card_fin _),
    sum_comp_paddedDegreeTuple_card] at hkar

/-- Every tree with `3` leaves has strictly larger `degreeEntropySum` than the path graph of the
same order. -/
theorem pathGraph_lt_degreeEntropySum_of_leafCount_eq_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (h3 : leafCount G = 3) :
    degreeEntropySum (pathGraph (Fintype.card V)) < degreeEntropySum G :=
  pathGraph_lt_generalDegreeSum_of_leafCount_eq_three strictConvexOn_entropyTerm G hG h3

/-- Any tree not isomorphic to `pathGraph` has at least `3` leaves. -/
theorem three_le_leafCount_of_isTree_of_isEmpty_iso_pathGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hnot : IsEmpty (G ≃g pathGraph (Fintype.card V))) :
    3 ≤ leafCount G := by
  classical
  by_contra hlt
  have hle2 : leafCount G ≤ 2 := by omega
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · exact hnot.false (nonempty_iso_of_card_eq_one G (pathGraph (Fintype.card V))
      h1.symm ((Fintype.card_fin _).trans h1.symm)).some
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
    obtain ⟨u₁, u₂, hne12, hu₁, hu₂⟩ := hG.exists_ne_and_degree_eq_one
    set L : Finset V := Finset.univ.filter fun v : V ↦ G.degree v = 1
    have hsub : ({u₁, u₂} : Finset V) ⊆ L := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
      · rw [Finset.mem_singleton.mp hv2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩
    have hLeq : L = {u₁, u₂} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12]; exact hle2)).symm
    have hge2_compl : ∀ v ∈ Finset.univ \ L, 2 ≤ G.degree v := fun v hv ↦ by
      have hne1 : G.degree v ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hv).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have hge1 := isTree_minDegree_pos G hG (Nat.succ_le_of_lt hn2) v; omega
    have hsum_split := Finset.sum_sdiff (s₁ := L) (s₂ := (Finset.univ : Finset V))
      (f := fun v ↦ G.degree v) (Finset.subset_univ L)
    have hLsum : ∑ v ∈ L, G.degree v = 2 := by rw [hLeq, Finset.sum_pair hne12, hu₁, hu₂]
    have hcard_compl : (Finset.univ \ L).card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, hLeq,
        Finset.card_pair hne12]
    have hcompl_sum : ∑ v ∈ Finset.univ \ L, G.degree v = 2 * (Fintype.card V - 2) := by
      have := isTree_sum_degrees G hG; omega
    have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      by_cases hv : v ∈ L
      · rw [(Finset.mem_filter.mp hv).2]; decide
      · have hv_mem : v ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        by_contra hgt2
        have hv_ge3 : 3 ≤ G.degree v := by omega
        have hother_ge : 2 * (Fintype.card V - 3) ≤
            ∑ w ∈ (Finset.univ \ L).erase v, G.degree w := by
          have h1 := Finset.card_nsmul_le_sum ((Finset.univ \ L).erase v) (fun w ↦ G.degree w) 2
            fun w hw ↦ hge2_compl w (Finset.mem_of_mem_erase hw)
          have hcard_e : ((Finset.univ \ L).erase v).card = Fintype.card V - 3 := by
            rw [Finset.card_erase_of_mem hv_mem, hcard_compl]; omega
          simpa [hcard_e, smul_eq_mul, mul_comm] using h1
        have hsplit_v := Finset.add_sum_erase (Finset.univ \ L) (fun w ↦ G.degree w) hv_mem
        omega
    exact hnot.false (SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two hG hdeg_le).some

private lemma sum_filter_lt_threeLeaf_aux {n m : ℕ} (hm : m ≤ n - 3) (hm1 : 1 ≤ m) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m),
      ((if i.1 = 0 then 3 else if i.1 < n - 3 then 2 else 1 : ℕ) : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) := by
  have hmn : m ≤ n := hm.trans (Nat.sub_le n 3)
  set S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
  have h0mem : (⟨0, by omega⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩
  rw [← Finset.add_sum_erase S _ h0mem]
  have h0val : ((if (⟨0, by omega⟩ : Fin n).1 = 0 then 3
      else if (⟨0, by omega⟩ : Fin n).1 < n - 3 then 2 else 1 : ℕ) : ℝ) = 3 := by simp
  have hrest : ∑ i ∈ S.erase ⟨0, by omega⟩,
      ((if i.1 = 0 then 3 else if i.1 < n - 3 then 2 else 1 : ℕ) : ℝ) =
      ((2 * (m - 1) : ℕ) : ℝ) := by
    have hc : ∑ i ∈ S.erase ⟨0, by omega⟩,
        ((if i.1 = 0 then 3 else if i.1 < n - 3 then 2 else 1 : ℕ) : ℝ) =
        ∑ _i ∈ S.erase ⟨0, by omega⟩, (2 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
      have him := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      simp [Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi), (by omega : i.1 < n - 3)]
    have hcard : (S.erase ⟨0, by omega⟩).card = m - 1 := by
      rw [Finset.card_erase_of_mem h0mem, card_filter_fin_lt_threeLeaf hmn]
    rw [hc, Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = 3 + ((2 * (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 + 2 * (m - 1) = 2 * m + 1).symm
  linarith

/-- For trees `T, G` on the same finite vertex type `W` with `leafCount T = 3` and
`3 < leafCount G`, the degree sequence of `G` strictly majorizes that of `T`. -/
lemma majorizedBy_three_leaves_of_three_lt_leafCount
    {W : Type*} [Fintype W] (T G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3) (hG : G.IsTree) (hlt : 3 < leafCount G) :
    TauCeti.MajorizedBy (paddedDegreeTuple T (Fintype.card W) le_rfl)
      (paddedDegreeTuple G (Fintype.card W) le_rfl) ∧
    TauCeti.decSort (paddedDegreeTuple T (Fintype.card W) le_rfl) ≠
      TauCeti.decSort (paddedDegreeTuple G (Fintype.card W) le_rfl) := by
  have hn4 : 4 ≤ Fintype.card W := four_le_card_of_isTree_of_leafCount_eq_three T hT hT3
  have : NeZero (Fintype.card W) := ⟨by omega⟩
  set ℓ := leafCount G
  have hℓ_le : ℓ ≤ Fintype.card W := by
    rw [show ℓ = leafCount G from rfl, leafCount_def]
    exact (Finset.card_filter_le (Finset.univ : Finset W) (fun v ↦ G.degree v = 1)).trans
      (by rw [Finset.card_univ])
  obtain ⟨hleaf_G, hnleaf_G⟩ := isTreeSortedDeg_leaf_split G hG (by omega)
  have hsum_G := sum_isTreeSortedDeg G hG
  have hℓ_lt : ℓ < Fintype.card W := by
    by_contra hge
    have hall1 : ∀ i : Fin (Fintype.card W), isTreeSortedDeg G i = 1 :=
      fun i ↦ hleaf_G i (by omega)
    have hsum_n : ∑ i : Fin (Fintype.card W), isTreeSortedDeg G i = Fintype.card W := by
      simp [hall1]
    omega
  have hG0_ge3 : 3 ≤ isTreeSortedDeg G ⟨0, by omega⟩ := by
    by_contra hlt3
    have hG0_le2 : isTreeSortedDeg G ⟨0, by omega⟩ ≤ 2 := by omega
    have hle_sum : ∑ i : Fin (Fintype.card W), isTreeSortedDeg G i ≤
        ∑ i : Fin (Fintype.card W), if i.1 < Fintype.card W - ℓ then 2 else 1 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hi
        · exact (isTreeSortedDeg_antitone G (Fin.zero_le i)).trans hG0_le2
        · rw [hleaf_G i (by omega)]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card W) ↦ i.1 < Fintype.card W - ℓ)
      (fun i : Fin (Fintype.card W) ↦ if i.1 < Fintype.card W - ℓ then 2 else 1)).symm
    have h1 : ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card W) ↦ i.1 < Fintype.card W - ℓ),
        (if i.1 < Fintype.card W - ℓ then 2 else 1) = 2 * (Fintype.card W - ℓ) := by
      have hc : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card W) ↦ i.1 < Fintype.card W - ℓ),
          (if i.1 < Fintype.card W - ℓ then 2 else 1) = ∑ _i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card W) ↦ i.1 < Fintype.card W - ℓ), 2 :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
      rw [hc, Finset.sum_const, card_filter_fin_lt_threeLeaf (Nat.sub_le _ ℓ),
        smul_eq_mul, mul_comm]
    have h2 : ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card W) ↦ ¬ i.1 < Fintype.card W - ℓ),
        (if i.1 < Fintype.card W - ℓ then 2 else 1) = ℓ := by
      have hc : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card W) ↦ ¬ i.1 < Fintype.card W - ℓ),
          (if i.1 < Fintype.card W - ℓ then 2 else 1) = ∑ _i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card W) ↦ ¬ i.1 < Fintype.card W - ℓ), 1 :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
      rw [hc, Finset.sum_const, card_filter_fin_ge_threeLeaf (Nat.sub_le _ ℓ),
        Nat.sub_sub_self hℓ_le, smul_eq_mul, mul_one]
    rw [h1, h2] at hsplit; rw [hsum_G, hsplit] at hle_sum
    have hmul : 2 * (Fintype.card W - 1) = 2 * (Fintype.card W - ℓ) + ℓ + ℓ - 2 := by omega
    rw [hmul] at hle_sum; omega
  have hx_dec : ∀ i : Fin (Fintype.card W),
      TauCeti.decSort (paddedDegreeTuple T (Fintype.card W) le_rfl) i =
      ((if i.1 = 0 then 3 else if i.1 < Fintype.card W - 3 then 2 else 1 : ℕ) : ℝ) := fun i ↦ by
    rw [decSort_paddedDegreeTuple_eq_nat, isTreeSortedDeg_of_leafCount_eq_three T hT hT3]
  have hsum_x := sum_paddedDegreeTuple_isTree T hT le_rfl
  have hsum_y := sum_paddedDegreeTuple_isTree G hG le_rfl
  have hmaj : TauCeti.MajorizedBy (paddedDegreeTuple T (Fintype.card W) le_rfl)
      (paddedDegreeTuple G (Fintype.card W) le_rfl) := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_x.trans hsum_y.symm⟩
    rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k]
    set m := min k (Fintype.card W)
    have hm_le : m ≤ Fintype.card W := min_le_right k (Fintype.card W)
    rcases Nat.eq_zero_or_pos m with hm_eq | hm_pos
    · simp [hm_eq]
    · rcases le_or_gt m (Fintype.card W - ℓ) with hm_le_nl | hm_gt_nl
      · have hy_head_ge : ((2 * m + 1 : ℕ) : ℝ) ≤ TauCeti.prefixSum m
            (TauCeti.decSort (paddedDegreeTuple G (Fintype.card W) le_rfl)) := by
          rw [TauCeti.prefixSum_def]
          set S : Finset (Fin (Fintype.card W)) :=
            Finset.univ.filter fun i : Fin (Fintype.card W) ↦ i.1 < m
          have h0mem : (⟨0, by omega⟩ : Fin (Fintype.card W)) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_pos⟩
          rw [← Finset.add_sum_erase S _ h0mem, decSort_paddedDegreeTuple_eq_nat]
          have h0_ge3 : (3 : ℝ) ≤ (isTreeSortedDeg G ⟨0, by omega⟩ : ℝ) := by
            exact_mod_cast hG0_ge3
          have hrest_ge : ((2 * (m - 1) : ℕ) : ℝ) ≤ ∑ i ∈ S.erase ⟨0, by omega⟩,
              TauCeti.decSort (paddedDegreeTuple G (Fintype.card W) le_rfl) i := by
            have h1 := Finset.card_nsmul_le_sum (S.erase ⟨0, by omega⟩)
              (TauCeti.decSort (paddedDegreeTuple G (Fintype.card W) le_rfl)) (2 : ℝ)
              fun i hi ↦ by
                have him := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
                rw [decSort_paddedDegreeTuple_eq_nat]; exact_mod_cast hnleaf_G i (by omega)
            rw [Finset.card_erase_of_mem h0mem, card_filter_fin_lt_threeLeaf hm_le, nsmul_eq_mul,
              mul_comm] at h1; push_cast; exact h1
          have hcast : ((2 * m + 1 : ℕ) : ℝ) = 3 + ((2 * (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 + 2 * (m - 1) = 2 * m + 1).symm
          linarith
        have hx_head_eq : TauCeti.prefixSum m
            (TauCeti.decSort (paddedDegreeTuple T (Fintype.card W) le_rfl)) =
            ((2 * m + 1 : ℕ) : ℝ) := by
          rw [TauCeti.prefixSum_def]; simp_rw [hx_dec]
          exact sum_filter_lt_threeLeaf_aux (by omega) hm_pos
        exact hx_head_eq.le.trans hy_head_ge
      · rw [prefixSum_decSort_eq_sub_threeLeaf, prefixSum_decSort_eq_sub_threeLeaf, hsum_x, hsum_y]
        have hB_eq := sum_decSort_const_tail G hm_le fun i hi ↦ hleaf_G i (by omega)
        have hB_ge : ((Fintype.card W - m : ℕ) : ℝ) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card W) ↦ ¬ i.1 < m),
              TauCeti.decSort (paddedDegreeTuple T (Fintype.card W) le_rfl) i := by
          have h1 := Finset.card_nsmul_le_sum
            (Finset.univ.filter fun i : Fin (Fintype.card W) ↦ ¬ i.1 < m)
            (TauCeti.decSort (paddedDegreeTuple T (Fintype.card W) le_rfl)) (1 : ℝ) fun i _ ↦ by
              rw [hx_dec i]; split_ifs <;> norm_num
          rw [card_filter_fin_ge_threeLeaf hm_le, nsmul_eq_mul, mul_one] at h1; exact h1
        linarith
  have hne_sort : TauCeti.decSort (paddedDegreeTuple T (Fintype.card W) le_rfl) ≠
      TauCeti.decSort (paddedDegreeTuple G (Fintype.card W) le_rfl) := by
    intro heq
    let j : Fin (Fintype.card W) := ⟨Fintype.card W - ℓ, by omega⟩
    have hj := congr_fun heq j
    rw [hx_dec j, decSort_paddedDegreeTuple_eq_nat, hleaf_G j (by dsimp [j]; omega)] at hj
    dsimp [j] at hj; split_ifs at hj <;> norm_num at hj; omega
  exact ⟨hmaj, hne_sort⟩

private lemma exists_iso_threeLeaf_on_of_card_eq
    {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3) (hcard : Fintype.card V = Fintype.card W) :
    ∃ (T' : SimpleGraph W) (_ : DecidableRel T'.Adj),
      Nonempty (T ≃g T') ∧ T'.IsTree ∧ leafCount T' = 3 := by
  classical
  let e : V ≃ W := Fintype.equivOfCardEq hcard
  let T' : SimpleGraph W := SimpleGraph.comap e.symm T
  let iso : T ≃g T' := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [T'] }
  have hT' : T'.IsTree := iso.isTree_iff.mp hT
  have hT'3 : leafCount T' = 3 := by
    rw [← hT3, leafCount_def, leafCount_def]
    refine Finset.card_bij (fun (w : W) _ ↦ e.symm w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply v⟩)
    · have hw1 := (Finset.mem_filter.mp hw).2
      have hdeg := iso.degree_eq (e.symm w)
      change T'.degree (e (e.symm w)) = T.degree (e.symm w) at hdeg
      rw [e.apply_symm_apply] at hdeg; exact hdeg.symm.trans hw1
    · have hv1 := (Finset.mem_filter.mp hv).2
      have hdeg := iso.degree_eq v
      change T'.degree (e v) = T.degree v at hdeg
      exact hdeg.trans hv1
  exact ⟨T', inferInstance, ⟨iso⟩, hT', hT'3⟩

/-- Any tree `T` with `3` leaves has strictly smaller `generalDegreeSum g` than any tree `G` of
the same order having more than `3` leaves, for any `g : ℝ → ℝ` strictly convex on `[0, ∞)`. -/
theorem generalDegreeSum_three_leaves_lt_of_three_lt_leafCount
    {V W : Type*} [Fintype V] [Fintype W] {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ (Set.Ici 0) g)
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3)
    (hG : G.IsTree) (hcard : Fintype.card V = Fintype.card W)
    (hlt : 3 < leafCount G) :
    generalDegreeSum g T < generalDegreeSum g G := by
  obtain ⟨T', _, ⟨iso⟩, hT', hT'3⟩ := exists_iso_threeLeaf_on_of_card_eq T hT hT3 hcard
  obtain ⟨hmaj, hne⟩ := majorizedBy_three_leaves_of_three_lt_leafCount T' G hT' hT'3 hG hlt
  rw [generalDegreeSum_congr_iso g iso]
  have hkar := hmaj.sum_comp_lt_of_strictConvexOn hg
    (paddedDegreeTuple_nonneg G (Fintype.card W) le_rfl) hne
  rwa [sum_comp_paddedDegreeTuple_card, sum_comp_paddedDegreeTuple_card] at hkar

/-- Any tree `T` with `3` leaves has strictly smaller `degreeEntropySum` than any tree `G` of the
same order having more than `3` leaves. -/
theorem degreeEntropySum_three_leaves_lt_of_three_lt_leafCount
    {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3)
    (hG : G.IsTree) (hcard : Fintype.card V = Fintype.card W)
    (hlt : 3 < leafCount G) :
    degreeEntropySum T < degreeEntropySum G :=
  generalDegreeSum_three_leaves_lt_of_three_lt_leafCount strictConvexOn_entropyTerm
    T G hT hT3 hG hcard hlt

/-- Any tree `T` with `3` leaves attains the minimum `generalDegreeSum g` among all trees `G` of
the same order not isomorphic to `pathGraph`, for any `g : ℝ → ℝ` convex on `[0, ∞)`. -/
theorem generalDegreeSum_three_leaves_le_of_isEmpty_iso_pathGraph
    {V W : Type*} [Fintype V] [Fintype W] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici 0) g)
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3)
    (hG : G.IsTree) (hcard : Fintype.card V = Fintype.card W)
    (hnot : IsEmpty (G ≃g pathGraph (Fintype.card W))) :
    generalDegreeSum g T ≤ generalDegreeSum g G := by
  have h3le := three_le_leafCount_of_isTree_of_isEmpty_iso_pathGraph G hG hnot
  rcases eq_or_lt_of_le h3le with h3 | hlt
  · rw [generalDegreeSum_of_isTree_of_leafCount_eq_three g T hT hT3,
      generalDegreeSum_of_isTree_of_leafCount_eq_three g G hG h3.symm, hcard]
  · obtain ⟨T', _, ⟨iso⟩, hT', hT'3⟩ := exists_iso_threeLeaf_on_of_card_eq T hT hT3 hcard
    obtain ⟨hmaj, _⟩ := majorizedBy_three_leaves_of_three_lt_leafCount T' G hT' hT'3 hG hlt
    rw [generalDegreeSum_congr_iso g iso]
    have hkar := hmaj.sum_comp_le_of_convexOn hg
      (paddedDegreeTuple_nonneg G (Fintype.card W) le_rfl)
    rwa [sum_comp_paddedDegreeTuple_card, sum_comp_paddedDegreeTuple_card] at hkar

/-- Any tree `T` with `3` leaves attains the minimum `degreeEntropySum` among all trees `G` of the
same order not isomorphic to `pathGraph`. -/
theorem degreeEntropySum_three_leaves_le_of_isEmpty_iso_pathGraph
    {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3)
    (hG : G.IsTree) (hcard : Fintype.card V = Fintype.card W)
    (hnot : IsEmpty (G ≃g pathGraph (Fintype.card W))) :
    degreeEntropySum T ≤ degreeEntropySum G :=
  generalDegreeSum_three_leaves_le_of_isEmpty_iso_pathGraph convexOn_entropyTerm
    T G hT hT3 hG hcard hnot

/-- Any tree `T` with `3` leaves attains the maximum `degreeEntropy` among all trees `G` of the
same order not isomorphic to `pathGraph`. -/
theorem degreeEntropy_le_three_leaves_of_isEmpty_iso_pathGraph
    {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hT3 : leafCount T = 3)
    (hG : G.IsTree) (hcard : Fintype.card V = Fintype.card W)
    (hnot : IsEmpty (G ≃g pathGraph (Fintype.card W))) :
    degreeEntropy G ≤ degreeEntropy T := by
  have hn4 := four_le_card_of_isTree_of_leafCount_eq_three T hT hT3
  have hT_edges : #T.edgeFinset = Fintype.card W - 1 := by
    have h1 := Nat.eq_sub_of_add_eq hT.card_edgeFinset
    omega
  exact (degreeEntropy_le_iff_degreeEntropySum_le
    (Nat.eq_sub_of_add_eq hG.card_edgeFinset) hT_edges (by omega)).mpr
    (degreeEntropySum_three_leaves_le_of_isEmpty_iso_pathGraph T G hT hT3 hG hcard hnot)

/-- Explicit `3`-leaf tree on `Fin n` (for `n ≥ 4`): a path `1 - 2 - ⋯ - (n - 1)` together with
vertex `0` joined to vertex `2`. -/
def threeLeafTree (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
    (1 ≤ u.1 ∧ 1 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩

/-- Decidable adjacency instance for `threeLeafTree n`. -/
instance instDecidableRelThreeLeafTreeAdj (n : ℕ) : DecidableRel (threeLeafTree n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
    (1 ≤ u.1 ∧ 1 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))))

/-- Unfolding identity for `threeLeafTree`. -/
theorem threeLeafTree_def (n : ℕ) :
    threeLeafTree n =
      { Adj := fun u v ↦ (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
          (1 ≤ u.1 ∧ 1 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))
        symm := ⟨fun _ _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩ } :=
  rfl

/-- Adjacency characterization for `threeLeafTree n`. -/
@[simp, grind =]
theorem threeLeafTree_adj (n : ℕ) (u v : Fin n) :
    (threeLeafTree n).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
      (1 ≤ u.1 ∧ 1 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) :=
  Iff.rfl

private lemma threeLeafTree_adj_mk (n u v : ℕ) (hu : u < n) (hv : v < n) :
    (threeLeafTree n).Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (1 ≤ u ∧ 1 ≤ v ∧ (u + 1 = v ∨ v + 1 = u)) :=
  Iff.rfl

private lemma threeLeafTree_degree {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (threeLeafTree n).degree v =
      if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = n - 1 then 1 else if v.1 = 2 then 3 else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h1 h2
  · rcases h1 with hv0 | hv1 | hvn
    · have hN : (threeLeafTree n).neighborFinset v = {⟨2, by omega⟩} := by
        ext ⟨u, hu⟩; rw [SimpleGraph.mem_neighborFinset, threeLeafTree_adj_mk,
          Finset.mem_singleton, Fin.mk.injEq]; omega
      rw [hN, Finset.card_singleton]
    · have hN : (threeLeafTree n).neighborFinset v = {⟨2, by omega⟩} := by
        ext ⟨u, hu⟩; rw [SimpleGraph.mem_neighborFinset, threeLeafTree_adj_mk,
          Finset.mem_singleton, Fin.mk.injEq]; omega
      rw [hN, Finset.card_singleton]
    · have hN : (threeLeafTree n).neighborFinset v = {⟨n - 2, by omega⟩} := by
        ext ⟨u, hu⟩; rw [SimpleGraph.mem_neighborFinset, threeLeafTree_adj_mk,
          Finset.mem_singleton, Fin.mk.injEq]; omega
      rw [hN, Finset.card_singleton]
  · have hN : (threeLeafTree n).neighborFinset v =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} := by
      ext ⟨u, hu⟩; rw [SimpleGraph.mem_neighborFinset, threeLeafTree_adj_mk, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, Fin.mk.injEq, Fin.mk.injEq]; omega
    rw [hN, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (fun h ↦ by have := Fin.mk.inj h; omega)]
  · have hN : (threeLeafTree n).neighborFinset v =
        {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
      ext ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      rw [SimpleGraph.mem_neighborFinset, threeLeafTree_adj_mk, Finset.mem_insert,
        Finset.mem_singleton, Fin.mk.injEq, Fin.mk.injEq]
      dsimp at h1 h2 ⊢; omega
    rw [hN, Finset.card_pair (fun h ↦ by have := Fin.mk.inj h; omega)]

private lemma threeLeafTree_reachable_one {n : ℕ} (hn : 4 ≤ n) :
    ∀ k : ℕ, (hk : k < n) → (threeLeafTree n).Reachable ⟨1, by omega⟩ ⟨k, hk⟩ := by
  intro k; induction k with
  | zero =>
    intro hk
    exact (by rw [threeLeafTree_adj_mk]; right; right; omega :
        (threeLeafTree n).Adj ⟨1, by omega⟩ ⟨2, by omega⟩).reachable.trans
      (by rw [threeLeafTree_adj_mk]; right; left; omega :
        (threeLeafTree n).Adj ⟨2, by omega⟩ ⟨0, hk⟩).reachable
  | succ k ih =>
    intro hk
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · exact SimpleGraph.Reachable.rfl
    · exact (ih (by omega)).trans (by rw [threeLeafTree_adj_mk]; right; right; omega :
        (threeLeafTree n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩).reachable

/-- For every `n ≥ 4`, there exists a tree on `Fin n` with `3` leaves. -/
theorem exists_isTree_leafCount_eq_three (n : ℕ) (hn : 4 ≤ n) :
    ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj, T.IsTree ∧ leafCount T = 3 := by
  refine ⟨threeLeafTree n, instDecidableRelThreeLeafTreeAdj n, ?_, ?_⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨⟨fun u v ↦ (threeLeafTree_reachable_one hn u.1 u.isLt).symm.trans
      (threeLeafTree_reachable_one hn v.1 v.isLt)⟩, ?_⟩
    have hsum2 := (threeLeafTree n).sum_degrees_eq_twice_card_edges
    have hsum_val : ∑ v : Fin n, (threeLeafTree n).degree v = 2 * (n - 1) := by
      simp_rw [threeLeafTree_degree hn]
      have hsum_eq : ∑ v : Fin n,
          ((if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = n - 1 then 1 else if v.1 = 2 then 3 else 2) +
            (if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = n - 1 then 1 else 0)) =
          ∑ v : Fin n, (2 + if v = ⟨2, by omega⟩ then 1 else 0) :=
        Finset.sum_congr rfl fun v _ ↦ by
          have h2 : v = ⟨2, by omega⟩ ↔ v.1 = 2 := Fin.ext_iff; split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum_eq
      have hL : ∑ v : Fin n, (if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = n - 1 then 1 else 0) = 3 := by
        have hfilt : (Finset.univ.filter fun v : Fin n ↦ v.1 = 0 ∨ v.1 = 1 ∨ v.1 = n - 1) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 1, by omega⟩} := by
          ext ⟨v, hv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.mk.injEq]
        rw [← Finset.sum_filter, hfilt, Finset.sum_const,
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_pair (fun h ↦ by have := Fin.mk.inj h; omega), smul_eq_mul, mul_one]
      omega
    have h2eq : 2 * #(threeLeafTree n).edgeFinset = 2 * (n - 1) := by
      convert hsum2.symm.trans hsum_val
    have hedge : #(threeLeafTree n).edgeFinset = n - 1 := Nat.eq_of_mul_eq_mul_left (by omega) h2eq
    rw [SimpleGraph.edgeFinset_card] at hedge
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  · rw [leafCount_def]
    have hfilt : (Finset.univ.filter fun v : Fin n ↦ (threeLeafTree n).degree v = 1) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, threeLeafTree_degree hn v,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> omega
    rw [hfilt, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (fun h ↦ by have := Fin.mk.inj h; omega)]

end ThreeLeafTrees

end Papers.arxiv_2204_08251
