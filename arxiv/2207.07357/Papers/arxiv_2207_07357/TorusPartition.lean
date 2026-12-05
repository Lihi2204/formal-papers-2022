module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, R. Prabha, Sandi Klavzar,
   "Generalization of edge general position problem", arXiv:2207.07357,
   https://arxiv.org/abs/2207.07357. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2207_07357.Defs
public import Papers.arxiv_2207_07357.PreliminaryBounds

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge Geodesic Partitions and Cycle/Torus General Position Bounds

This module formalizes the cycle and torus metric preliminaries, the exact evaluation of the edge
$(2^t + 1)$-general position number of $C_{2^r}$, and the exact edge
geodesic cover and partition numbers of $C_{2r} \square C_{2r}$ from
Section 3 of `Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`):

1. **Cycle and box-product metric / edge count**: exact diameters and edge counts for
   `cycleGraph n`, `G □ H`, and `torusGraph n m`, plus the `gcover_e`/`gpart_e` evaluation for
   even cycles of order `≥ 4`.
2. **Equidistant cycle spacing**: upper bound on how many equidistant edges at step `q ≥ 2` in
   `cycleGraph (m * q)` can lie on a geodesic of length at most `h * q`.
3. **Cycles (`thm:Cycle-gp_e`)**: `edgeKGeneralPositionNum (cycleGraph (2 ^ r)) (2 ^ t + 1) =
   2 ^ (t + 1)` for all `r ≥ 3` and `2 ^ t ≤ 2 ^ (r - 1) - 2` (including `t = 0`).
4. **Torus geodesic partition (`prop:torus-gpart_e`)**: explicit partition of `torusGraph (2 * r)
   (2 * r)` into `4 * r` diametral geodesics (`r ≥ 2`), giving `gcover_e = gpart_e = 4 * r`.

## Main declarations

* `Papers.arxiv_2207_07357.diam_cycleGraph`
* `Papers.arxiv_2207_07357.card_edgeFinset_cycleGraph`
* `Papers.arxiv_2207_07357.edgeGeodesicPartitionNum_cycleGraph_even`
* `Papers.arxiv_2207_07357.edgeGeodesicCoverNum_cycleGraph_even`
* `Papers.arxiv_2207_07357.dist_boxProd`
* `Papers.arxiv_2207_07357.diam_boxProd`
* `Papers.arxiv_2207_07357.diam_torusGraph`
* `Papers.arxiv_2207_07357.card_edgeFinset_torusGraph`
* `Papers.arxiv_2207_07357.equidistantCycleEdge`
* `Papers.arxiv_2207_07357.equidistantCycleEdgeSet`
* `Papers.arxiv_2207_07357.card_le_of_isGeodesic_equidistantCycleEdgeSet`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_cycleGraph_pow_two`
* `Papers.arxiv_2207_07357.edgeGeodesicPartitionNum_torusGraph_even`
* `Papers.arxiv_2207_07357.edgeGeodesicCoverNum_torusGraph_even`

## Source correspondence

Corresponds to Section 3 (`\label{sec:edge-torus}`, `thm:Cycle-gp_e`, `prop:torus-gpart_e`) of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph

/-! ### 1. Cycle and Box-Product Metric and Edge Counts -/

section CycleAndTorusMetric

/-- For `1 ≤ n`, the diameter of `cycleGraph n` equals `n / 2`. -/
theorem diam_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).diam = n / 2 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hed : (cycleGraph n).ediam = ↑(n / 2) := by
    rw [ediam]
    refine le_antisymm (iSup_le fun i ↦ by rw [eccent_cycleGraph]) ?_
    obtain ⟨i⟩ := hne
    calc
      (↑(n / 2) : ℕ∞) = (cycleGraph n).eccent i := (eccent_cycleGraph i).symm
      _ ≤ ⨆ u, (cycleGraph n).eccent u := le_iSup _ i
  rw [diam, hed, ENat.toNat_natCast]

/-- For `3 ≤ n`, `cycleGraph n` has `n` edges. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph (m + 3))
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := fun v ↦
    cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Shortest-path distance in a box product `G □ H` decomposes additively when both projections
are reachable. -/
theorem dist_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (hG : G.Reachable x.1 y.1) (hH : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  simp only [SimpleGraph.dist, edist_boxProd]
  exact ENat.toNat_add (edist_ne_top_iff_reachable.mpr hG)
    (edist_ne_top_iff_reachable.mpr hH)

/-- In a box product of connected graphs, `(G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2`. -/
theorem dist_boxProd_of_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  dist_boxProd (hG x.1 y.1) (hH x.2 y.2)

/-- For finite connected graphs `G` and `H`, `(G □ H).diam = G.diam + H.diam`. -/
theorem diam_boxProd {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).diam = G.diam + H.diam := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  have hGH : (G □ H).Connected := hG.boxProd hH
  have hedG : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hedH : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hH
  have hedGH : (G □ H).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hGH
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy⟩ := (G □ H).exists_dist_eq_diam
    rw [← hxy, dist_boxProd_of_connected hG hH]
    exact add_le_add (dist_le_diam hedG) (dist_le_diam hedH)
  · obtain ⟨u₁, v₁, huv₁⟩ := G.exists_dist_eq_diam
    obtain ⟨u₂, v₂, huv₂⟩ := H.exists_dist_eq_diam
    rw [← huv₁, ← huv₂, ← dist_boxProd_of_connected hG hH (u₁, u₂) (v₁, v₂)]
    exact dist_le_diam hedGH

/-- For `1 ≤ n` and `1 ≤ m`, `(torusGraph n m).diam = n / 2 + m / 2`. -/
theorem diam_torusGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (torusGraph n m).diam = n / 2 + m / 2 := by
  rw [torusGraph_def, diam_boxProd (connected_cycleGraph hn) (connected_cycleGraph hm),
    diam_cycleGraph hn, diam_cycleGraph hm]

/-- For `3 ≤ n` and `3 ≤ m`, `torusGraph n m` has `2 * n * m` edges. -/
theorem card_edgeFinset_torusGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (torusGraph n m).edgeFinset.card = 2 * n * m := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 3 := ⟨m - 3, by omega⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (torusGraph (a + 3) (b + 3))
  have hdeg : ∀ x : Fin (a + 3) × Fin (b + 3),
      (torusGraph (a + 3) (b + 3)).degree x = 4 := fun x ↦ by
    have hnf : (torusGraph (a + 3) (b + 3)).neighborFinset x =
        (cycleGraph (a + 3) □ cycleGraph (b + 3)).neighborFinset x := by
      ext y; simp [torusGraph_adj]
    rw [← card_neighborFinset_eq_degree, hnf, card_neighborFinset_eq_degree,
      degree_boxProd, cycleGraph_degree_three_le, cycleGraph_degree_three_le]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hsum
  nlinarith

end CycleAndTorusMetric

/-! ### 2. Cycle Step Walks and Edge Geodesic Partition of Even Cycles -/

section CycleWalksAndPartition

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj v (v + 1) := by
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj']
  constructor
  · rintro (h | h)
    · right
      have h1 : u - v = 1 := by
        ext; rw [h]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact (eq_add_of_sub_eq h1).trans (add_comm _ _)
    · left
      have h1 : v - u = 1 := by
        ext; rw [h]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact (eq_add_of_sub_eq h1).trans (add_comm _ _)
  · rintro (h | h)
    · right; rw [h, add_sub_cancel_left]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    · left; rw [h, add_sub_cancel_left]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    a ≠ a + 1 := by
  intro h
  have h1 : (1 : Fin n) = 0 := by simpa using congrArg (· - a) h.symm
  have hv := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private lemma eq_of_sym2_add_one_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a b : Fin n}
    (h : s(a, a + 1) = s(b, b + 1)) : a = b := by
  rcases Sym2.eq_iff.mp h with ⟨hab, _⟩ | ⟨hab1, hab2⟩
  · exact hab
  · have ha2 : a + Fin.ofNat n 2 = a := by
      have h211 : Fin.ofNat n 2 = (1 : Fin n) + 1 := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n),
          Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [h211, ← add_assoc, hab2, ← hab1]
    have h20 : Fin.ofNat n 2 = 0 := by simpa using congrArg (· - a) ha2
    have hval := congrArg Fin.val h20
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hval

private lemma sym2_mem_cycleGraph_edgeSet_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {e : Sym2 (Fin n)} :
    e ∈ (cycleGraph n).edgeSet ↔ ∃ a : Fin n, e = s(a, a + 1) := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, cycleGraph_adj_iff_add_one hn]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩
  · rintro ⟨a, ha⟩
    rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma walk_edges_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).edges = w.edges := by
  subst hu hv; rfl

private lemma fin_add_one_add_ofNat {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (k : ℕ) :
    a + 1 + Fin.ofNat n k = a + Fin.ofNat n (k + 1) := by
  rw [add_assoc]
  congr 1
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_comm 1 k]

private def cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (k : ℕ) → (cycleGraph n).Walk a (a + Fin.ofNat n k)
  | 0 => Walk.nil.copy rfl (by ext; simp)
  | k + 1 =>
    (Walk.cons (cycleGraph_adj_add_one hn a) (cycleStepWalk hn (a + 1) k)).copy rfl
      (fin_add_one_add_ofNat (by omega) a k)

private lemma length_cycleStepWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) (k : ℕ) :
    (cycleStepWalk hn a k).length = k := by
  induction k generalizing a with
  | zero => simp [cycleStepWalk]
  | succ k ih => simp [cycleStepWalk, ih]

private lemma mem_edges_cycleStepWalk_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) (k : ℕ)
    {e : Sym2 (Fin n)} :
    e ∈ (cycleStepWalk hn a k).edges ↔
      ∃ j < k, e = s(a + Fin.ofNat n j, a + Fin.ofNat n j + 1) := by
  induction k generalizing a with
  | zero =>
    simp [cycleStepWalk]
  | succ k ih =>
    unfold cycleStepWalk
    rw [walk_edges_copy, Walk.edges_cons, List.mem_cons, ih (a + 1)]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.succ_pos k, by simp⟩
      · refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rw [fin_add_one_add_ofNat (by omega) a j]
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero =>
        left
        simp
      | succ j =>
        right
        refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
        rw [fin_add_one_add_ofNat (by omega) a j]

private lemma dist_add_half_even {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m) (a : Fin (2 * m)) :
    (cycleGraph (2 * m)).dist a (a + Fin.ofNat (2 * m) m) = m := by
  rw [dist_cycleGraph, cycleDist_def, add_sub_cancel_left]
  have h1 : (Fin.ofNat (2 * m) m).val = m := by
    simp [Nat.mod_eq_of_lt (by omega : m < 2 * m)]
  have hne0 : Fin.ofNat (2 * m) m ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [h1] at hv
    simp at hv
    omega
  have hneg : (-Fin.ofNat (2 * m) m).val = m := by
    rw [Fin.val_neg]
    split_ifs with h0
    · exact absurd h0 hne0
    · rw [h1]; omega
  have hsub : (a - (a + Fin.ofNat (2 * m) m)).val = (-Fin.ofNat (2 * m) m).val := by
    congr 1
    abel
  rw [h1, hsub, hneg, min_self]

private lemma add_half_add_half_even {m : ℕ} [NeZero (m + m)] (a : Fin (m + m))
    (r' : Fin (m + m)) (hr' : r'.val = m) : a + r' + r' = a := by
  rw [add_assoc]
  have h0 : r' + r' = 0 := by
    ext
    simp [Fin.val_add, hr', show m + m = 2 * m by omega]
  rw [h0, add_zero]

/-- For an even cycle `cycleGraph n` with `4 ≤ n`, the edge geodesic partition number is `2`. -/
theorem edgeGeodesicPartitionNum_cycleGraph_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    edgeGeodesicPartitionNum (cycleGraph n) = 2 := by
  obtain ⟨m, rfl⟩ := heven.exists_two_nsmul n
  rw [two_nsmul] at hn ⊢
  have hn' : 3 ≤ m + m := by omega
  have hm : 2 ≤ m := by omega
  have : NeZero (m + m) := ⟨by omega⟩
  let zero : Fin (m + m) := ⟨0, by omega⟩
  let mid : Fin (m + m) := ⟨m, by omega⟩
  have h0mid : zero + Fin.ofNat (m + m) m = mid := by
    ext; simp [zero, mid, Nat.mod_eq_of_lt (by omega : m < m + m)]
  have hmid0 : mid + Fin.ofNat (m + m) m = zero := by
    have hmid_eq : mid = zero + ⟨m, by omega⟩ := by
      ext; simp [zero, mid]
    have hof_eq : Fin.ofNat (m + m) m = ⟨m, by omega⟩ := by
      ext; simp [Nat.mod_eq_of_lt (by omega : m < m + m)]
    rw [hmid_eq, hof_eq]
    exact add_half_add_half_even zero ⟨m, by omega⟩ rfl
  let w₁ : (cycleGraph (m + m)).Walk zero mid := (cycleStepWalk hn' zero m).copy rfl h0mid
  let w₂ : (cycleGraph (m + m)).Walk mid zero := (cycleStepWalk hn' mid m).copy rfl hmid0
  let p₁ : Σ u v : Fin (m + m), (cycleGraph (m + m)).Walk u v := ⟨zero, mid, w₁⟩
  let p₂ : Σ u v : Fin (m + m), (cycleGraph (m + m)).Walk u v := ⟨mid, zero, w₂⟩
  have hdist0mid : (cycleGraph (m + m)).dist zero mid = m := by
    have hmz : (mid - zero).val = m := by simp [mid, zero]
    have hlt : zero < mid := by simp [Fin.lt_def, zero, mid]; omega
    have hzm : (zero - mid).val = m := by
      rw [Fin.coe_sub_iff_lt.mpr hlt]
      simp only [zero, mid]
      omega
    rw [dist_cycleGraph, cycleDist_def, hmz, hzm, min_self]
  have hw₁_geo : w₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, length_cycleStepWalk, hdist0mid]
  have hw₂_geo : w₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, length_cycleStepWalk, SimpleGraph.dist_comm,
      hdist0mid]
  have hpne : p₁ ≠ p₂ := by
    intro heq
    have h1 : zero = mid := congrArg Sigma.fst heq
    have hv : (0 : ℕ) = m := congrArg Fin.val h1
    omega
  let P : Finset (Σ u v : Fin (m + m), (cycleGraph (m + m)).Walk u v) := {p₁, p₂}
  have hP_card : P.card = 2 := Finset.card_pair hpne
  have hpart : IsEdgeGeodesicPartition (cycleGraph (m + m)) (P : Set _) := by
    rw [isEdgeGeodesicPartition_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact hw₁_geo
      · exact hw₂_geo
    · intro e he
      obtain ⟨a, rfl⟩ := (sym2_mem_cycleGraph_edgeSet_iff hn').mp he
      by_cases ha : a.val < m
      · have hw1_mem : s(a, a + 1) ∈ w₁.edges := by
          dsimp only [w₁]
          rw [walk_edges_copy, mem_edges_cycleStepWalk_iff]
          refine ⟨a.val, ha, ?_⟩
          have ha_eq : zero + Fin.ofNat (m + m) a.val = a := by
            ext; simp [zero]
          rw [ha_eq]
        have hw2_nmem : s(a, a + 1) ∉ w₂.edges := by
          dsimp only [w₂]
          rw [walk_edges_copy, mem_edges_cycleStepWalk_iff]
          rintro ⟨j, hj, heq⟩
          have haeq := eq_of_sym2_add_one_eq hn heq
          have hv := congrArg Fin.val haeq
          have hjm : (mid + Fin.ofNat (m + m) j).val = m + j := by
            simp only [mid, Fin.val_add, Fin.val_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : j < m + m), Nat.mod_eq_of_lt (by omega)]
          rw [hjm] at hv
          omega
        refine ⟨p₁, ⟨by simp [P], hw1_mem⟩, ?_⟩
        rintro q ⟨hqP, hqe⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hqP
        rcases hqP with rfl | rfl
        · rfl
        · exact False.elim (hw2_nmem hqe)
      · have hw2_mem : s(a, a + 1) ∈ w₂.edges := by
          dsimp only [w₂]
          rw [walk_edges_copy, mem_edges_cycleStepWalk_iff]
          refine ⟨a.val - m, by omega, ?_⟩
          have ha_eq : mid + Fin.ofNat (m + m) (a.val - m) = a := by
            ext
            simp only [mid, Fin.val_add, Fin.val_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : a.val - m < m + m), Nat.mod_eq_of_lt (by omega)]
            omega
          rw [ha_eq]
        have hw1_nmem : s(a, a + 1) ∉ w₁.edges := by
          dsimp only [w₁]
          rw [walk_edges_copy, mem_edges_cycleStepWalk_iff]
          rintro ⟨j, hj, heq⟩
          have haeq := eq_of_sym2_add_one_eq hn heq
          have hv := congrArg Fin.val haeq
          have hj0 : (zero + Fin.ofNat (m + m) j).val = j := by
            simp only [zero, Fin.val_add, Fin.val_ofNat, zero_add]
            rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hj0] at hv
          omega
        refine ⟨p₂, ⟨by simp [P], hw2_mem⟩, ?_⟩
        rintro q ⟨hqP, hqe⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hqP
        rcases hqP with rfl | rfl
        · exact False.elim (hw1_nmem hqe)
        · rfl
  have hle : edgeGeodesicPartitionNum (cycleGraph (m + m)) ≤ 2 :=
    hP_card ▸ edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition hpart
  have hlb_mul := card_edgeFinset_le_diam_mul_edgeGeodesicCoverNum
    (connected_cycleGraph (n := m + m) (by omega))
  rw [card_edgeFinset_cycleGraph hn', diam_cycleGraph (by omega)] at hlb_mul
  have hdiv : (m + m) / 2 = m := by omega
  have hge_mul : m * 2 ≤ m * edgeGeodesicCoverNum (cycleGraph (m + m)) := by
    rw [hdiv] at hlb_mul
    omega
  have hcov_ge : 2 ≤ edgeGeodesicCoverNum (cycleGraph (m + m)) :=
    Nat.le_of_mul_le_mul_left hge_mul (by omega)
  have hpart_ge : 2 ≤ edgeGeodesicPartitionNum (cycleGraph (m + m)) :=
    hcov_ge.trans (edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum _)
  omega

/-- For an even cycle `cycleGraph n` with `4 ≤ n`, the edge geodesic cover number is `2`. -/
theorem edgeGeodesicCoverNum_cycleGraph_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    edgeGeodesicCoverNum (cycleGraph n) = 2 := by
  have hpart := edgeGeodesicPartitionNum_cycleGraph_even heven hn
  have hle : edgeGeodesicCoverNum (cycleGraph n) ≤ 2 :=
    hpart ▸ edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum _
  obtain ⟨m, rfl⟩ := heven.exists_two_nsmul n
  rw [two_nsmul] at hn hle ⊢
  have hlb := card_edgeFinset_le_diam_mul_edgeGeodesicCoverNum
    (connected_cycleGraph (n := m + m) (by omega))
  rw [card_edgeFinset_cycleGraph (by omega), diam_cycleGraph (by omega)] at hlb
  have hdiv : (m + m) / 2 = m := by omega
  have hge_mul : m * 2 ≤ m * edgeGeodesicCoverNum (cycleGraph (m + m)) := by
    rw [hdiv] at hlb
    omega
  have hge : 2 ≤ edgeGeodesicCoverNum (cycleGraph (m + m)) :=
    Nat.le_of_mul_le_mul_left hge_mul (by omega)
  omega

end CycleWalksAndPartition

/-! ### 3. Equidistant Cycle Spacing and `thm:Cycle-gp_e` -/

section EquidistantCycle

/-- The `i`-th edge `s(i * q, i * q + 1)` in an equidistant family of `m` edges on `cycleGraph n`
where `m * q = n` and `2 ≤ q`. -/
def equidistantCycleEdge {n m q : ℕ} (hq : 2 ≤ q) (hmq : m * q = n) (i : Fin m) :
    Sym2 (Fin n) :=
  s(⟨i.val * q, by
      have hi := i.isLt
      nlinarith⟩,
    ⟨i.val * q + 1, by
      have hi := i.isLt
      nlinarith⟩)

/-- The `Finset` of all `m` equidistant edges at step `q` in `cycleGraph n` (`m * q = n`). -/
def equidistantCycleEdgeSet {n m q : ℕ} (hq : 2 ≤ q) (hmq : m * q = n) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.image (equidistantCycleEdge hq hmq)

theorem equidistantCycleEdge_injective {n m q : ℕ} (hq : 2 ≤ q) (hmq : m * q = n) :
    Function.Injective (equidistantCycleEdge hq hmq) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hv := congrArg Fin.val h1
    dsimp only at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hv)
  · have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    dsimp only at hv1 hv2
    omega

theorem card_equidistantCycleEdgeSet {n m q : ℕ} (hq : 2 ≤ q) (hmq : m * q = n) :
    (equidistantCycleEdgeSet hq hmq).card = m := by
  rw [equidistantCycleEdgeSet,
    Finset.card_image_of_injective _ (equidistantCycleEdge_injective hq hmq), Finset.card_fin]

theorem equidistantCycleEdgeSet_subset_edgeSet {n m q : ℕ} (hq : 2 ≤ q) (hmq : m * q = n) :
    (equidistantCycleEdgeSet hq hmq : Set (Sym2 (Fin n))) ⊆ (cycleGraph n).edgeSet := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  rw [equidistantCycleEdge, mem_edgeSet, cycleGraph_adj']
  right
  have hi := i.isLt
  have hlt : i.val * q + 1 < n := by nlinarith
  have hsub : (⟨i.val * q + 1, hlt⟩ - ⟨i.val * q, by omega⟩ : Fin n).val = 1 := by
    rw [Fin.sub_val_of_le (by simp [Fin.le_def])]
    simp
  exact hsub

private lemma equidistantCycleEdge_endpoint_dist_ge {n m q : ℕ} (hq : 2 ≤ q) (hmq : m * q = n)
    {i j : Fin m} (hij : i ≠ j) {u v : Fin n}
    (hu : u ∈ equidistantCycleEdge hq hmq i) (hv : v ∈ equidistantCycleEdge hq hmq j) :
    q - 1 ≤ (cycleGraph n).dist u v := by
  have helper : ∀ {a b : Fin m}, a.val < b.val →
      ∀ {x y : Fin n}, x ∈ equidistantCycleEdge hq hmq a → y ∈ equidistantCycleEdge hq hmq b →
        q - 1 ≤ (cycleGraph n).dist x y := by
    intro a b hab x y hx hy
    have ha := a.isLt
    have hb := b.isLt
    have hx_range : a.val * q ≤ x.val ∧ x.val ≤ a.val * q + 1 := by
      simp only [equidistantCycleEdge, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> simp
    have hy_range : b.val * q ≤ y.val ∧ y.val ≤ b.val * q + 1 := by
      simp only [equidistantCycleEdge, Sym2.mem_iff] at hy
      rcases hy with rfl | rfl <;> simp
    have hmul_ab : a.val * q + q ≤ b.val * q := by
      calc
        a.val * q + q = (a.val + 1) * q := by ring
        _ ≤ b.val * q := Nat.mul_le_mul_right q hab
    have hmul_bm : b.val * q + q ≤ n := by
      calc
        b.val * q + q = (b.val + 1) * q := by ring
        _ ≤ m * q := Nat.mul_le_mul_right q hb
        _ = n := hmq
    have hxy_lt : x < y := by
      rw [Fin.lt_def]
      omega
    have hdiff1 : (y - x).val = y.val - x.val := Fin.sub_val_of_le hxy_lt.le
    have hdiff2 : (x - y).val = n + x.val - y.val := Fin.coe_sub_iff_lt.mpr hxy_lt
    have h1 : q - 1 ≤ y.val - x.val := by omega
    have h2 : q - 1 ≤ n + x.val - y.val := by omega
    rw [dist_cycleGraph, cycleDist_def, hdiff1, hdiff2]
    exact le_min h1 h2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact helper h hu hv
  · rw [SimpleGraph.dist_comm]
    exact helper h hv hu

/-- Any geodesic `p` of length at most `h * q` in `cycleGraph n` (`m * q = n`, `2 ≤ q`) contains at
most `h` edges from `equidistantCycleEdgeSet hq hmq`. -/
theorem card_le_of_isGeodesic_equidistantCycleEdgeSet {n m q h : ℕ} (hq : 2 ≤ q)
    (hmq : m * q = n) {u v : Fin n} {p : (cycleGraph n).Walk u v} (hp : p.IsGeodesic)
    (hlen : p.length ≤ h * q) {T : Finset (Sym2 (Fin n))}
    (hT : T ⊆ equidistantCycleEdgeSet hq hmq) (hTp : ∀ e ∈ T, e ∈ p.edges) :
    T.card ≤ h := by
  classical
  by_cases hT0 : T.card = 0
  · omega
  have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT0
  have hnodup : p.edges.Nodup := hp.isPath.isTrail.edges_nodup
  let K : Finset ℕ := (Finset.range p.length).filter
    (fun k ↦ s(p.getVert k, p.getVert (k + 1)) ∈ T)
  have hmap_mem : ∀ e ∈ T, ∃! k, k ∈ K ∧ s(p.getVert k, p.getVert (k + 1)) = e := by
    intro e heT
    obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp (hTp e heT)
    have hk_p : k < p.length := by simpa [Walk.length_edges] using hk_len
    rw [p.getElem_edges hk_len] at hk_eq
    refine ⟨k, ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_p, hk_eq.symm ▸ heT⟩,
      hk_eq⟩, ?_⟩
    rintro k' ⟨hk'K, hk'eq⟩
    have hk'_p : k' < p.length := Finset.mem_range.mp (Finset.mem_filter.mp hk'K).1
    have hk'_len : k' < p.edges.length := by simpa [Walk.length_edges] using hk'_p
    have heq_get : p.edges[k'] = p.edges[k] := by
      rw [p.getElem_edges hk'_len, p.getElem_edges hk_len, hk'eq, hk_eq]
    exact hnodup.getElem_inj_iff.mp heq_get
  have hK_card : K.card = T.card := by
    refine Finset.card_bij (fun k _ ↦ s(p.getVert k, p.getVert (k + 1))) ?_ ?_ ?_
    · intro k hk
      exact (Finset.mem_filter.mp hk).2
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ < p.edges.length := by
        simpa [Walk.length_edges] using Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
      have h2 : k₂ < p.edges.length := by
        simpa [Walk.length_edges] using Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
      have heq' : p.edges[k₁] = p.edges[k₂] := by
        rw [p.getElem_edges h1, p.getElem_edges h2, heq]
      exact hnodup.getElem_inj_iff.mp heq'
    · intro e heT
      obtain ⟨k, ⟨hkK, hkeq⟩, -⟩ := hmap_mem e heT
      exact ⟨k, hkK, hkeq⟩
  let ord := K.orderEmbOfFin hK_card
  have hstep : ∀ a : Fin T.card, ∀ hlt : a.val + 1 < T.card,
      ord a + q ≤ ord ⟨a.val + 1, hlt⟩ := by
    intro a hlt
    have hk1_mem : ord a ∈ K := K.orderEmbOfFin_mem hK_card a
    have hk2_mem : ord ⟨a.val + 1, hlt⟩ ∈ K := K.orderEmbOfFin_mem hK_card ⟨a.val + 1, hlt⟩
    have hk1_lt : ord a < p.length := Finset.mem_range.mp (Finset.mem_filter.mp hk1_mem).1
    have hk2_lt : ord ⟨a.val + 1, hlt⟩ < p.length :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk2_mem).1
    have hk1_lt_k2 : ord a < ord ⟨a.val + 1, hlt⟩ :=
      ord.strictMono (by exact Nat.lt_succ_self a.val)
    let e₁ := s(p.getVert (ord a), p.getVert (ord a + 1))
    let e₂ := s(p.getVert (ord ⟨a.val + 1, hlt⟩), p.getVert (ord ⟨a.val + 1, hlt⟩ + 1))
    have he₁_T : e₁ ∈ T := (Finset.mem_filter.mp hk1_mem).2
    have he₂_T : e₂ ∈ T := (Finset.mem_filter.mp hk2_mem).2
    have he_ne : e₁ ≠ e₂ := by
      intro heq
      have h1 : ord a < p.edges.length := by simpa [Walk.length_edges] using hk1_lt
      have h2 : ord ⟨a.val + 1, hlt⟩ < p.edges.length := by
        simpa [Walk.length_edges] using hk2_lt
      have heq' : p.edges[ord a] = p.edges[ord ⟨a.val + 1, hlt⟩] := by
        rw [p.getElem_edges h1, p.getElem_edges h2]; exact heq
      have hind := hnodup.getElem_inj_iff.mp heq'
      omega
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hT he₁_T)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hT he₂_T)
    have hij : i ≠ j := by
      intro h
      subst h
      exact he_ne (hi.symm.trans hj)
    have hu : p.getVert (ord a + 1) ∈ equidistantCycleEdge hq hmq i := by
      rw [hi]; simp [e₁]
    have hv : p.getVert (ord ⟨a.val + 1, hlt⟩) ∈ equidistantCycleEdge hq hmq j := by
      rw [hj]; simp [e₂]
    have hdist_ge := equidistantCycleEdge_endpoint_dist_ge hq hmq hij hu hv
    have hdist_eq := hp.dist_getVert (i := ord a + 1) (j := ord ⟨a.val + 1, hlt⟩)
      (by omega) (by omega)
    omega
  have hlower : ∀ t : ℕ, (ht : t < T.card) → t * q ≤ ord ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ht' : t < T.card := by omega
      have hprev := ih ht'
      have hs := hstep ⟨t, ht'⟩ ht
      calc
        (t + 1) * q = t * q + q := by ring
        _ ≤ ord ⟨t, ht'⟩ + q := Nat.add_le_add_right hprev q
        _ ≤ ord ⟨t + 1, ht⟩ := hs
  have hlast_lt : ord ⟨T.card - 1, by omega⟩ < p.length :=
    Finset.mem_range.mp (Finset.mem_filter.mp
      (K.orderEmbOfFin_mem hK_card ⟨T.card - 1, by omega⟩)).1
  have hbound := hlower (T.card - 1) (by omega)
  have hmul : (T.card - 1) * q < h * q := by omega
  have hsub_lt : T.card - 1 < h := Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- If `n / 2 ≤ h * q` (`1 ≤ n`, `m * q = n`, `2 ≤ q`), then `equidistantCycleEdgeSet hq hmq` is
an edge `(h + 1)`-general position set of `cycleGraph n`. -/
theorem isEdgeKGeneralPositionSet_equidistantCycleEdgeSet {n m q h : ℕ} (hn : 1 ≤ n)
    (hq : 2 ≤ q) (hmq : m * q = n) (hdiam : n / 2 ≤ h * q) :
    IsEdgeKGeneralPositionSet (cycleGraph n) (h + 1)
      (equidistantCycleEdgeSet hq hmq : Set (Sym2 (Fin n))) := by
  rw [isEdgeKGeneralPositionSet_iff]
  refine ⟨equidistantCycleEdgeSet_subset_edgeSet hq hmq, fun u v p hp T hT hTp ↦ ?_⟩
  have hconn : (cycleGraph n).Connected := connected_cycleGraph hn
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hed : (cycleGraph n).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hlen : p.length ≤ h * q := by
    calc
      p.length = (cycleGraph n).dist u v := hp
      _ ≤ (cycleGraph n).diam := dist_le_diam hed
      _ = n / 2 := diam_cycleGraph hn
      _ ≤ h * q := hdiam
  have hcard := card_le_of_isGeodesic_equidistantCycleEdgeSet hq hmq hp hlen
    (fun e he ↦ Finset.mem_coe.mp (hT he)) hTp
  omega

/-- **Theorem (`thm:Cycle-gp_e`)**: For all `r ≥ 3` and `t : ℕ` with `2 ^ t ≤ 2 ^ (r - 1) - 2`
(including `t = 0`), `(2 ^ t + 1)\text{-}\mathrm{gp}_e(C_{2^r}) = 2 ^ (t + 1)`. -/
theorem edgeKGeneralPositionNum_cycleGraph_pow_two {r t : ℕ} (hr : 3 ≤ r)
    (ht : 2 ^ t ≤ 2 ^ (r - 1) - 2) :
    edgeKGeneralPositionNum (cycleGraph (2 ^ r)) (2 ^ t + 1) = 2 ^ (t + 1) := by
  have hpow4 : 4 ≤ 2 ^ (r - 1) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht_lt : 2 ^ t < 2 ^ (r - 1) := by omega
  have ht_exp : t < r - 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht_lt
  have htr : t + 2 ≤ r := by omega
  have heven : Even (2 ^ r) := by
    refine ⟨2 ^ (r - 1), ?_⟩
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  have hn4 : 4 ≤ 2 ^ r := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hup : edgeKGeneralPositionNum (cycleGraph (2 ^ r)) (2 ^ t + 1) ≤ 2 ^ (t + 1) := by
    calc
      edgeKGeneralPositionNum (cycleGraph (2 ^ r)) (2 ^ t + 1)
          ≤ ((2 ^ t + 1) - 1) * edgeGeodesicCoverNum (cycleGraph (2 ^ r)) :=
        edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum _ _
      _ = 2 ^ t * 2 := by rw [edgeGeodesicCoverNum_cycleGraph_even heven hn4]; simp
      _ = 2 ^ (t + 1) := by rw [pow_succ]
  have hq : 2 ≤ 2 ^ (r - t - 1) := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (r - t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmq : 2 ^ (t + 1) * 2 ^ (r - t - 1) = 2 ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hdiam : (2 ^ r) / 2 ≤ 2 ^ t * 2 ^ (r - t - 1) := by
    have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 2 ^ t * 2 ^ (r - t - 1) = 2 ^ (r - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2]
    omega
  have hS := isEdgeKGeneralPositionSet_equidistantCycleEdgeSet (n := 2 ^ r) (by omega) hq hmq hdiam
  have hlb : 2 ^ (t + 1) ≤ edgeKGeneralPositionNum (cycleGraph (2 ^ r)) (2 ^ t + 1) := by
    simpa [card_equidistantCycleEdgeSet hq hmq] using hS.card_le_edgeKGeneralPositionNum
  exact le_antisymm hup hlb

end EquidistantCycle

/-! ### 4. Edge Geodesic Partition of `torusGraph (2 * r) (2 * r)` (`prop:torus-gpart_e`) -/

section TorusPartition

private lemma torusGraph_edge_cases {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {e : Sym2 (Fin n × Fin n)} (he : e ∈ (torusGraph n n).edgeSet) :
    (∃ a i : Fin n, e = s((a, i), (a + 1, i))) ∨
      (∃ i b : Fin n, e = s((i, b), (i, b + 1))) := by
  rw [torusGraph_def] at he
  rcases isHorizontalEdge_or_isVerticalEdge he with hH | hV
  · rw [isHorizontalEdge_def] at hH
    obtain ⟨a₁, a₂, b, hadj, rfl⟩ := hH
    rcases (cycleGraph_adj_iff_add_one hn).mp hadj with rfl | rfl
    · exact Or.inl ⟨a₁, b, rfl⟩
    · exact Or.inl ⟨a₂, b, Sym2.eq_swap⟩
  · rw [isVerticalEdge_def] at hV
    obtain ⟨a, b₁, b₂, hadj, rfl⟩ := hV
    rcases (cycleGraph_adj_iff_add_one hn).mp hadj with rfl | rfl
    · exact Or.inr ⟨a, b₁, rfl⟩
    · exact Or.inr ⟨a, b₂, Sym2.eq_swap⟩

private lemma horiz_ne_vert' {n : ℕ} [NeZero n] {a₁ a₂ c b₁ b₂ : Fin n} (ha : a₁ ≠ a₂) :
    s((a₁, c), (a₂, c)) ≠ s((b₁, b₂), (b₁, b₂ + 1)) := by
  intro heq
  have h1 := congrArg (Sym2.map Prod.fst) heq
  simp only [Sym2.map_mk] at h1
  rcases Sym2.eq_iff.mp h1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact ha (h1'.trans h2'.symm)
  · exact ha (h1'.trans h2'.symm)

private lemma eq_of_horiz_sym2_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a₁ a₂ i₁ i₂ : Fin n}
    (h : s((a₁, i₁), (a₁ + 1, i₁)) = s((a₂, i₂), (a₂ + 1, i₂))) :
    a₁ = a₂ ∧ i₁ = i₂ := by
  have hi : i₁ = i₂ := by
    have h2 := congrArg (Sym2.map Prod.snd) h
    simp only [Sym2.map_mk] at h2
    exact (Sym2.eq_iff.mp h2).elim (fun x ↦ x.1) (fun x ↦ x.1)
  have ha : a₁ = a₂ := by
    have h1 := congrArg (Sym2.map Prod.fst) h
    simp only [Sym2.map_mk] at h1
    exact eq_of_sym2_add_one_eq hn h1
  exact ⟨ha, hi⟩

private lemma eq_of_vert_sym2_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) {i₁ i₂ b₁ b₂ : Fin n}
    (h : s((i₁, b₁), (i₁, b₁ + 1)) = s((i₂, b₂), (i₂, b₂ + 1))) :
    i₁ = i₂ ∧ b₁ = b₂ := by
  have hi : i₁ = i₂ := by
    have h1 := congrArg (Sym2.map Prod.fst) h
    simp only [Sym2.map_mk] at h1
    exact (Sym2.eq_iff.mp h1).elim (fun x ↦ x.1) (fun x ↦ x.1)
  have hb : b₁ = b₂ := by
    have h2 := congrArg (Sym2.map Prod.snd) h
    simp only [Sym2.map_mk] at h2
    exact eq_of_sym2_add_one_eq hn h2
  exact ⟨hi, hb⟩

private def boxProdIsoTorus (n m : ℕ) : (cycleGraph n □ cycleGraph m) ≃g torusGraph n m where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp [torusGraph_adj]

private lemma boxProdIsoTorus_toHom_apply (n m : ℕ) (x : Fin n × Fin m) :
    (boxProdIsoTorus n m).toHom x = x := rfl

private lemma walk_edges_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).edges = p.edges.map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.edges_cons, ih]

private def torusWalkOfBoxProd {n m : ℕ} {u v : Fin n × Fin m}
    (w : (cycleGraph n □ cycleGraph m).Walk u v) : (torusGraph n m).Walk u v :=
  (w.map (boxProdIsoTorus n m).toHom).copy
    (boxProdIsoTorus_toHom_apply n m u) (boxProdIsoTorus_toHom_apply n m v)

private lemma isGeodesic_torusWalkOfBoxProd {n m : ℕ} {u v : Fin n × Fin m}
    {w : (cycleGraph n □ cycleGraph m).Walk u v} (hw : w.IsGeodesic) :
    (torusWalkOfBoxProd w).IsGeodesic := by
  have hmap : (w.map (boxProdIsoTorus n m).toHom).IsGeodesic :=
    hw.map_iso (boxProdIsoTorus n m)
  rw [Walk.isGeodesic_iff] at hmap ⊢
  rw [torusWalkOfBoxProd, Walk.length_copy, Walk.length_map]
  rwa [Walk.length_map, boxProdIsoTorus_toHom_apply, boxProdIsoTorus_toHom_apply] at hmap

private lemma edges_torusWalkOfBoxProd {n m : ℕ} {u v : Fin n × Fin m}
    (w : (cycleGraph n □ cycleGraph m).Walk u v) :
    (torusWalkOfBoxProd w).edges = w.edges := by
  rw [torusWalkOfBoxProd, walk_edges_copy, walk_edges_map]
  have hfun : (⇑(boxProdIsoTorus n m).toHom) = id := rfl
  rw [hfun]
  simp

private def torusPartABox {r : ℕ} (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (cycleGraph (2 * r) □ cycleGraph (2 * r)).Walk (i + ⟨r, by omega⟩, i) (i, i + ⟨r, by omega⟩) :=
  let n := 2 * r
  have hn : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let r' : Fin n := ⟨r, by omega⟩
  have hr1 : (i + r' + Fin.ofNat n r, i) = (i, i) :=
    Prod.ext (by
      have hof : Fin.ofNat n r = r' := by
        ext; simp [r', n, Nat.mod_eq_of_lt (by omega : r < 2 * r)]
      rw [hof, add_assoc]
      have h0 : r' + r' = 0 := by
        ext
        simp only [r', n, Fin.val_add, Fin.val_zero]
        rw [show r + r = 2 * r by omega, Nat.mod_self]
      rw [h0, add_zero]) rfl
  have hr2 : (i, i + Fin.ofNat n r) = (i, i + r') :=
    Prod.ext rfl (by
      ext
      simp only [r', Fin.val_add, Fin.val_ofNat, n]
      rw [Nat.mod_eq_of_lt (by omega : r < 2 * r)])
  let w₁ : (cycleGraph n □ cycleGraph n).Walk (i + r', i) (i, i) :=
    ((cycleStepWalk hn (i + r') r).boxProdLeft (cycleGraph n) i).copy rfl hr1
  let w₂ : (cycleGraph n □ cycleGraph n).Walk (i, i) (i, i + r') :=
    ((cycleStepWalk hn i r).boxProdRight (cycleGraph n) i).copy rfl hr2
  w₁.append w₂

private def torusPartBBox {r : ℕ} (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (cycleGraph (2 * r) □ cycleGraph (2 * r)).Walk (i, i + ⟨r, by omega⟩) (i + ⟨r, by omega⟩, i) :=
  let n := 2 * r
  have hn : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let r' : Fin n := ⟨r, by omega⟩
  have hr1 : (i, i + r' + Fin.ofNat n r) = (i, i) :=
    Prod.ext rfl (by
      have hof : Fin.ofNat n r = r' := by
        ext; simp [r', n, Nat.mod_eq_of_lt (by omega : r < 2 * r)]
      rw [hof, add_assoc]
      have h0 : r' + r' = 0 := by
        ext
        simp only [r', n, Fin.val_add, Fin.val_zero]
        rw [show r + r = 2 * r by omega, Nat.mod_self]
      rw [h0, add_zero])
  have hr2 : (i + Fin.ofNat n r, i) = (i + r', i) :=
    Prod.ext (by
      ext
      simp only [r', Fin.val_add, Fin.val_ofNat, n]
      rw [Nat.mod_eq_of_lt (by omega : r < 2 * r)]) rfl
  let w₁ : (cycleGraph n □ cycleGraph n).Walk (i, i + r') (i, i) :=
    ((cycleStepWalk hn (i + r') r).boxProdRight (cycleGraph n) i).copy rfl hr1
  let w₂ : (cycleGraph n □ cycleGraph n).Walk (i, i) (i + r', i) :=
    ((cycleStepWalk hn i r).boxProdLeft (cycleGraph n) i).copy rfl hr2
  w₁.append w₂

private def torusPartA {r : ℕ} (hr : 2 ≤ r) (i : Fin (2 * r)) :
    Σ u v : Fin (2 * r) × Fin (2 * r), (torusGraph (2 * r) (2 * r)).Walk u v :=
  ⟨(i + ⟨r, by omega⟩, i), (i, i + ⟨r, by omega⟩), torusWalkOfBoxProd (torusPartABox hr i)⟩

private def torusPartB {r : ℕ} (hr : 2 ≤ r) (i : Fin (2 * r)) :
    Σ u v : Fin (2 * r) × Fin (2 * r), (torusGraph (2 * r) (2 * r)).Walk u v :=
  ⟨(i, i + ⟨r, by omega⟩), (i + ⟨r, by omega⟩, i), torusWalkOfBoxProd (torusPartBBox hr i)⟩

private lemma isGeodesic_torusPartA {r : ℕ} (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (torusPartA hr i).2.2.IsGeodesic := by
  have : NeZero (2 * r) := ⟨by omega⟩
  dsimp only [torusPartA]
  refine isGeodesic_torusWalkOfBoxProd ?_
  dsimp only [torusPartABox]
  rw [Walk.isGeodesic_iff, Walk.length_append, Walk.length_copy, Walk.length_copy]
  change ((cycleStepWalk _ _ r).map _).length + ((cycleStepWalk _ _ r).map _).length =
    (cycleGraph (2 * r) □ cycleGraph (2 * r)).dist
      (i + ⟨r, by omega⟩, i) (i, i + ⟨r, by omega⟩)
  rw [Walk.length_map, Walk.length_map, length_cycleStepWalk, length_cycleStepWalk,
    dist_boxProd_of_connected (connected_cycleGraph (by omega)) (connected_cycleGraph (by omega))]
  have hr_eq : (⟨r, by omega⟩ : Fin (2 * r)) = Fin.ofNat (2 * r) r := by
    ext; simp [Nat.mod_eq_of_lt (by omega : r < 2 * r)]
  have h1 : (cycleGraph (2 * r)).dist (i + ⟨r, by omega⟩) i = r := by
    rw [SimpleGraph.dist_comm, hr_eq]
    exact dist_add_half_even (m := r) (by omega) i
  have h2 : (cycleGraph (2 * r)).dist i (i + ⟨r, by omega⟩) = r := by
    rw [hr_eq]
    exact dist_add_half_even (m := r) (by omega) i
  rw [h1, h2]

private lemma isGeodesic_torusPartB {r : ℕ} (hr : 2 ≤ r) (i : Fin (2 * r)) :
    (torusPartB hr i).2.2.IsGeodesic := by
  have : NeZero (2 * r) := ⟨by omega⟩
  dsimp only [torusPartB]
  refine isGeodesic_torusWalkOfBoxProd ?_
  dsimp only [torusPartBBox]
  rw [Walk.isGeodesic_iff, Walk.length_append, Walk.length_copy, Walk.length_copy]
  change ((cycleStepWalk _ _ r).map _).length + ((cycleStepWalk _ _ r).map _).length =
    (cycleGraph (2 * r) □ cycleGraph (2 * r)).dist
      (i, i + ⟨r, by omega⟩) (i + ⟨r, by omega⟩, i)
  rw [Walk.length_map, Walk.length_map, length_cycleStepWalk, length_cycleStepWalk,
    dist_boxProd_of_connected (connected_cycleGraph (by omega)) (connected_cycleGraph (by omega))]
  have hr_eq : (⟨r, by omega⟩ : Fin (2 * r)) = Fin.ofNat (2 * r) r := by
    ext; simp [Nat.mod_eq_of_lt (by omega : r < 2 * r)]
  have h1 : (cycleGraph (2 * r)).dist i (i + ⟨r, by omega⟩) = r := by
    rw [hr_eq]
    exact dist_add_half_even (m := r) (by omega) i
  have h2 : (cycleGraph (2 * r)).dist (i + ⟨r, by omega⟩) i = r := by
    rw [SimpleGraph.dist_comm, hr_eq]
    exact dist_add_half_even (m := r) (by omega) i
  rw [h1, h2]

private lemma mem_edges_torusPartA_horiz_iff {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    (i a j : Fin (2 * r)) :
    s((a, j), (a + 1, j)) ∈ (torusPartA hr i).2.2.edges ↔ j = i ∧ r ≤ (a - i).val := by
  have hn : 4 ≤ 2 * r := by omega
  have hn3 : 3 ≤ 2 * r := by omega
  dsimp only [torusPartA]
  rw [edges_torusWalkOfBoxProd]
  dsimp only [torusPartABox]
  rw [Walk.edges_append, List.mem_append, walk_edges_copy, walk_edges_copy]
  change s((a, j), (a + 1, j)) ∈ ((cycleStepWalk hn3 (i + ⟨r, by omega⟩) r).map _).edges ∨
    s((a, j), (a + 1, j)) ∈ ((cycleStepWalk hn3 i r).map _).edges ↔ _
  rw [walk_edges_map, walk_edges_map, List.mem_map, List.mem_map]
  have hno_vert : ¬ ∃ x, x ∈ (cycleStepWalk hn3 i r).edges ∧
      Sym2.map ((cycleGraph (2 * r)).boxProdRight (cycleGraph (2 * r)) i).toHom x =
        s((a, j), (a + 1, j)) := by
    rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdRight_apply, Sym2.map_mk] at heq
    exact horiz_ne_vert' (fin_add_one_ne_self (by omega) a) heq.symm
  simp only [hno_vert, or_false]
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdLeft_apply, Sym2.map_mk] at heq
    obtain ⟨ha, hj⟩ := eq_of_horiz_sym2_eq hn heq
    refine ⟨hj.symm, ?_⟩
    rw [← ha]
    have hdiff : i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k - i =
        Fin.ofNat (2 * r) (r + k) := by
      ext
      have : (i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k - i : Fin (2 * r)) =
          ⟨r, by omega⟩ + Fin.ofNat (2 * r) k := by abel
      rw [this]
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : k < 2 * r),
        Nat.mod_eq_of_lt (by omega : r + k < 2 * r)]
    rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨hji, hle⟩
    let k := (a - i).val - r
    have hk : k < r := by
      have := (a - i).isLt
      omega
    refine ⟨s(i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k,
      i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k + 1), ?_, ?_⟩
    · rw [mem_edges_cycleStepWalk_iff]
      exact ⟨k, hk, rfl⟩
    · have hsub : (⟨r, by omega⟩ : Fin (2 * r)) + Fin.ofNat (2 * r) k = a - i := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 * r)]
        rw [Nat.mod_eq_of_lt (by omega : r + k < 2 * r)]
        omega
      have ha : i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k = a := by
        rw [add_assoc, hsub]
        abel
      simp only [RelEmbedding.coe_toRelHom, boxProdLeft_apply, Sym2.map_mk, ha, hji]

private lemma mem_edges_torusPartA_vert_iff {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    (i j b : Fin (2 * r)) :
    s((j, b), (j, b + 1)) ∈ (torusPartA hr i).2.2.edges ↔ j = i ∧ (b - i).val < r := by
  have hn : 4 ≤ 2 * r := by omega
  have hn3 : 3 ≤ 2 * r := by omega
  dsimp only [torusPartA]
  rw [edges_torusWalkOfBoxProd]
  dsimp only [torusPartABox]
  rw [Walk.edges_append, List.mem_append, walk_edges_copy, walk_edges_copy]
  change s((j, b), (j, b + 1)) ∈ ((cycleStepWalk hn3 (i + ⟨r, by omega⟩) r).map _).edges ∨
    s((j, b), (j, b + 1)) ∈ ((cycleStepWalk hn3 i r).map _).edges ↔ _
  rw [walk_edges_map, walk_edges_map, List.mem_map, List.mem_map]
  have hno_horiz : ¬ ∃ x, x ∈ (cycleStepWalk hn3 (i + ⟨r, by omega⟩) r).edges ∧
      Sym2.map ((cycleGraph (2 * r)).boxProdLeft (cycleGraph (2 * r)) i).toHom x =
        s((j, b), (j, b + 1)) := by
    rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdLeft_apply, Sym2.map_mk] at heq
    exact horiz_ne_vert' (fin_add_one_ne_self (by omega) _) heq
  simp only [hno_horiz, false_or]
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdRight_apply, Sym2.map_mk] at heq
    obtain ⟨hj, hb⟩ := eq_of_vert_sym2_eq hn heq
    refine ⟨hj.symm, ?_⟩
    rw [← hb]
    have hdiff : i + Fin.ofNat (2 * r) k - i = Fin.ofNat (2 * r) k := by abel
    rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  · rintro ⟨hji, hlt⟩
    let k := (b - i).val
    refine ⟨s(i + Fin.ofNat (2 * r) k, i + Fin.ofNat (2 * r) k + 1), ?_, ?_⟩
    · rw [mem_edges_cycleStepWalk_iff]
      exact ⟨k, hlt, rfl⟩
    · have hsub : Fin.ofNat (2 * r) k = b - i := by
        ext
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 * r)]
        rfl
      have hb : i + Fin.ofNat (2 * r) k = b := by
        rw [hsub]
        abel
      simp only [RelEmbedding.coe_toRelHom, boxProdRight_apply, Sym2.map_mk, hb, hji]

private lemma mem_edges_torusPartB_horiz_iff {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    (i a j : Fin (2 * r)) :
    s((a, j), (a + 1, j)) ∈ (torusPartB hr i).2.2.edges ↔ j = i ∧ (a - i).val < r := by
  have hn : 4 ≤ 2 * r := by omega
  have hn3 : 3 ≤ 2 * r := by omega
  dsimp only [torusPartB]
  rw [edges_torusWalkOfBoxProd]
  dsimp only [torusPartBBox]
  rw [Walk.edges_append, List.mem_append, walk_edges_copy, walk_edges_copy]
  change s((a, j), (a + 1, j)) ∈ ((cycleStepWalk hn3 (i + ⟨r, by omega⟩) r).map _).edges ∨
    s((a, j), (a + 1, j)) ∈ ((cycleStepWalk hn3 i r).map _).edges ↔ _
  rw [walk_edges_map, walk_edges_map, List.mem_map, List.mem_map]
  have hno_vert : ¬ ∃ x, x ∈ (cycleStepWalk hn3 (i + ⟨r, by omega⟩) r).edges ∧
      Sym2.map ((cycleGraph (2 * r)).boxProdRight (cycleGraph (2 * r)) i).toHom x =
        s((a, j), (a + 1, j)) := by
    rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdRight_apply, Sym2.map_mk] at heq
    exact horiz_ne_vert' (fin_add_one_ne_self (by omega) a) heq.symm
  simp only [hno_vert, false_or]
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdLeft_apply, Sym2.map_mk] at heq
    obtain ⟨ha, hj⟩ := eq_of_horiz_sym2_eq hn heq
    refine ⟨hj.symm, ?_⟩
    rw [← ha]
    have hdiff : i + Fin.ofNat (2 * r) k - i = Fin.ofNat (2 * r) k := by abel
    rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  · rintro ⟨hji, hlt⟩
    let k := (a - i).val
    refine ⟨s(i + Fin.ofNat (2 * r) k, i + Fin.ofNat (2 * r) k + 1), ?_, ?_⟩
    · rw [mem_edges_cycleStepWalk_iff]
      exact ⟨k, hlt, rfl⟩
    · have hsub : Fin.ofNat (2 * r) k = a - i := by
        ext
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 * r)]
        rfl
      have ha : i + Fin.ofNat (2 * r) k = a := by
        rw [hsub]
        abel
      simp only [RelEmbedding.coe_toRelHom, boxProdLeft_apply, Sym2.map_mk, ha, hji]

private lemma mem_edges_torusPartB_vert_iff {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    (i j b : Fin (2 * r)) :
    s((j, b), (j, b + 1)) ∈ (torusPartB hr i).2.2.edges ↔ j = i ∧ r ≤ (b - i).val := by
  have hn : 4 ≤ 2 * r := by omega
  have hn3 : 3 ≤ 2 * r := by omega
  dsimp only [torusPartB]
  rw [edges_torusWalkOfBoxProd]
  dsimp only [torusPartBBox]
  rw [Walk.edges_append, List.mem_append, walk_edges_copy, walk_edges_copy]
  change s((j, b), (j, b + 1)) ∈ ((cycleStepWalk hn3 (i + ⟨r, by omega⟩) r).map _).edges ∨
    s((j, b), (j, b + 1)) ∈ ((cycleStepWalk hn3 i r).map _).edges ↔ _
  rw [walk_edges_map, walk_edges_map, List.mem_map, List.mem_map]
  have hno_horiz : ¬ ∃ x, x ∈ (cycleStepWalk hn3 i r).edges ∧
      Sym2.map ((cycleGraph (2 * r)).boxProdLeft (cycleGraph (2 * r)) i).toHom x =
        s((j, b), (j, b + 1)) := by
    rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdLeft_apply, Sym2.map_mk] at heq
    exact horiz_ne_vert' (fin_add_one_ne_self (by omega) _) heq
  simp only [hno_horiz, or_false]
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [mem_edges_cycleStepWalk_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [RelEmbedding.coe_toRelHom, boxProdRight_apply, Sym2.map_mk] at heq
    obtain ⟨hj, hb⟩ := eq_of_vert_sym2_eq hn heq
    refine ⟨hj.symm, ?_⟩
    rw [← hb]
    have hdiff : i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k - i =
        Fin.ofNat (2 * r) (r + k) := by
      ext
      have : (i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k - i : Fin (2 * r)) =
          ⟨r, by omega⟩ + Fin.ofNat (2 * r) k := by abel
      rw [this]
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : k < 2 * r),
        Nat.mod_eq_of_lt (by omega : r + k < 2 * r)]
    rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨hji, hle⟩
    let k := (b - i).val - r
    have hk : k < r := by
      have := (b - i).isLt
      omega
    refine ⟨s(i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k,
      i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k + 1), ?_, ?_⟩
    · rw [mem_edges_cycleStepWalk_iff]
      exact ⟨k, hk, rfl⟩
    · have hsub : (⟨r, by omega⟩ : Fin (2 * r)) + Fin.ofNat (2 * r) k = b - i := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 * r)]
        rw [Nat.mod_eq_of_lt (by omega : r + k < 2 * r)]
        omega
      have hb : i + ⟨r, by omega⟩ + Fin.ofNat (2 * r) k = b := by
        rw [add_assoc, hsub]
        abel
      simp only [RelEmbedding.coe_toRelHom, boxProdRight_apply, Sym2.map_mk, hb, hji]

/-- **Proposition (`prop:torus-gpart_e`)**: For `r ≥ 2`, the edge geodesic partition number of
`torusGraph (2 * r) (2 * r)` equals `4 * r`. -/
theorem edgeGeodesicPartitionNum_torusGraph_even {r : ℕ} (hr : 2 ≤ r) :
    edgeGeodesicPartitionNum (torusGraph (2 * r) (2 * r)) = 4 * r := by
  classical
  have : NeZero (2 * r) := ⟨by omega⟩
  have hA_inj : Function.Injective (torusPartA hr) := by
    intro i j hij
    have h1 : (torusPartA hr i).1.2 = (torusPartA hr j).1.2 := congrArg (fun p ↦ p.1.2) hij
    exact h1
  have hB_inj : Function.Injective (torusPartB hr) := by
    intro i j hij
    have h1 : (torusPartB hr i).1.1 = (torusPartB hr j).1.1 := congrArg (fun p ↦ p.1.1) hij
    exact h1
  have hAB_ne : ∀ i j : Fin (2 * r), torusPartA hr i ≠ torusPartB hr j := by
    intro i j heq
    have hmemA : s((i, i), (i, i + 1)) ∈ (torusPartA hr i).2.2.edges := by
      rw [mem_edges_torusPartA_vert_iff]
      refine ⟨rfl, ?_⟩
      simp; omega
    have hmemB : s((i, i), (i, i + 1)) ∈ (torusPartB hr j).2.2.edges := by
      rw [← heq]; exact hmemA
    rw [mem_edges_torusPartB_vert_iff] at hmemB
    obtain ⟨rfl, hle⟩ := hmemB
    simp at hle
    omega
  let PA : Finset (Σ u v : Fin (2 * r) × Fin (2 * r),
      (torusGraph (2 * r) (2 * r)).Walk u v) := Finset.univ.image (torusPartA hr)
  let PB : Finset (Σ u v : Fin (2 * r) × Fin (2 * r),
      (torusGraph (2 * r) (2 * r)).Walk u v) := Finset.univ.image (torusPartB hr)
  have hdisj : Disjoint PA PB := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hpB
    exact hAB_ne i j heq.symm
  let P := PA ∪ PB
  have hP_card : P.card = 4 * r := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hA_inj,
      Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have hpart : IsEdgeGeodesicPartition (torusGraph (2 * r) (2 * r)) (P : Set _) := by
    rw [isEdgeGeodesicPartition_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hpA | hpB
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpA
        exact isGeodesic_torusPartA hr i
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpB
        exact isGeodesic_torusPartB hr i
    · intro e he
      rcases torusGraph_edge_cases (by omega : 3 ≤ 2 * r) he with
        ⟨a, i, rfl⟩ | ⟨i, b, rfl⟩
      · by_cases hle : r ≤ (a - i).val
        · refine ⟨torusPartA hr i, ⟨Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
              (mem_edges_torusPartA_horiz_iff hr i a i).mpr ⟨rfl, hle⟩⟩, ?_⟩
          rintro q ⟨hqP, hqe⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hqP) with hqA | hqB
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqA
            obtain ⟨rfl, _⟩ := (mem_edges_torusPartA_horiz_iff hr j a i).mp hqe
            rfl
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqB
            obtain ⟨rfl, hlt⟩ := (mem_edges_torusPartB_horiz_iff hr j a i).mp hqe
            omega
        · refine ⟨torusPartB hr i, ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
              (mem_edges_torusPartB_horiz_iff hr i a i).mpr ⟨rfl, by omega⟩⟩, ?_⟩
          rintro q ⟨hqP, hqe⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hqP) with hqA | hqB
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqA
            obtain ⟨rfl, hle'⟩ := (mem_edges_torusPartA_horiz_iff hr j a i).mp hqe
            omega
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqB
            obtain ⟨rfl, _⟩ := (mem_edges_torusPartB_horiz_iff hr j a i).mp hqe
            rfl
      · by_cases hlt : (b - i).val < r
        · refine ⟨torusPartA hr i, ⟨Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
              (mem_edges_torusPartA_vert_iff hr i i b).mpr ⟨rfl, hlt⟩⟩, ?_⟩
          rintro q ⟨hqP, hqe⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hqP) with hqA | hqB
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqA
            obtain ⟨rfl, _⟩ := (mem_edges_torusPartA_vert_iff hr j i b).mp hqe
            rfl
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqB
            obtain ⟨rfl, hle⟩ := (mem_edges_torusPartB_vert_iff hr j i b).mp hqe
            omega
        · refine ⟨torusPartB hr i, ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
              (mem_edges_torusPartB_vert_iff hr i i b).mpr ⟨rfl, by omega⟩⟩, ?_⟩
          rintro q ⟨hqP, hqe⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hqP) with hqA | hqB
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqA
            obtain ⟨rfl, hlt'⟩ := (mem_edges_torusPartA_vert_iff hr j i b).mp hqe
            omega
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqB
            obtain ⟨rfl, _⟩ := (mem_edges_torusPartB_vert_iff hr j i b).mp hqe
            rfl
  have hle : edgeGeodesicPartitionNum (torusGraph (2 * r) (2 * r)) ≤ 4 * r :=
    hP_card ▸ edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition hpart
  have hconn : (torusGraph (2 * r) (2 * r)).Connected := by
    rw [torusGraph_def]
    exact (connected_cycleGraph (by omega)).boxProd (connected_cycleGraph (by omega))
  have hlb := card_edgeFinset_le_diam_mul_edgeGeodesicCoverNum hconn
  rw [card_edgeFinset_torusGraph (by omega) (by omega), diam_torusGraph (by omega) (by omega)]
    at hlb
  have hdiv : (2 * r) / 2 + (2 * r) / 2 = 2 * r := by omega
  rw [hdiv] at hlb
  have hmul : (2 * r) * (4 * r) ≤ (2 * r) * edgeGeodesicCoverNum (torusGraph (2 * r) (2 * r)) := by
    nlinarith
  have hcov_ge : 4 * r ≤ edgeGeodesicCoverNum (torusGraph (2 * r) (2 * r)) :=
    Nat.le_of_mul_le_mul_left hmul (by omega)
  have hpart_ge : 4 * r ≤ edgeGeodesicPartitionNum (torusGraph (2 * r) (2 * r)) :=
    hcov_ge.trans (edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum _)
  omega

/-- **Proposition (`prop:torus-gpart_e`)**: For `r ≥ 2`, the edge geodesic cover number of
`torusGraph (2 * r) (2 * r)` equals `4 * r`. -/
theorem edgeGeodesicCoverNum_torusGraph_even {r : ℕ} (hr : 2 ≤ r) :
    edgeGeodesicCoverNum (torusGraph (2 * r) (2 * r)) = 4 * r := by
  have hle : edgeGeodesicCoverNum (torusGraph (2 * r) (2 * r)) ≤ 4 * r :=
    edgeGeodesicPartitionNum_torusGraph_even hr ▸
      edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum _
  have hconn : (torusGraph (2 * r) (2 * r)).Connected := by
    rw [torusGraph_def]
    exact (connected_cycleGraph (by omega)).boxProd (connected_cycleGraph (by omega))
  have hlb := card_edgeFinset_le_diam_mul_edgeGeodesicCoverNum hconn
  rw [card_edgeFinset_torusGraph (by omega) (by omega), diam_torusGraph (by omega) (by omega)]
    at hlb
  have hdiv : (2 * r) / 2 + (2 * r) / 2 = 2 * r := by omega
  rw [hdiv] at hlb
  have hmul : (2 * r) * (4 * r) ≤ (2 * r) * edgeGeodesicCoverNum (torusGraph (2 * r) (2 * r)) := by
    nlinarith
  have hge : 4 * r ≤ edgeGeodesicCoverNum (torusGraph (2 * r) (2 * r)) :=
    Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

end TorusPartition

end Papers.arxiv_2207_07357
