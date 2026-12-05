module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2208_08488.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Odd Prime Graph Labelings: Powers of Paths and Cycles

This module formalizes Section 5 (*Powers of graphs*, ) of Holly Carter and
N. Bradley Fox, *Odd Prime Graph Labelings* (`arXiv:2208.08488v1`), working directly on canonical
Mathlib `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.indepNum`, and
`SimpleGraph.graphPower` under standard Lean axioms.

## Main declarations

* **Distance and adjacency characterizations**:
  `Papers.arxiv_2208_08488.edist_pathGraph_eq_natDist`,
  `Papers.arxiv_2208_08488.graphPower_pathGraph_adj_natDist`,
  `Papers.arxiv_2208_08488.edist_cycleGraph_eq_natDist`,
  `Papers.arxiv_2208_08488.graphPower_cycleGraph_adj_natDist`.
* **Exact independence numbers**:
  `Papers.arxiv_2208_08488.indepNum_graphPower_pathGraph`,
  `Papers.arxiv_2208_08488.indepNum_graphPower_cycleGraph`.
* **Squares of paths and cycles**:
  `Papers.arxiv_2208_08488.isOddPrimeLabeling_graphPower_pathGraph_two`,
  `Papers.arxiv_2208_08488.isOddPrime_graphPower_pathGraph_two`,
  `Papers.arxiv_2208_08488.isOddPrime_graphPower_cycleGraph_two_iff`.
* **Higher powers of paths and cycles**:
  explicit odd prime labelings
  `Papers.arxiv_2208_08488.isOddPrimeLabeling_graphPower_pathGraph_five_three` through
  `Papers.arxiv_2208_08488.isOddPrimeLabeling_graphPower_pathGraph_seven_five`, together with
  the full characterizations
  `Papers.arxiv_2208_08488.isOddPrime_graphPower_pathGraph_three_iff`,
  `Papers.arxiv_2208_08488.isOddPrime_graphPower_pathGraph_four_iff`,
  `Papers.arxiv_2208_08488.isOddPrime_graphPower_pathGraph_five_iff`,
  `Papers.arxiv_2208_08488.not_isOddPrime_graphPower_pathGraph_of_six_le`, and
  `Papers.arxiv_2208_08488.not_isOddPrime_graphPower_cycleGraph_of_three_le`.

## Source correspondence

* Section 5 (Introduction & independence formulas): `edist_pathGraph_eq_natDist`,
  `graphPower_pathGraph_adj_natDist`, `edist_cycleGraph_eq_natDist`,
  `graphPower_cycleGraph_adj_natDist`, `indepNum_graphPower_pathGraph`,
  `indepNum_graphPower_cycleGraph`.
* Section 5, : `isOddPrimeLabeling_graphPower_pathGraph_two`,
  `isOddPrime_graphPower_pathGraph_two`.
* Section 5 (Cycle square characterization): `isOddPrime_graphPower_cycleGraph_two_iff`.
* Section 5 (Higher powers characterization):
  `isOddPrime_graphPower_pathGraph_three_iff`, `isOddPrime_graphPower_pathGraph_four_iff`,
  `isOddPrime_graphPower_pathGraph_five_iff`,
  `not_isOddPrime_graphPower_pathGraph_of_six_le`,
  `not_isOddPrime_graphPower_cycleGraph_of_three_le`, and the nine explicit labelings
  `isOddPrimeLabeling_graphPower_pathGraph_*`.

## Formalization Notes

None. (In the source proof for `P_n^4`, `\lceil n/4 \rceil` is written once as a minor
typographical slip for `\lceil n/5 \rceil`, while the theorem statement itself holds verbatim.)
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### Distance and adjacency characterizations of path and cycle powers -/

section DistanceAndAdjacency

private lemma int_natAbs_sub_eq_natDist (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    omega

/-- Exact extended walk distance on `SimpleGraph.pathGraph n` expressed via `Nat.dist`. -/
theorem edist_pathGraph_eq_natDist {n : ℕ} (u v : Fin n) :
    (pathGraph n).edist u v = (Nat.dist u.val v.val : ℕ∞) := by
  rw [edist_pathGraph, int_natAbs_sub_eq_natDist]

/-- Adjacency characterization of `(pathGraph n).graphPower k` via `Nat.dist`. -/
theorem graphPower_pathGraph_adj_natDist {n k : ℕ} {u v : Fin n} :
    ((pathGraph n).graphPower k).Adj u v ↔ u ≠ v ∧ Nat.dist u.val v.val ≤ k := by
  rw [graphPower_adj, edist_pathGraph_eq_natDist, Nat.cast_le]

private lemma min_finSub_eq_min_natDist {n : ℕ} (u v : Fin n) :
    min (u - v).val (v - u).val = min (Nat.dist u.val v.val) (n - Nat.dist u.val v.val) := by
  rcases lt_trichotomy u.val v.val with huv | huv | hvu
  · have hvu_val : (v - u).val = v.val - u.val :=
      Fin.sub_val_of_le (Fin.le_def.mpr huv.le)
    have huv_val : (u - v).val = n - (v.val - u.val) := by
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr huv)]
      omega
    rw [huv_val, hvu_val, Nat.dist_eq_sub_of_le huv.le, min_comm]
  · obtain rfl : u = v := Fin.ext huv
    have h0 : (u - u).val = 0 := by rw [Fin.sub_val_of_le le_rfl, Nat.sub_self]
    simp [h0]
  · have huv_val : (u - v).val = u.val - v.val :=
      Fin.sub_val_of_le (Fin.le_def.mpr hvu.le)
    have hvu_val : (v - u).val = n - (u.val - v.val) := by
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hvu)]
      omega
    rw [huv_val, hvu_val, Nat.dist_eq_sub_of_le_right hvu.le]

/-- Exact extended walk distance on `SimpleGraph.cycleGraph n` expressed via `Nat.dist`. -/
theorem edist_cycleGraph_eq_natDist {n : ℕ} (u v : Fin n) :
    (cycleGraph n).edist u v =
      (min (Nat.dist u.val v.val) (n - Nat.dist u.val v.val) : ℕ) := by
  rw [edist_cycleGraph, cycleDist_def, min_comm, min_finSub_eq_min_natDist]

/-- Adjacency characterization of `(cycleGraph n).graphPower k` via `Nat.dist`. -/
theorem graphPower_cycleGraph_adj_natDist {n k : ℕ} {u v : Fin n} :
    ((cycleGraph n).graphPower k).Adj u v ↔
      u ≠ v ∧ (Nat.dist u.val v.val ≤ k ∨ n - Nat.dist u.val v.val ≤ k) := by
  rw [graphPower_adj, edist_cycleGraph_eq_natDist, Nat.cast_le, min_le_iff]

end DistanceAndAdjacency

/-! ### Exact independence numbers of path and cycle powers -/

section IndependenceNumbers

private lemma div_injOn_of_isIndepSet_graphPower_pathGraph {n k : ℕ} {s : Finset (Fin n)}
    (hs : ((pathGraph n).graphPower k).IsIndepSet (s : Set (Fin n))) :
    Set.InjOn (fun v : Fin n ↦ v.val / (k + 1)) (s : Set (Fin n)) := by
  intro u hu v hv hdiv
  dsimp only at hdiv
  by_contra hne
  have hu_eq : u.val = (k + 1) * (v.val / (k + 1)) + u.val % (k + 1) := by
    rw [← hdiv]
    exact (Nat.div_add_mod u.val (k + 1)).symm
  have hv_eq : v.val = (k + 1) * (v.val / (k + 1)) + v.val % (k + 1) :=
    (Nat.div_add_mod v.val (k + 1)).symm
  have hur : u.val % (k + 1) < k + 1 := Nat.mod_lt u.val (Nat.succ_pos k)
  have hvr : v.val % (k + 1) < k + 1 := Nat.mod_lt v.val (Nat.succ_pos k)
  have hdist : Nat.dist u.val v.val ≤ k := by
    rcases le_total u.val v.val with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  exact hs hu hv hne (graphPower_pathGraph_adj_natDist.mpr ⟨hne, hdist⟩)

/-- Exact independence number of the `k`-th distance power of `pathGraph n`:
`((pathGraph n).graphPower k).indepNum = (n + k) / (k + 1)` (the ceiling `⌈n / (k + 1)⌉`). -/
theorem indepNum_graphPower_pathGraph (n k : ℕ) :
    ((pathGraph n).graphPower k).indepNum = (n + k) / (k + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := ((pathGraph n).graphPower k).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hcard :
        s.card ≤ (Finset.range ((n + k) / (k + 1))).card := by
      refine Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.val / (k + 1)) ?_
        (div_injOn_of_isIndepSet_graphPower_pathGraph hs.isIndepSet)
      intro v _
      rw [Finset.mem_coe, Finset.mem_range]
      have hdiv : (v.val + (k + 1)) / (k + 1) ≤ (n + k) / (k + 1) :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right v.val (Nat.succ_pos k), Nat.succ_eq_add_one] at hdiv
      dsimp only
      omega
    simpa [Finset.card_range] using hcard
  · let f : Fin ((n + k) / (k + 1)) → Fin n := fun j ↦ ⟨j.val * (k + 1), by
      have hj : j.val + 1 ≤ (n + k) / (k + 1) := j.isLt
      have hmul : (j.val + 1) * (k + 1) ≤ n + k :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hj
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp only [f] at hval
      exact Fin.ext (Nat.mul_right_cancel (Nat.succ_pos k) hval)
    let I : Finset (Fin n) := Finset.univ.image f
    have hind : ((pathGraph n).graphPower k).IsIndepSet (I : Set (Fin n)) := by
      rw [isIndepSet_iff]
      intro u hu v hv hne hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h ↦ hne (congrArg f h)
      have hdist_pos : 0 < Nat.dist a.val b.val :=
        Nat.dist_pos_of_ne (Fin.val_injective.ne hab)
      have hle : k + 1 ≤ Nat.dist (f a).val (f b).val := by
        dsimp only [f]
        rw [Nat.dist_mul_right]
        exact Nat.le_trans (by omega) (Nat.mul_le_mul_right (k + 1) hdist_pos)
      have hadj' := (graphPower_pathGraph_adj_natDist.mp hadj).2
      omega
    have hcard : I.card = (n + k) / (k + 1) := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using hind.card_le_indepNum

private def cycleShiftIso (n : ℕ) [NeZero n] (c : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun v := v - c
  invFun v := v + c
  left_inv v := sub_add_cancel v c
  right_inv v := add_sub_cancel_right v c
  map_rel_iff' {u v} := by
    change (cycleGraph n).Adj (u - c) (v - c) ↔ (cycleGraph n).Adj u v
    simp only [cycleGraph_adj', sub_sub_sub_cancel_right]

/-- For `k + 1 ≤ n`, the independence number of `(cycleGraph n).graphPower k` is
`n / (k + 1)`. -/
theorem indepNum_graphPower_cycleGraph {n k : ℕ} (hkn : k + 1 ≤ n) :
    ((cycleGraph n).graphPower k).indepNum = n / (k + 1) := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := ((cycleGraph n).graphPower k).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_cases hsne : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hsne
      let e := (cycleShiftIso n x₀).graphPower k
      let s' : Finset (Fin n) := s.image e
      have hcard_s' : s'.card = s.card := Finset.card_image_of_injective s e.injective
      have h0 : (0 : Fin n) ∈ s' :=
        Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
      have hind_cycle : ((cycleGraph n).graphPower k).IsIndepSet (s' : Set (Fin n)) := by
        rw [isIndepSet_iff]
        intro u hu v hv hne hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h ↦ hne (congrArg e h)
        exact hs.isIndepSet ha hb hab (e.map_adj_iff.mp hadj)
      have hind_path : ((pathGraph n).graphPower k).IsIndepSet (s' : Set (Fin n)) := by
        rw [isIndepSet_iff]
        intro u hu v hv hne hadj
        exact hind_cycle hu hv hne (graphPower_mono (@pathGraph_le_cycleGraph n) le_rfl hadj)
      have hcard_le : s'.card ≤ (Finset.range (n / (k + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.val / (k + 1)) ?_
          (div_injOn_of_isIndepSet_graphPower_pathGraph hind_path)
        intro y hy
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        by_cases hy0 : y = 0
        · subst hy0
          simpa using Nat.div_pos hkn (Nat.succ_pos k)
        · have hnot : ¬ ((cycleGraph n).graphPower k).Adj 0 y :=
            hind_cycle (Finset.mem_coe.mpr h0) hy (Ne.symm hy0)
          rw [graphPower_cycleGraph_adj_natDist] at hnot
          push Not at hnot
          have hbound := hnot (Ne.symm hy0)
          have hdist0 : Nat.dist (0 : Fin n).val y.val = y.val := by
            rw [Fin.val_zero, Nat.dist_zero_left]
          rw [hdist0] at hbound
          have hy_le : y.val + (k + 1) ≤ n := by omega
          have hdiv : (y.val + (k + 1)) / (k + 1) ≤ n / (k + 1) :=
            Nat.div_le_div_right hy_le
          rw [Nat.add_div_right y.val (Nat.succ_pos k), Nat.succ_eq_add_one] at hdiv
          omega
      rw [← hcard_s']
      simpa [Finset.card_range] using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      simp [hsne]
  · let f : Fin (n / (k + 1)) → Fin n := fun j ↦ ⟨j.val * (k + 1), by
      have hj : j.val + 1 ≤ n / (k + 1) := j.isLt
      have hmul : (j.val + 1) * (k + 1) ≤ n :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hj
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp only [f] at hval
      exact Fin.ext (Nat.mul_right_cancel (Nat.succ_pos k) hval)
    let I : Finset (Fin n) := Finset.univ.image f
    have hind : ((cycleGraph n).graphPower k).IsIndepSet (I : Set (Fin n)) := by
      rw [isIndepSet_iff]
      intro u hu v hv hne hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h ↦ hne (congrArg f h)
      have hdist_pos : 0 < Nat.dist a.val b.val :=
        Nat.dist_pos_of_ne (Fin.val_injective.ne hab)
      have hdist_eq : Nat.dist (f a).val (f b).val = Nat.dist a.val b.val * (k + 1) := by
        dsimp only [f]
        exact Nat.dist_mul_right a.val (k + 1) b.val
      have hle1 : k + 1 ≤ Nat.dist (f a).val (f b).val := by
        rw [hdist_eq]
        exact Nat.le_trans (by omega) (Nat.mul_le_mul_right (k + 1) hdist_pos)
      have hmax_le : max a.val b.val + 1 ≤ n / (k + 1) := max_lt a.isLt b.isLt
      have hmul_max : (max a.val b.val + 1) * (k + 1) ≤ n :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hmax_le
      have hdist_le_max : Nat.dist a.val b.val ≤ max a.val b.val := by
        rcases le_total a.val b.val with h | h
        · rw [Nat.dist_eq_sub_of_le h, max_eq_right h]
          omega
        · rw [Nat.dist_eq_sub_of_le_right h, max_eq_left h]
          omega
      have hle2 : k + 1 ≤ n - Nat.dist (f a).val (f b).val := by
        rw [hdist_eq]
        have hmul_dist : (Nat.dist a.val b.val + 1) * (k + 1) ≤ (max a.val b.val + 1) * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hdist_le_max 1)
        rw [Nat.add_mul, one_mul] at hmul_dist
        omega
      rcases (graphPower_cycleGraph_adj_natDist.mp hadj).2 with h | h <;> omega
    have hcard : I.card = n / (k + 1) := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using hind.card_le_indepNum

end IndependenceNumbers

/-! ### Squares of paths and cycles -/

section PathAndCycleSquares

/-- Explicit odd prime labeling `i ↦ 2 * i + 1` of the square of a path
`(pathGraph n).graphPower 2`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_two (n : ℕ) :
    ((pathGraph n).graphPower 2).IsOddPrimeLabeling (fun i ↦ 2 * i.val + 1) := by
  refine isOddPrimeLabeling_iff.mpr ⟨?_, ?_, ?_⟩
  · intro u v huv
    dsimp only at huv
    exact Fin.ext (by omega)
  · intro v
    exact mem_oddLabelSet_iff.mpr ⟨⟨v.val, rfl⟩, by rw [Fintype.card_fin]; omega⟩
  · intro u v hadj
    obtain ⟨hne, hdist⟩ := graphPower_pathGraph_adj_natDist.mp hadj
    have hdist_pos : 0 < Nat.dist u.val v.val :=
      Nat.dist_pos_of_ne (Fin.val_injective.ne hne)
    have h12 : Nat.dist u.val v.val = 1 ∨ Nat.dist u.val v.val = 2 := by omega
    rcases h12 with h1 | h2
    · apply nat_coprime_of_odd_of_dist_eq_two ⟨u.val, rfl⟩
      rcases le_total u.val v.val with h | h
      · rw [Nat.dist_eq_sub_of_le h] at h1
        left; omega
      · rw [Nat.dist_eq_sub_of_le_right h] at h1
        right; omega
    · apply nat_coprime_of_odd_of_dist_eq_four ⟨u.val, rfl⟩
      rcases le_total u.val v.val with h | h
      · rw [Nat.dist_eq_sub_of_le h] at h2
        left; omega
      · rw [Nat.dist_eq_sub_of_le_right h] at h2
        right; omega

/-- The square `(pathGraph n).graphPower 2` of every path graph is odd prime. -/
theorem isOddPrime_graphPower_pathGraph_two (n : ℕ) :
    ((pathGraph n).graphPower 2).IsOddPrime :=
  isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_two n⟩

private lemma coprime_cycleSquare_wrap {n : ℕ} (hmod : n % 3 ≠ 2)
    {u v : Fin n} (hlt : u.val < v.val) (hwrap : n - (v.val - u.val) ≤ 2) :
    Nat.Coprime (2 * u.val + 1) (2 * v.val + 1) := by
  have hcases : (u.val = 0 ∧ v.val = n - 1) ∨ (u.val = 0 ∧ v.val = n - 2) ∨
      (u.val = 1 ∧ v.val = n - 1) := by omega
  rcases hcases with ⟨hu0, _⟩ | ⟨hu0, _⟩ | ⟨hu1, hv1⟩
  · simp [hu0]
  · simp [hu0]
  · rw [hu1, hv1]
    change Nat.Coprime 3 (2 * (n - 1) + 1)
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ?_
    rw [Nat.dvd_iff_mod_eq_zero]
    omega

/-- For `3 ≤ n`, the square `(cycleGraph n).graphPower 2` of the cycle graph is odd prime if and
only if `n % 3 ≠ 2`. -/
theorem isOddPrime_graphPower_cycleGraph_two_iff {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).graphPower 2).IsOddPrime ↔ n % 3 ≠ 2 := by
  constructor
  · intro h hmod
    apply not_isOddPrime_of_indepNum_lt _ h
    rw [indepNum_graphPower_cycleGraph (by omega : 2 + 1 ≤ n), Fintype.card_fin]
    omega
  · intro hmod
    obtain ⟨hinj, hmem, hcop⟩ :=
      isOddPrimeLabeling_iff.mp (isOddPrimeLabeling_graphPower_pathGraph_two n)
    refine isOddPrime_iff.mpr ⟨fun i ↦ 2 * i.val + 1, isOddPrimeLabeling_iff.mpr ⟨hinj, hmem, ?_⟩⟩
    intro u v hadj
    obtain ⟨hne, hdist⟩ := graphPower_cycleGraph_adj_natDist.mp hadj
    rcases hdist with hdirect | hwrap
    · exact hcop (graphPower_pathGraph_adj_natDist.mpr ⟨hne, hdirect⟩)
    · rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with huv | hvu
      · rw [Nat.dist_eq_sub_of_le huv.le] at hwrap
        exact coprime_cycleSquare_wrap hmod huv hwrap
      · rw [Nat.dist_eq_sub_of_le_right hvu.le] at hwrap
        exact (coprime_cycleSquare_wrap hmod hvu hwrap).symm

end PathAndCycleSquares

/-! ### Higher powers of paths and cycles -/

section HigherPowers

private lemma isOddPrimeLabeling_pathPower_of_list {n k : ℕ} (L : List ℕ)
    (hlen : L.length = n)
    (hnodup : L.Nodup)
    (hmem : ∀ x ∈ L, x % 2 = 1 ∧ x < 2 * n)
    (hcop : ∀ i j : Fin n, i.val < j.val → j.val - i.val ≤ k →
      Nat.Coprime (L[i.val]'(hlen ▸ i.isLt)) (L[j.val]'(hlen ▸ j.isLt))) :
    ((pathGraph n).graphPower k).IsOddPrimeLabeling
      (fun i : Fin n ↦ L[i.val]'(hlen ▸ i.isLt)) := by
  refine isOddPrimeLabeling_iff.mpr ⟨?_, ?_, ?_⟩
  · intro u v huv
    dsimp only at huv
    exact Fin.ext (hnodup.getElem_inj_iff.mp huv)
  · intro v
    have hv := hmem (L[v.val]'(hlen ▸ v.isLt)) (List.getElem_mem _)
    rw [Fintype.card_fin]
    exact mem_oddLabelSet_iff.mpr ⟨Nat.odd_iff.mpr hv.1, hv.2⟩
  · intro u v hadj
    obtain ⟨hne, hdist⟩ := graphPower_pathGraph_adj_natDist.mp hadj
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with huv | hvu
    · rw [Nat.dist_eq_sub_of_le huv.le] at hdist
      exact hcop u v huv hdist
    · rw [Nat.dist_eq_sub_of_le_right hvu.le] at hdist
      exact (hcop v u hvu hdist).symm

/-- Explicit odd prime labeling `[3, 1, 5, 7, 9]` for `(pathGraph 5).graphPower 3`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_five_three :
    ((pathGraph 5).graphPower 3).IsOddPrimeLabeling (fun i ↦ [3, 1, 5, 7, 9][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 9] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 9, 11]` for `(pathGraph 6).graphPower 3`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_six_three :
    ((pathGraph 6).graphPower 3).IsOddPrimeLabeling (fun i ↦ [3, 1, 5, 7, 9, 11][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 9, 11] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 9, 11, 13]` for `(pathGraph 7).graphPower 3`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_seven_three :
    ((pathGraph 7).graphPower 3).IsOddPrimeLabeling (fun i ↦ [3, 1, 5, 7, 9, 11, 13][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 9, 11, 13] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 9, 11, 13, 17, 15]` for
`(pathGraph 9).graphPower 3`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_nine_three :
    ((pathGraph 9).graphPower 3).IsOddPrimeLabeling
      (fun i ↦ [3, 1, 5, 7, 9, 11, 13, 17, 15][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 9, 11, 13, 17, 15] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 9, 11, 13, 17, 15, 19]` for
`(pathGraph 10).graphPower 3`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_ten_three :
    ((pathGraph 10).graphPower 3).IsOddPrimeLabeling
      (fun i ↦ [3, 1, 5, 7, 9, 11, 13, 17, 15, 19][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 9, 11, 13, 17, 15, 19] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 9, 11, 13, 25, 21, 19, 23, 17, 15]` for
`(pathGraph 13).graphPower 3`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_thirteen_three :
    ((pathGraph 13).graphPower 3).IsOddPrimeLabeling
      (fun i ↦ [3, 1, 5, 7, 9, 11, 13, 25, 21, 19, 23, 17, 15][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 9, 11, 13, 25, 21, 19, 23, 17, 15] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 11, 9]` for `(pathGraph 6).graphPower 4`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_six_four :
    ((pathGraph 6).graphPower 4).IsOddPrimeLabeling (fun i ↦ [3, 1, 5, 7, 11, 9][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 11, 9] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 11, 9, 13]` for `(pathGraph 7).graphPower 4`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_seven_four :
    ((pathGraph 7).graphPower 4).IsOddPrimeLabeling (fun i ↦ [3, 1, 5, 7, 11, 9, 13][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 11, 9, 13] rfl
    (by decide) (by decide) (by decide)

/-- Explicit odd prime labeling `[3, 1, 5, 7, 11, 13, 9]` for `(pathGraph 7).graphPower 5`. -/
theorem isOddPrimeLabeling_graphPower_pathGraph_seven_five :
    ((pathGraph 7).graphPower 5).IsOddPrimeLabeling (fun i ↦ [3, 1, 5, 7, 11, 13, 9][i.val]) :=
  isOddPrimeLabeling_pathPower_of_list [3, 1, 5, 7, 11, 13, 9] rfl
    (by decide) (by decide) (by decide)

/-- For `5 ≤ n`, the cube `(pathGraph n).graphPower 3` is odd prime if and only if
`n ∈ {5, 6, 7, 9, 10, 13}`. -/
theorem isOddPrime_graphPower_pathGraph_three_iff {n : ℕ} (hn : 5 ≤ n) :
    ((pathGraph n).graphPower 3).IsOddPrime ↔
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 13 := by
  constructor
  · intro h
    by_contra! hne
    apply not_isOddPrime_of_indepNum_lt _ h
    rw [indepNum_graphPower_pathGraph, Fintype.card_fin]
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_five_three⟩
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_six_three⟩
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_seven_three⟩
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_nine_three⟩
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_ten_three⟩
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_thirteen_three⟩

/-- For `6 ≤ n`, the fourth power `(pathGraph n).graphPower 4` is odd prime if and only if
`n = 6` or `n = 7`. -/
theorem isOddPrime_graphPower_pathGraph_four_iff {n : ℕ} (hn : 6 ≤ n) :
    ((pathGraph n).graphPower 4).IsOddPrime ↔ n = 6 ∨ n = 7 := by
  constructor
  · intro h
    by_contra! hne
    apply not_isOddPrime_of_indepNum_lt _ h
    rw [indepNum_graphPower_pathGraph, Fintype.card_fin]
    omega
  · rintro (rfl | rfl)
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_six_four⟩
    · exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_seven_four⟩

/-- For `7 ≤ n`, the fifth power `(pathGraph n).graphPower 5` is odd prime if and only if
`n = 7`. -/
theorem isOddPrime_graphPower_pathGraph_five_iff {n : ℕ} (hn : 7 ≤ n) :
    ((pathGraph n).graphPower 5).IsOddPrime ↔ n = 7 := by
  constructor
  · intro h
    by_contra hne
    apply not_isOddPrime_of_indepNum_lt _ h
    rw [indepNum_graphPower_pathGraph, Fintype.card_fin]
    omega
  · rintro rfl
    exact isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_graphPower_pathGraph_seven_five⟩

/-- For `6 ≤ k` and `k + 2 ≤ n`, the path power `(pathGraph n).graphPower k` is not odd prime. -/
theorem not_isOddPrime_graphPower_pathGraph_of_six_le {n k : ℕ} (hk : 6 ≤ k) (hn : k + 2 ≤ n) :
    ¬ ((pathGraph n).graphPower k).IsOddPrime := by
  intro h
  have h5 : ((pathGraph n).graphPower 5).IsOddPrime :=
    h.of_le (graphPower_mono le_rfl (by omega : 5 ≤ k))
  have hn7 : n = 7 := (isOddPrime_graphPower_pathGraph_five_iff (by omega : 7 ≤ n)).mp h5
  omega

/-- For `3 ≤ k` and `k + 2 ≤ n`, the cycle power `(cycleGraph n).graphPower k` is not odd
prime. -/
theorem not_isOddPrime_graphPower_cycleGraph_of_three_le {n k : ℕ} (hk : 3 ≤ k)
    (hn : k + 2 ≤ n) : ¬ ((cycleGraph n).graphPower k).IsOddPrime := by
  apply not_isOddPrime_of_indepNum_lt
  rw [indepNum_graphPower_cycleGraph (by omega : k + 1 ≤ n), Fintype.card_fin]
  have hdiv : n / (k + 1) ≤ n / 4 :=
    Nat.div_le_div_left (by omega : 4 ≤ k + 1) (by omega : 0 < 4)
  omega

end HigherPowers

end Papers.arxiv_2208_08488
