module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Han, Dachuan Xu, Yicheng Xu, Ping Yang,
   "Approximate the individually fair k-center with outliers", arXiv:2201.04849,
   https://arxiv.org/abs/2201.04849. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04849.Greedy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Naive Algorithm (Algorithm 1) and Example 1

This module formalizes Section 2.2 ("An attempt") of Lu Han, Dachuan Xu, Yicheng Xu, and Ping
Yang, *Approximate the individually fair k-center with outliers* (`arXiv:2201.04849`,
`main.tex`, lines 239–352).

## Main definitions

* `IsAlg1Run`: specification of all valid outputs `(S, O, σ)` of Algorithm 1 (`main.tex:243-267`)
  under arbitrary tie-breaking.
* `alg1`: concrete functional realization of Algorithm 1.
* `Example1Point`: the 3-vertex metric space `{h, i, j}` of Example 1 (`main.tex:328-352`) for
  any `M > 1`, with `d(h, i) = d(h, j) = M` and `d(i, j) = 1`.
* `exH`, `exI`, `exJ`: the three vertices `h`, `i`, `j` of Example 1.
* `example1Alg1Sol`, `example1OptSol`: the bad Algorithm 1 output `({h}, ∅, σ₁)` and optimal
  solution `({i}, {h}, σ*)` on Example 1.

## Main results

* `isAlg1Run_alg1`: `alg1` satisfies `IsAlg1Run`.
* `obs1_alg1_neighborBall_card` (Observation 1, , `main.tex:272-274`).
* `obs2_alg1_other_neighbor_not_center` (Observation 2, , `main.tex:276-283`).
* `obs3_alg1_neighborBall_disjoint` (Observation 3, , `main.tex:284-290`).
* `lem1_alg1_feasible` (Lemma 1, , `main.tex:312-324`): every execution of
  Algorithm 1 outputs a feasible IFkCO solution.
* `alg1_ifkc_fairnessRatio_le_two`: every execution of Algorithm 1 achieves IFkC (`q = 0`)
  fairness ratio at most `2`.
* `example1_isAlg1Run_bad`, `example1_alg1_fairnessRatio`, `example1_opt_fairnessRatio`,
  `example1_isOptimal`, `example1_optFairnessRatio_eq_one`, `example1_alg1_ratio_gap`
  (Example 1, `main.tex:328-352`): Algorithm 1 can return a solution of fairness ratio `M` while
  `OPT = 1`, giving an arbitrarily large approximation ratio `M / 1 = M`.
-/

public section

namespace Papers.arxiv_2201_04849

open Finset

section Algorithm1

/-- `IsAlg1Run k sol` means that `sol = (S, O, σ)` is a valid output of Algorithm 1
(`main.tex:243-267`) under some valid tie-breaking of `arg min`: Step 1 discards `q`, Step 2
runs the greedy loop with `NR` and multiplier `2` until `P = ∅`, and Step 3 sets `O = ∅` with
nearest-center assignment `σ`. -/
def IsAlg1Run {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) (sol : Solution V) : Prop :=
  ∃ L : List V,
    IsGreedyTrace (neighborhoodRadius k) 2 L ∅ ∧
    sol.centers = @List.toFinset V (Classical.decEq V) L ∧
    sol.outliers = ∅ ∧
    IsNearestAssign sol.centers sol.outliers sol.assign

/-- Concrete functional realization of Algorithm 1 (`main.tex:243-267`). -/
noncomputable def alg1 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) : Solution V :=
  let res := greedyLoop (neighborhoodRadius (V := V) k) 2 (by norm_num)
    (neighborhoodRadius_nonneg k) none
  let S : Finset V := @List.toFinset V (Classical.decEq V) res.1
  mkNearestSolution S ∅ fun ⟨i, _⟩ => by
    have htr := isGreedyTrace_greedyLoop (neighborhoodRadius (V := V) k) 2 (by norm_num)
      (neighborhoodRadius_nonneg k) none
    have hemp := greedyLoop_none_rem_empty (neighborhoodRadius (V := V) k) 2 (by norm_num)
      (neighborhoodRadius_nonneg k)
    rw [hemp] at htr
    have hne : res.1 ≠ [] := htr.centers_nonempty_of_not_mem ⟨i, Finset.notMem_empty i⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil res.1 hne
    exact ⟨s, (@List.mem_toFinset V (Classical.decEq V) res.1 s).2 hs⟩

/-- The concrete function `alg1` satisfies the specification `IsAlg1Run`. -/
theorem isAlg1Run_alg1 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V] (k : ℕ) :
    IsAlg1Run k (alg1 V k) := by
  let res := greedyLoop (neighborhoodRadius (V := V) k) 2 (by norm_num)
    (neighborhoodRadius_nonneg k) none
  have htr := isGreedyTrace_greedyLoop (neighborhoodRadius (V := V) k) 2 (by norm_num)
    (neighborhoodRadius_nonneg k) none
  have hemp := greedyLoop_none_rem_empty (neighborhoodRadius (V := V) k) 2 (by norm_num)
    (neighborhoodRadius_nonneg k)
  rw [hemp] at htr
  unfold alg1
  refine ⟨res.1, htr, ?_, ?_, ?_⟩
  · exact mkNearestSolution_centers _ _ _
  · exact mkNearestSolution_outliers _ _ _
  · rw [mkNearestSolution_centers, mkNearestSolution_outliers]
    exact isNearestAssign_mkNearestSolution _ _ _

/-- **Observation 1** (, `main.tex:272-274`): for any vertex `s ∈ V` (in particular,
any center `s ∈ S` selected by Algorithm 1), its neighboring vertex set `V(s, NR(s))` contains
at least `n / k` vertices. -/
theorem obs1_alg1_neighborBall_card {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k : ℕ} (hk : 0 < k) (s : V) :
    (Fintype.card V : ℝ) / (k : ℝ) ≤ ((neighborBall s (neighborhoodRadius k s)).card : ℝ) :=
  card_div_le_card_neighborBall hk s

/-- **Observation 2** (, `main.tex:276-283`): if a vertex `s` is selected as a center
by Algorithm 1, no other vertex in its neighboring vertex set `V(s, NR(s))` can be a center. -/
theorem obs2_alg1_other_neighbor_not_center {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} {sol : Solution V} (hrun : IsAlg1Run k sol)
    {s i : V} (hs : s ∈ sol.centers) (hi : i ∈ neighborBall s (neighborhoodRadius k s))
    (hne : i ≠ s) : i ∉ sol.centers := by
  classical
  obtain ⟨L, htr, hS, -, -⟩ := hrun
  rw [hS] at hs ⊢
  rw [List.mem_toFinset] at hs ⊢
  exact htr.other_neighbor_not_mem_centers le_rfl (neighborhoodRadius_nonneg k) hs hi hne

/-- **Observation 3** (, `main.tex:284-290`): for any two distinct centers `s, s' ∈ S`
selected by Algorithm 1, their neighboring vertex sets `V(s, NR(s))` and `V(s', NR(s'))` are
disjoint. -/
theorem obs3_alg1_neighborBall_disjoint {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} {sol : Solution V} (hrun : IsAlg1Run k sol)
    {s s' : V} (hs : s ∈ sol.centers) (hs' : s' ∈ sol.centers) (hne : s ≠ s') :
    Disjoint (neighborBall s (neighborhoodRadius k s))
      (neighborBall s' (neighborhoodRadius k s')) := by
  classical
  obtain ⟨L, htr, hS, -, -⟩ := hrun
  rw [hS] at hs hs'
  exact htr.disjoint_neighborBall le_rfl (neighborhoodRadius_nonneg k)
    (List.mem_toFinset.1 hs) (List.mem_toFinset.1 hs') hne

/-- **Lemma 1** (, `main.tex:312-324`): Algorithm 1 outputs a feasible solution
`(S, O, σ)` (`|S| ≤ k` and `|O| ≤ q`) for any IFkCO instance with `0 < k`. -/
theorem lem1_alg1_feasible {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k : ℕ} {sol : Solution V} (hrun : IsAlg1Run k sol) (hk : 0 < k) (q : ℕ) :
    sol.IsFeasible k q := by
  classical
  obtain ⟨L, htr, hS, hO, -⟩ := hrun
  rw [Solution.isFeasible_iff]
  refine ⟨?_, ?_⟩
  · have hpack := htr.sum_card_neighborBall_le_card_compl le_rfl (neighborhoodRadius_nonneg k)
    rw [Finset.sdiff_empty, Finset.card_univ] at hpack
    have hlow : L.toFinset.card * outlierRank (Fintype.card V) k 0 ≤
        ∑ s ∈ L.toFinset, (neighborBall s (neighborhoodRadius k s)).card := by
      calc L.toFinset.card * outlierRank (Fintype.card V) k 0
        _ = ∑ _s ∈ L.toFinset, outlierRank (Fintype.card V) k 0 := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ L.toFinset, (neighborBall s (neighborhoodRadius k s)).card :=
              Finset.sum_le_sum fun s _ => by
                rw [neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
                exact outlierRank_le_card_neighborBall hk Fintype.card_pos s
    have hmul : L.toFinset.card * outlierRank (Fintype.card V) k 0 ≤ Fintype.card V :=
      hlow.trans hpack
    have hrank : Fintype.card V ≤ k * outlierRank (Fintype.card V) k 0 := by
      simpa only [Nat.sub_zero] using sub_le_mul_outlierRank (n := Fintype.card V) (q := 0) hk
    have hkmul : L.toFinset.card * Fintype.card V ≤ k * Fintype.card V := by
      calc L.toFinset.card * Fintype.card V
        _ ≤ L.toFinset.card * (k * outlierRank (Fintype.card V) k 0) :=
              Nat.mul_le_mul_left _ hrank
        _ = k * (L.toFinset.card * outlierRank (Fintype.card V) k 0) := by
              rw [Nat.mul_left_comm]
        _ ≤ k * Fintype.card V := Nat.mul_le_mul_left _ hmul
    have hle : L.toFinset.card ≤ k := Nat.le_of_mul_le_mul_right hkmul Fintype.card_pos
    simpa only [hS] using hle
  · simp only [hO, Finset.card_empty, Nat.zero_le]

/-- Every execution of Algorithm 1 sets `O = ∅`. -/
theorem IsAlg1Run.outliers_eq_empty {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k : ℕ} {sol : Solution V} (hrun : IsAlg1Run k sol) : sol.outliers = ∅ := by
  obtain ⟨_, _, _, hO, _⟩ := hrun
  exact hO

/-- Every execution of Algorithm 1 assigns every vertex within distance `2 * NR(i)`. -/
theorem IsAlg1Run.dist_le_two_mul_radius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} {sol : Solution V} (hrun : IsAlg1Run k sol) (i : V) :
    dist (sol.assign i) i ≤ 2 * neighborhoodRadius k i := by
  classical
  obtain ⟨L, htr, hS, hO, hassign⟩ := hrun
  have hi : i ∉ sol.outliers := by rw [hO]; exact Finset.notMem_empty i
  obtain ⟨s, hsL, hdist⟩ := htr.exists_center_dist_le (Finset.notMem_empty i)
  have hsS : s ∈ sol.centers := by
    rw [hS]
    exact List.mem_toFinset.2 hsL
  have hmin : dist i (sol.assign i) ≤ dist i s := hassign.le hi hsS
  rw [dist_comm] at hmin
  exact hmin.trans hdist

/-- Every execution of Algorithm 1 achieves IFkC (`q = 0`) fairness ratio at most `2`. -/
theorem alg1_ifkc_fairnessRatio_le_two {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} {sol : Solution V} (hrun : IsAlg1Run k sol) :
    fairnessRatio k 0 sol ≤ 2 := by
  refine fairnessRatio_le_of_dist_le (by norm_num) fun i _ => ?_
  rw [← neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
  exact hrun.dist_le_two_mul_radius i

end Algorithm1

section Example1

/-- The three-point vertex set `{h, i, j}` of Example 1 (`main.tex:328-352`), parameterized by
`M > 1` so that its metric space structure depends directly on `M`. -/
@[ext]
structure Example1Point (M : ℝ) (hM : 1 < M) where
  /-- Index in `Fin 3` (`0 = h`, `1 = i`, `2 = j`). -/
  idx : Fin 3

/-- Decidable equality on `Example1Point M hM`. -/
instance instDecidableEqExample1Point (M : ℝ) (hM : 1 < M) :
    DecidableEq (Example1Point M hM) := fun a b =>
  decidable_of_iff (a.idx = b.idx)
    ⟨fun h => Example1Point.ext h, fun h => congrArg Example1Point.idx h⟩

/-- The isolated vertex `h` of Example 1 (`main.tex:328`). -/
def exH (M : ℝ) (hM : 1 < M) : Example1Point M hM := ⟨0⟩

/-- The clustered vertex `i` of Example 1 (`main.tex:328`). -/
def exI (M : ℝ) (hM : 1 < M) : Example1Point M hM := ⟨1⟩

/-- The clustered vertex `j` of Example 1 (`main.tex:328`). -/
def exJ (M : ℝ) (hM : 1 < M) : Example1Point M hM := ⟨2⟩

/-- Equivalence between `Example1Point M hM` and `Fin 3`. -/
def example1Equiv (M : ℝ) (hM : 1 < M) : Example1Point M hM ≃ Fin 3 where
  toFun := Example1Point.idx
  invFun := Example1Point.mk
  left_inv := fun v => by cases v; rfl
  right_inv := fun _ => rfl

/-- `Example1Point M hM` is finite. -/
instance instFintypeExample1Point (M : ℝ) (hM : 1 < M) : Fintype (Example1Point M hM) :=
  Fintype.ofEquiv (Fin 3) (example1Equiv M hM).symm

/-- `Example1Point M hM` is nonempty. -/
instance instNonemptyExample1Point (M : ℝ) (hM : 1 < M) : Nonempty (Example1Point M hM) :=
  ⟨exH M hM⟩

/-- The cardinality of `Example1Point M hM` is `3`. -/
theorem card_example1Point (M : ℝ) (hM : 1 < M) :
    Fintype.card (Example1Point M hM) = 3 := by
  rw [Fintype.card_congr (example1Equiv M hM), Fintype.card_fin]

/-- Exhaustive trichotomy for vertices of `Example1Point M hM`. -/
theorem example1Point_eq (M : ℝ) (hM : 1 < M) (v : Example1Point M hM) :
    v = exH M hM ∨ v = exI M hM ∨ v = exJ M hM := by
  rcases v with ⟨idx⟩
  fin_cases idx
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- `exH`, `exI`, `exJ` are pairwise distinct. -/
theorem exH_ne_exI (M : ℝ) (hM : 1 < M) : exH M hM ≠ exI M hM := by
  intro h
  have := congrArg Example1Point.idx h
  simp only [exH, exI] at this
  exact absurd this (by decide)

/-- `exH ≠ exJ`. -/
theorem exH_ne_exJ (M : ℝ) (hM : 1 < M) : exH M hM ≠ exJ M hM := by
  intro h
  have := congrArg Example1Point.idx h
  simp only [exH, exJ] at this
  exact absurd this (by decide)

/-- `exI ≠ exJ`. -/
theorem exI_ne_exJ (M : ℝ) (hM : 1 < M) : exI M hM ≠ exJ M hM := by
  intro h
  have := congrArg Example1Point.idx h
  simp only [exI, exJ] at this
  exact absurd this (by decide)

/-- Pairwise distance matrix for Example 1 (`main.tex:328`): `d(h, i) = d(h, j) = M` and
`d(i, j) = 1`. -/
def example1Dist (M : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 0, 1 => M
  | 1, 0 => M
  | 0, 2 => M
  | 2, 0 => M
  | 1, 2 => 1
  | 2, 1 => 1

/-- The metric space on `{h, i, j}` from Example 1 (`main.tex:328`), with `d(h, i) = d(h, j) = M`
and `d(i, j) = 1` for `M > 1`. -/
noncomputable instance instMetricSpaceExample1Point (M : ℝ) (hM : 1 < M) :
    MetricSpace (Example1Point M hM) where
  dist x y := example1Dist M x.idx y.idx
  dist_self x := by
    rcases x with ⟨i⟩
    fin_cases i <;> rfl
  dist_comm x y := by
    rcases x with ⟨i⟩
    rcases y with ⟨j⟩
    fin_cases i <;> fin_cases j <;> rfl
  dist_triangle x y z := by
    rcases x with ⟨i⟩
    rcases y with ⟨j⟩
    rcases z with ⟨l⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [example1Dist] <;> linarith
  eq_of_dist_eq_zero {x y} hxy := by
    rcases x with ⟨i⟩
    rcases y with ⟨j⟩
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (change example1Dist M _ _ = 0 at hxy; simp only [example1Dist] at hxy; linarith)

/-- Distance between `h` and `i` in Example 1 is `M`. -/
@[simp]
theorem example1_dist_h_i (M : ℝ) (hM : 1 < M) : dist (exH M hM) (exI M hM) = M := by
  change example1Dist M 0 1 = M
  rfl

/-- Distance between `h` and `j` in Example 1 is `M`. -/
@[simp]
theorem example1_dist_h_j (M : ℝ) (hM : 1 < M) : dist (exH M hM) (exJ M hM) = M := by
  change example1Dist M 0 2 = M
  rfl

/-- Distance between `i` and `j` in Example 1 is `1`. -/
@[simp]
theorem example1_dist_i_j (M : ℝ) (hM : 1 < M) : dist (exI M hM) (exJ M hM) = 1 := by
  change example1Dist M 1 2 = 1
  rfl

/-- In Example 1 (`k = 1`, `n = 3`), every vertex has IFkC neighborhood radius `NR(v) = M`. -/
theorem example1_neighborhoodRadius (M : ℝ) (hM : 1 < M) (v : Example1Point M hM) :
    neighborhoodRadius 1 v = M := by
  have hcard : Fintype.card (Example1Point M hM) = 3 := card_example1Point M hM
  have hrank : outlierRank (Fintype.card (Example1Point M hM)) 1 0 = 3 := by
    rw [hcard, outlierRank_one_right]
  refine le_antisymm ?_ ?_
  · rw [neighborhoodRadius_le_iff Nat.one_pos, hrank]
    have hall : neighborBall v M = Finset.univ := by
      ext w
      simp only [mem_neighborBall, Finset.mem_univ, iff_true]
      rcases example1Point_eq M hM v with rfl | rfl | rfl <;>
        rcases example1Point_eq M hM w with rfl | rfl | rfl <;>
        simp only [dist_self, dist_comm, example1_dist_h_i, example1_dist_h_j,
          example1_dist_i_j] <;> linarith
    rw [hall, Finset.card_univ, hcard]
  · by_contra hlt
    push Not at hlt
    have h3 : 3 ≤ (neighborBall v (neighborhoodRadius 1 v)).card := by
      simpa only [hrank] using (neighborhoodRadius_le_iff Nat.one_pos v _).1 le_rfl
    have hall : neighborBall v (neighborhoodRadius 1 v) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hle' := Finset.card_le_univ (neighborBall v (neighborhoodRadius 1 v))
      omega
    rcases example1Point_eq M hM v with rfl | rfl | rfl
    · have hi : exI M hM ∈ neighborBall (exH M hM) (neighborhoodRadius 1 (exH M hM)) := by
        rw [hall]; exact Finset.mem_univ _
      have hd := mem_neighborBall.1 hi
      rw [example1_dist_h_i] at hd
      linarith
    · have hh : exH M hM ∈ neighborBall (exI M hM) (neighborhoodRadius 1 (exI M hM)) := by
        rw [hall]; exact Finset.mem_univ _
      have hd := mem_neighborBall.1 hh
      rw [dist_comm, example1_dist_h_i] at hd
      linarith
    · have hh : exH M hM ∈ neighborBall (exJ M hM) (neighborhoodRadius 1 (exJ M hM)) := by
        rw [hall]; exact Finset.mem_univ _
      have hd := mem_neighborBall.1 hh
      rw [dist_comm, example1_dist_h_j] at hd
      linarith

private theorem example1_outlierNeighborhoodRadius_eq {M : ℝ} {hM : 1 < M}
    {v u : Example1Point M hM} {r : ℝ} (hr : 0 ≤ r) (hvu : v ≠ u) (hdu : dist v u ≤ r)
    (hother : ∀ w : Example1Point M hM, dist v w < r → w = v) :
    outlierNeighborhoodRadius 1 1 v = r := by
  have hcard : Fintype.card (Example1Point M hM) = 3 := card_example1Point M hM
  have hq : 1 < Fintype.card (Example1Point M hM) := by omega
  have hrank : outlierRank (Fintype.card (Example1Point M hM)) 1 1 = 2 := by
    rw [hcard, outlierRank_one_right]
  refine le_antisymm ?_ ?_
  · rw [outlierNeighborhoodRadius_le_iff Nat.one_pos hq, hrank]
    have hsub : ({v, u} : Finset (Example1Point M hM)) ⊆ neighborBall v r := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborBall]
      rcases hw with rfl | rfl
      · simpa only [dist_self] using hr
      · exact hdu
    exact (Finset.card_pair hvu) ▸ Finset.card_le_card hsub
  · by_contra hlt
    push Not at hlt
    have h2 : 2 ≤ (neighborBall v (outlierNeighborhoodRadius 1 1 v)).card := by
      simpa only [hrank] using (outlierNeighborhoodRadius_le_iff Nat.one_pos hq v _).1 le_rfl
    have hsub : neighborBall v (outlierNeighborhoodRadius 1 1 v) ⊆ {v} := fun w hw =>
      Finset.mem_singleton.2 (hother w ((mem_neighborBall.1 hw).trans_lt hlt))
    have hle1 : (neighborBall v (outlierNeighborhoodRadius 1 1 v)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
    omega

/-- In Example 1 (`k = 1`, `q = 1`), `NR_1(h) = M`. -/
theorem example1_outlierNeighborhoodRadius_h (M : ℝ) (hM : 1 < M) :
    outlierNeighborhoodRadius 1 1 (exH M hM) = M := by
  refine example1_outlierNeighborhoodRadius_eq (u := exI M hM) (by linarith) (exH_ne_exI M hM)
    (by simp only [example1_dist_h_i, le_refl]) fun w hw => ?_
  rcases example1Point_eq M hM w with rfl | rfl | rfl
  · rfl
  · rw [example1_dist_h_i] at hw; linarith
  · rw [example1_dist_h_j] at hw; linarith

/-- In Example 1 (`k = 1`, `q = 1`), `NR_1(i) = 1`. -/
theorem example1_outlierNeighborhoodRadius_i (M : ℝ) (hM : 1 < M) :
    outlierNeighborhoodRadius 1 1 (exI M hM) = 1 := by
  refine example1_outlierNeighborhoodRadius_eq (u := exJ M hM) (by norm_num) (exI_ne_exJ M hM)
    (by simp only [example1_dist_i_j, le_refl]) fun w hw => ?_
  rcases example1Point_eq M hM w with rfl | rfl | rfl
  · rw [dist_comm, example1_dist_h_i] at hw; linarith
  · rfl
  · rw [example1_dist_i_j] at hw; linarith

/-- In Example 1 (`k = 1`, `q = 1`), `NR_1(j) = 1`. -/
theorem example1_outlierNeighborhoodRadius_j (M : ℝ) (hM : 1 < M) :
    outlierNeighborhoodRadius 1 1 (exJ M hM) = 1 := by
  refine example1_outlierNeighborhoodRadius_eq (u := exI M hM) (by norm_num)
    (exI_ne_exJ M hM).symm (by rw [dist_comm, example1_dist_i_j]) fun w hw => ?_
  rcases example1Point_eq M hM w with rfl | rfl | rfl
  · rw [dist_comm, example1_dist_h_j] at hw; linarith
  · rw [dist_comm, example1_dist_i_j] at hw; linarith
  · rfl

/-- The poor solution `({h}, ∅, σ₁)` that Algorithm 1 may output on Example 1 (`main.tex:330`). -/
def example1Alg1Sol (M : ℝ) (hM : 1 < M) : Solution (Example1Point M hM) where
  centers := {exH M hM}
  outliers := ∅
  assign := fun _ ↦ exH M hM
  assign_mem := fun _ _ => Finset.mem_singleton_self _

/-- The optimal solution `({i}, {h}, σ*)` for Example 1 (`main.tex:341`). -/
def example1OptSol (M : ℝ) (hM : 1 < M) : Solution (Example1Point M hM) where
  centers := {exI M hM}
  outliers := {exH M hM}
  assign := fun _ ↦ exI M hM
  assign_mem := fun _ _ => Finset.mem_singleton_self _

/-- **Example 1** (`main.tex:330`): `({h}, ∅, σ₁)` is a valid output of Algorithm 1. -/
theorem example1_isAlg1Run_bad (M : ℝ) (hM : 1 < M) :
    IsAlg1Run 1 (example1Alg1Sol M hM) := by
  refine ⟨[exH M hM], ?_, ?_, rfl, ?_⟩
  · have htr : IsGreedyTrace (neighborhoodRadius 1) 2 ([] ++ [exH M hM]) (∅ : Finset _) :=
      IsGreedyTrace.init.step (Finset.mem_univ (exH M hM))
        (fun v _ => by
          rw [example1_neighborhoodRadius M hM (exH M hM), example1_neighborhoodRadius M hM v])
        (fun v => by
          simp only [Finset.notMem_empty, Finset.mem_univ, true_and, false_iff, not_lt]
          rw [example1_neighborhoodRadius M hM v]
          rcases example1Point_eq M hM v with rfl | rfl | rfl <;>
            simp only [dist_self, dist_comm, example1_dist_h_i, example1_dist_h_j] <;>
            linarith)
    exact htr
  · ext v
    simp only [example1Alg1Sol, Finset.mem_singleton, List.mem_toFinset, List.mem_singleton]
  · rw [isNearestAssign_iff]
    intro v _
    refine ⟨Finset.mem_singleton_self _, fun c hc => ?_⟩
    simp only [example1Alg1Sol, Finset.mem_singleton] at hc ⊢
    rw [hc]

/-- **Example 1** (`main.tex:331-340`): `α({h}, ∅, σ₁) = M`. -/
theorem example1_alg1_fairnessRatio (M : ℝ) (hM : 1 < M) :
    fairnessRatio 1 1 (example1Alg1Sol M hM) = M := by
  refine le_antisymm ?_ ?_
  · rw [fairnessRatio_le_iff ⟨exI M hM, Finset.notMem_empty (exI M hM)⟩]
    intro v _
    rcases example1Point_eq M hM v with rfl | rfl | rfl
    · simp only [example1Alg1Sol, dist_self, zero_div]
      linarith
    · simp only [example1Alg1Sol, example1_dist_h_i, example1_outlierNeighborhoodRadius_i, div_one,
        le_refl]
    · simp only [example1Alg1Sol, example1_dist_h_j, example1_outlierNeighborhoodRadius_j, div_one,
        le_refl]
  · have h := div_outlierNeighborhoodRadius_le_fairnessRatio (k := 1) (q := 1)
      (sol := example1Alg1Sol M hM) (i := exI M hM) (Finset.notMem_empty (exI M hM))
    simpa only [example1Alg1Sol, example1_dist_h_i, example1_outlierNeighborhoodRadius_i, div_one]
      using h

/-- **Example 1** (`main.tex:342-350`): `α({i}, {h}, σ*) = 1`. -/
theorem example1_opt_fairnessRatio (M : ℝ) (hM : 1 < M) :
    fairnessRatio 1 1 (example1OptSol M hM) = 1 := by
  have hj : exJ M hM ∉ (example1OptSol M hM).outliers := by
    simp only [example1OptSol, Finset.mem_singleton]
    exact (exH_ne_exJ M hM).symm
  refine le_antisymm ?_ ?_
  · rw [fairnessRatio_le_iff ⟨exJ M hM, hj⟩]
    intro v hv
    rcases example1Point_eq M hM v with rfl | rfl | rfl
    · exact (hv (Finset.mem_singleton_self _)).elim
    · simp only [example1OptSol, dist_self, zero_div]
      norm_num
    · simp only [example1OptSol, example1_dist_i_j, example1_outlierNeighborhoodRadius_j, div_one,
        le_refl]
  · have h := div_outlierNeighborhoodRadius_le_fairnessRatio (k := 1) (q := 1)
      (sol := example1OptSol M hM) (i := exJ M hM) hj
    simpa only [example1OptSol, example1_dist_i_j, example1_outlierNeighborhoodRadius_j, div_one]
      using h

/-- **Example 1** (`main.tex:341`): `({i}, {h}, σ*)` is an optimal solution for `k = 1, q = 1`. -/
theorem example1_isOptimal (M : ℝ) (hM : 1 < M) :
    IsOptimal 1 1 (example1OptSol M hM) := by
  rw [isOptimal_iff]
  refine ⟨(Solution.isFeasible_iff _ _ _).2
    ⟨by simp only [example1OptSol, Finset.card_singleton, le_refl],
      by simp only [example1OptSol, Finset.card_singleton, le_refl]⟩, fun sol hfeas => ?_⟩
  rw [example1_opt_fairnessRatio M hM]
  have hcard : Fintype.card (Example1Point M hM) = 3 := card_example1Point M hM
  have hserv_ge : 2 ≤ sol.served.card := by
    have := sol.sub_le_card_served hfeas
    omega
  obtain ⟨c, hc⟩ := sol.centers_nonempty hfeas (by omega)
  have hS_sub : sol.centers = {c} := by
    have hcard1 : sol.centers.card = 1 := by
      have hpos : 0 < sol.centers.card := Finset.card_pos.2 ⟨c, hc⟩
      have hle : sol.centers.card ≤ 1 := (Solution.isFeasible_iff _ _ _).1 hfeas |>.1
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
    rw [hx] at hc
    rw [← Finset.mem_singleton.1 hc] at hx
    exact hx
  have hassign_c : ∀ v, v ∉ sol.outliers → sol.assign v = c := fun v hv => by
    have hmem := sol.assign_mem v hv
    rw [hS_sub, Finset.mem_singleton] at hmem
    exact hmem
  have hex : ∃ v : Example1Point M hM, v ∉ sol.outliers ∧ v ≠ c := by
    by_contra hall
    push Not at hall
    have hsub : sol.served ⊆ {c} := fun v hv =>
      Finset.mem_singleton.2 (hall v (Solution.mem_served.1 hv))
    have hle1 : sol.served.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
    omega
  obtain ⟨v, hv, hvc⟩ := hex
  have hbound := div_outlierNeighborhoodRadius_le_fairnessRatio (k := 1) (q := 1) (sol := sol) hv
  rw [hassign_c v hv] at hbound
  have hge1 : (1 : ℝ) ≤ dist c v / outlierNeighborhoodRadius 1 1 v := by
    rcases example1Point_eq M hM c with rfl | rfl | rfl <;>
      rcases example1Point_eq M hM v with rfl | rfl | rfl <;>
      try exact (hvc rfl).elim
    · simp only [example1_dist_h_i, example1_outlierNeighborhoodRadius_i, div_one]; linarith
    · simp only [example1_dist_h_j, example1_outlierNeighborhoodRadius_j, div_one]; linarith
    · rw [dist_comm, example1_dist_h_i, example1_outlierNeighborhoodRadius_h,
        div_self (by linarith)]
    · simp only [example1_dist_i_j, example1_outlierNeighborhoodRadius_j, div_one, le_refl]
    · rw [dist_comm, example1_dist_h_j, example1_outlierNeighborhoodRadius_h,
        div_self (by linarith)]
    · rw [dist_comm, example1_dist_i_j, example1_outlierNeighborhoodRadius_i, div_one]
  exact hge1.trans hbound

/-- **Example 1**: `OPT = 1`. -/
theorem example1_optFairnessRatio_eq_one (M : ℝ) (hM : 1 < M) :
    optFairnessRatio (Example1Point M hM) 1 1 = 1 := by
  rw [← (example1_isOptimal M hM).fairnessRatio_eq_opt, example1_opt_fairnessRatio M hM]

/-- **Example 1** (`main.tex:351`): the ratio between Algorithm 1's output and the optimum equals
`M`, showing Algorithm 1 can be arbitrarily far from optimal. -/
theorem example1_alg1_ratio_gap (M : ℝ) (hM : 1 < M) :
    fairnessRatio 1 1 (example1Alg1Sol M hM) / optFairnessRatio (Example1Point M hM) 1 1 = M := by
  rw [example1_alg1_fairnessRatio M hM, example1_optFairnessRatio_eq_one M hM, div_one]

end Example1

end Papers.arxiv_2201_04849
