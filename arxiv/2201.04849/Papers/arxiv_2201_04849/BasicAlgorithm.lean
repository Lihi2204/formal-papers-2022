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

public import Papers.arxiv_2201_04849.NaiveAlgorithm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Basic 4-Approximation Algorithm (Algorithm 2) and Lower Bound

This module formalizes Section 3.1 ("A basic algorithm") of Lu Han, Dachuan Xu, Yicheng Xu, and
Ping Yang, *Approximate the individually fair k-center with outliers* (`arXiv:2201.04849`,
`main.tex`, lines 367–494).

## Main definitions

* `IsParamBasicRun`, `paramBasicAlg`: parameterized version of Algorithm 2 with threshold
  multiplier `β` (used at `β = 2` in Algorithm 2 and across `β ∈ [1, 2]` in Algorithm 3).
* `IsAlg2Run`, `alg2`: specification (under arbitrary tie-breaking) and concrete functional
  realization of Algorithm 2 (`main.tex:372-398`).

## Main results

* `isParamBasicRun_paramBasicAlg`, `isAlg2Run_alg2`: the concrete algorithms satisfy their
  relational specifications.
* `obs4_alg2_neighborBall_card` (Observation 4, , `main.tex:403-405`).
* `obs5_alg2_other_neighbor_not_center` (Observation 5, , `main.tex:407-414`).
* `obs6_alg2_neighborBall_disjoint` (Observation 6, , `main.tex:415-421`).
* `lem2_alg2_feasible` (Lemma 2, , `main.tex:426-437`): Algorithm 2 outputs a
  feasible solution.
* `lem3_alg2_dist_le_two_mul`, `lem3_alg2_fairnessRatio_le_two` (Lemma 3, ,
  `main.tex:442-459`): `α(S, O, σ) ≤ 2`.
* `lem4_exists_radius_le_two_mul_dist`, `lem4_feasible_fairnessRatio_ge_half_of_radius_pos`,
  `lem4_opt_fairnessRatio_ge_half_of_radius_pos`, `lem4_opt_fairnessRatio_ge_half`
  (Lemma 4, , `main.tex:462-485`): `OPT ≥ 1/2`.
* `thm1_alg2_four_approx_of_radius_pos`, `thm1_alg2_four_approx`,
  `thm1_alg2_four_approx_concrete` (Theorem 1, first , `main.tex:489-491`):
  Algorithm 2 is a 4-approximation algorithm for IFkCO.
* `example1_alg2_optimal_no_outliers` (Example 1 remark, `main.tex:493`): every Algorithm 2
  execution on Example 1 selects `i` or `j` and outputs an optimal solution (`OPT = 1`), while
  removing `h` from `P` so `O = ∅` (rather than `O = {h}`).
-/

public section

namespace Papers.arxiv_2201_04849

open Finset

section ParamBasic

/-- `IsParamBasicRun k q β sol` specifies the parameterized basic algorithm with threshold
multiplier `β`: run the greedy loop with `NR_q`, multiplier `β`, and budget `|S| < k`, then
set `O := P` and assign each served vertex `i ∉ O` to a nearest center in `S`. -/
def IsParamBasicRun {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (β : ℝ) (sol : Solution V) : Prop :=
  ∃ (L : List V) (P : Finset V),
    IsGreedyTrace (outlierNeighborhoodRadius k q) β L P ∧
    L.length ≤ k ∧
    (P = ∅ ∨ L.length = k) ∧
    sol.centers = @List.toFinset V (Classical.decEq V) L ∧
    sol.outliers = P ∧
    IsNearestAssign sol.centers sol.outliers sol.assign

/-- Concrete functional realization of the parameterized basic algorithm with multiplier `β ≥ 0`. -/
noncomputable def paramBasicAlg (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Solution V :=
  let res := greedyLoop (outlierNeighborhoodRadius (V := V) k q) β hβ
    (outlierNeighborhoodRadius_nonneg k q) (some k)
  let S : Finset V := @List.toFinset V (Classical.decEq V) res.1
  mkNearestSolution S res.2 fun ⟨i, hi⟩ => by
    have htr := isGreedyTrace_greedyLoop (outlierNeighborhoodRadius (V := V) k q) β hβ
      (outlierNeighborhoodRadius_nonneg k q) (some k)
    have hne : res.1 ≠ [] := htr.centers_nonempty_of_not_mem ⟨i, hi⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil res.1 hne
    exact ⟨s, (@List.mem_toFinset V (Classical.decEq V) res.1 s).2 hs⟩

/-- `paramBasicAlg` always satisfies `IsParamBasicRun`. -/
theorem isParamBasicRun_paramBasicAlg (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    IsParamBasicRun k q β (paramBasicAlg V k q β hβ) := by
  let res := greedyLoop (outlierNeighborhoodRadius (V := V) k q) β hβ
    (outlierNeighborhoodRadius_nonneg k q) (some k)
  have htr := isGreedyTrace_greedyLoop (outlierNeighborhoodRadius (V := V) k q) β hβ
    (outlierNeighborhoodRadius_nonneg k q) (some k)
  have hstop := greedyLoop_some_stop (outlierNeighborhoodRadius (V := V) k q) β hβ
    (outlierNeighborhoodRadius_nonneg k q) k
  unfold paramBasicAlg
  refine ⟨res.1, res.2, htr, hstop.1, hstop.2, ?_, ?_, ?_⟩
  · exact mkNearestSolution_centers _ _ _
  · exact mkNearestSolution_outliers _ _ _
  · rw [mkNearestSolution_centers, mkNearestSolution_outliers]
    exact isNearestAssign_mkNearestSolution _ _ _

/-- Every parameterized basic run selects at most `k` centers. -/
theorem IsParamBasicRun.card_centers_le {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {β : ℝ} {sol : Solution V} (hrun : IsParamBasicRun k q β sol) :
    sol.centers.card ≤ k := by
  classical
  obtain ⟨L, -, -, hlen, -, hS, -, -⟩ := hrun
  rw [hS]
  exact (List.toFinset_card_le L).trans hlen

/-- Every parameterized basic run assigns each served vertex within distance `β * NR_q(i)`. -/
theorem IsParamBasicRun.dist_le_mul_radius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} {β : ℝ} {sol : Solution V}
    (hrun : IsParamBasicRun k q β sol) {i : V} (hi : i ∉ sol.outliers) :
    dist (sol.assign i) i ≤ β * outlierNeighborhoodRadius k q i := by
  classical
  obtain ⟨L, P, htr, -, -, hS, hO, hassign⟩ := hrun
  have hiP : i ∉ P := by rwa [← hO]
  obtain ⟨s, hsL, hdist⟩ := htr.exists_center_dist_le hiP
  have hsS : s ∈ sol.centers := by
    rw [hS]
    exact List.mem_toFinset.2 hsL
  have hmin : dist i (sol.assign i) ≤ dist i s := hassign.le hi hsS
  rw [dist_comm] at hmin
  exact hmin.trans hdist

/-- Every parameterized basic run with `0 ≤ β` has fairness ratio at most `β`. -/
theorem IsParamBasicRun.fairnessRatio_le {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} {β : ℝ} (hβ : 0 ≤ β) {sol : Solution V}
    (hrun : IsParamBasicRun k q β sol) :
    fairnessRatio k q sol ≤ β :=
  fairnessRatio_le_of_dist_le hβ fun _ hi => hrun.dist_le_mul_radius hi

end ParamBasic

section Algorithm2

/-- `IsAlg2Run k q sol` means that `sol = (S, O, σ)` is a valid output of Algorithm 2
(`main.tex:372-398`) under arbitrary tie-breaking, i.e., `IsParamBasicRun k q 2 sol`. -/
def IsAlg2Run {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (sol : Solution V) : Prop :=
  IsParamBasicRun k q 2 sol

/-- Characterization of `IsAlg2Run` as `IsParamBasicRun` at `β = 2`. -/
theorem isAlg2Run_iff_isParamBasicRun {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} :
    IsAlg2Run k q sol ↔ IsParamBasicRun k q 2 sol := Iff.rfl

/-- Concrete functional realization of Algorithm 2 (`main.tex:372-398`). -/
noncomputable def alg2 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) : Solution V :=
  paramBasicAlg V k q 2 (by norm_num)

/-- The concrete function `alg2` satisfies `IsAlg2Run`. -/
theorem isAlg2Run_alg2 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V] (k q : ℕ) :
    IsAlg2Run k q (alg2 V k q) :=
  isParamBasicRun_paramBasicAlg V k q 2 (by norm_num)

/-- **Observation 4** (, `main.tex:403-405`): for any vertex `s ∈ V` (in particular,
any center `s ∈ S` selected by Algorithm 2), its outlier-related neighboring vertex set
`V(s, NR_q(s))` contains at least `(n - q) / k` vertices. -/
theorem obs4_alg2_neighborBall_card {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V) (s : V) :
    ((Fintype.card V : ℝ) - (q : ℝ)) / (k : ℝ) ≤
      ((neighborBall s (outlierNeighborhoodRadius k q s)).card : ℝ) :=
  sub_div_le_card_neighborBall hk hq s

/-- **Observation 5** (, `main.tex:407-414`): if a vertex `s` is selected as a center
by Algorithm 2, no other vertex in its outlier-related neighboring vertex set `V(s, NR_q(s))` can
be a center. -/
theorem obs5_alg2_other_neighbor_not_center {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} {sol : Solution V} (hrun : IsAlg2Run k q sol)
    {s i : V} (hs : s ∈ sol.centers) (hi : i ∈ neighborBall s (outlierNeighborhoodRadius k q s))
    (hne : i ≠ s) : i ∉ sol.centers := by
  classical
  obtain ⟨L, _, htr, _, _, hS, _, _⟩ := isAlg2Run_iff_isParamBasicRun.1 hrun
  rw [hS] at hs ⊢
  rw [List.mem_toFinset] at hs ⊢
  exact htr.other_neighbor_not_mem_centers le_rfl (outlierNeighborhoodRadius_nonneg k q) hs hi hne

/-- **Observation 6** (, `main.tex:415-421`): for any two distinct centers `s, s' ∈ S`
selected by Algorithm 2, their outlier-related neighboring vertex sets `V(s, NR_q(s))` and
`V(s', NR_q(s'))` are disjoint. -/
theorem obs6_alg2_neighborBall_disjoint {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} {sol : Solution V} (hrun : IsAlg2Run k q sol)
    {s s' : V} (hs : s ∈ sol.centers) (hs' : s' ∈ sol.centers) (hne : s ≠ s') :
    Disjoint (neighborBall s (outlierNeighborhoodRadius k q s))
      (neighborBall s' (outlierNeighborhoodRadius k q s')) := by
  classical
  obtain ⟨L, _, htr, _, _, hS, _, _⟩ := isAlg2Run_iff_isParamBasicRun.1 hrun
  rw [hS] at hs hs'
  exact htr.disjoint_neighborBall le_rfl (outlierNeighborhoodRadius_nonneg k q)
    (List.mem_toFinset.1 hs) (List.mem_toFinset.1 hs') hne

/-- **Lemma 2** (, `main.tex:426-437`): Algorithm 2 outputs a feasible solution
`(S, O, σ)` (`|S| ≤ k` and `|O| ≤ q`) for any IFkCO instance with `0 < k`. -/
theorem lem2_alg2_feasible {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hrun : IsAlg2Run k q sol) (hk : 0 < k) :
    sol.IsFeasible k q := by
  classical
  have hparam := isAlg2Run_iff_isParamBasicRun.1 hrun
  have hcard_le : sol.centers.card ≤ k := hparam.card_centers_le
  obtain ⟨L, P, htr, _, hstop, _, hO, _⟩ := hparam
  rw [Solution.isFeasible_iff]
  refine ⟨hcard_le, ?_⟩
  by_cases hq : Fintype.card V ≤ q
  · exact (Finset.card_le_univ sol.outliers).trans hq
  · have hq_lt : q < Fintype.card V := Nat.lt_of_not_ge hq
    rcases hstop with rfl | hlen
    · simp only [hO, Finset.card_empty, Nat.zero_le]
    · have hnodup : L.Nodup := htr.nodup (by norm_num) (outlierNeighborhoodRadius_nonneg k q)
      have hcardS : L.toFinset.card = k := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hpack := htr.sum_card_neighborBall_le_card_compl le_rfl
        (outlierNeighborhoodRadius_nonneg k q)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hpack
      have hlow : k * outlierRank (Fintype.card V) k q ≤
          ∑ s ∈ L.toFinset, (neighborBall s (outlierNeighborhoodRadius k q s)).card := by
        calc k * outlierRank (Fintype.card V) k q
          _ = L.toFinset.card * outlierRank (Fintype.card V) k q := by rw [hcardS]
          _ = ∑ _s ∈ L.toFinset, outlierRank (Fintype.card V) k q := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ s ∈ L.toFinset, (neighborBall s (outlierNeighborhoodRadius k q s)).card :=
                Finset.sum_le_sum fun s _ => outlierRank_le_card_neighborBall hk hq_lt s
      have hsub := sub_le_mul_outlierRank (n := Fintype.card V) (q := q) hk
      have hP_le : P.card ≤ Fintype.card V := Finset.card_le_univ P
      rw [hO]
      omega

/-- **Lemma 3 (distance form)** (, `main.tex:448-450`): for every served vertex
`i ∉ O`, Algorithm 2 assigns `i` to a center at distance at most `2 * NR_q(i)`. -/
theorem lem3_alg2_dist_le_two_mul {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hrun : IsAlg2Run k q sol) {i : V} (hi : i ∉ sol.outliers) :
    dist (sol.assign i) i ≤ 2 * outlierNeighborhoodRadius k q i :=
  (isAlg2Run_iff_isParamBasicRun.1 hrun).dist_le_mul_radius hi

/-- **Lemma 3** (, `main.tex:442-459`): the outlier-related fairness ratio of the
solution `(S, O, σ)` obtained from Algorithm 2 is at most `2`. -/
theorem lem3_alg2_fairnessRatio_le_two {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q : ℕ} {sol : Solution V} (hrun : IsAlg2Run k q sol) :
    fairnessRatio k q sol ≤ 2 :=
  (isAlg2Run_iff_isParamBasicRun.1 hrun).fairnessRatio_le (by norm_num)

/-- **Lemma 4 (multiplicative core)** (, `main.tex:467-476`): for any feasible
solution `(S, O, σ)` with `0 < k` and `q < |V|`, there exists a served vertex `s_f ∉ O` such
that `NR_q(s_f) ≤ 2 * dist (σ(s_f)) s_f`. -/
theorem lem4_exists_radius_le_two_mul_dist {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V)
    {sol : Solution V} (hfeas : sol.IsFeasible k q) :
    ∃ sf : V, sf ∉ sol.outliers ∧
      outlierNeighborhoodRadius k q sf ≤ 2 * dist (sol.assign sf) sf := by
  classical
  let cluster : V → Finset V := fun s ↦ sol.served.filter fun i ↦ sol.assign i = s
  have hmaps : ∀ i ∈ sol.served, sol.assign i ∈ sol.centers := fun i hi =>
    sol.assign_mem i (Solution.mem_served.1 hi)
  have hsum : ∑ s ∈ sol.centers, (cluster s).card = sol.served.card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hSne : sol.centers.Nonempty := sol.centers_nonempty hfeas hq
  obtain ⟨s', hs', hmax_card⟩ :=
    Finset.exists_max_image sol.centers (fun s ↦ (cluster s).card) hSne
  have hserv_ge : Fintype.card V - q ≤ sol.served.card := sol.sub_le_card_served hfeas
  have hsum_le : ∑ s ∈ sol.centers, (cluster s).card ≤ sol.centers.card * (cluster s').card := by
    calc ∑ s ∈ sol.centers, (cluster s).card
      _ ≤ ∑ _s ∈ sol.centers, (cluster s').card :=
            Finset.sum_le_sum fun s hs => hmax_card s hs
      _ = sol.centers.card * (cluster s').card := by rw [Finset.sum_const, smul_eq_mul]
  have hS_le : sol.centers.card ≤ k := (Solution.isFeasible_iff _ _ _).1 hfeas |>.1
  have hkmul : Fintype.card V - q ≤ k * (cluster s').card :=
    hserv_ge.trans (hsum ▸ hsum_le.trans (Nat.mul_le_mul_right _ hS_le))
  have hcluster_ge : outlierRank (Fintype.card V) k q ≤ (cluster s').card :=
    (outlierRank_le_iff hk).2 hkmul
  have hcluster_ne : (cluster s').Nonempty := by
    rw [← Finset.card_pos]
    have h1 := one_le_outlierRank hk hq
    omega
  obtain ⟨sf, hsf_mem, hsf_max⟩ :=
    Finset.exists_max_image (cluster s') (fun i ↦ dist s' i) hcluster_ne
  have hsf_serv : sf ∉ sol.outliers := Solution.mem_served.1 (Finset.mem_filter.1 hsf_mem).1
  have hsf_assign : sol.assign sf = s' := (Finset.mem_filter.1 hsf_mem).2
  refine ⟨sf, hsf_serv, ?_⟩
  rw [hsf_assign, outlierNeighborhoodRadius_le_iff hk hq]
  have hsub : cluster s' ⊆ neighborBall sf (2 * dist s' sf) := by
    intro i hi
    rw [mem_neighborBall]
    have htri : dist sf i ≤ dist sf s' + dist s' i := dist_triangle sf s' i
    rw [dist_comm sf s'] at htri
    have hi_le : dist s' i ≤ dist s' sf := hsf_max i hi
    linarith
  exact hcluster_ge.trans (Finset.card_le_card hsub)

/-- **Lemma 4 (general pseudometric form)** (, `main.tex:462-485`): every feasible
solution has fairness ratio at least `1/2` whenever `0 < k`, `q < |V|`, and every vertex has
positive radius `0 < NR_q(i)`. -/
theorem lem4_feasible_fairnessRatio_ge_half_of_radius_pos {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V)
    (hpos : ∀ i : V, 0 < outlierNeighborhoodRadius k q i)
    {sol : Solution V} (hfeas : sol.IsFeasible k q) :
    (1 / 2 : ℝ) ≤ fairnessRatio k q sol := by
  obtain ⟨sf, hsf, hrad⟩ := lem4_exists_radius_le_two_mul_dist hk hq hfeas
  have hsf_pos : 0 < outlierNeighborhoodRadius k q sf := hpos sf
  have hdiv : (1 / 2 : ℝ) ≤ dist (sol.assign sf) sf / outlierNeighborhoodRadius k q sf := by
    rw [le_div_iff₀ hsf_pos]
    linarith
  exact hdiv.trans (div_outlierNeighborhoodRadius_le_fairnessRatio hsf)

/-- **Lemma 4 (optimal ratio, general pseudometric form)** (, `main.tex:462-485`):
`OPT ≥ 1/2` whenever `0 < k`, `q < |V|`, and `∀ i, 0 < NR_q(i)`. -/
theorem lem4_opt_fairnessRatio_ge_half_of_radius_pos (V : Type*) [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V)
    (hpos : ∀ i : V, 0 < outlierNeighborhoodRadius k q i) :
    (1 / 2 : ℝ) ≤ optFairnessRatio V k q :=
  le_optFairnessRatio V hk fun _ hfeas =>
    lem4_feasible_fairnessRatio_ge_half_of_radius_pos hk hq hpos hfeas

/-- **Lemma 4** (, `main.tex:462-485`): on any finite metric space with `0 < k` and
`k + q < |V|`, the optimal outlier-related fairness ratio satisfies `OPT ≥ 1/2`. -/
theorem lem4_opt_fairnessRatio_ge_half (V : Type*) [Fintype V] [Nonempty V] [MetricSpace V]
    {k q : ℕ} (hk : 0 < k) (hkq : k + q < Fintype.card V) :
    (1 / 2 : ℝ) ≤ optFairnessRatio V k q :=
  lem4_opt_fairnessRatio_ge_half_of_radius_pos V hk (by omega)
    (outlierNeighborhoodRadius_pos hk hkq)

/-- **Theorem 1 (general pseudometric form)** (first , `main.tex:489-491`):
Algorithm 2 is a 4-approximation algorithm for IFkCO whenever `0 < k`, `q < |V|`, and
`∀ i, 0 < NR_q(i)`. -/
theorem thm1_alg2_four_approx_of_radius_pos {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q : ℕ} (hk : 0 < k) (hq : q < Fintype.card V)
    (hpos : ∀ i : V, 0 < outlierNeighborhoodRadius k q i)
    {sol : Solution V} (hrun : IsAlg2Run k q sol) :
    sol.IsFeasible k q ∧ fairnessRatio k q sol ≤ 4 * optFairnessRatio V k q := by
  refine ⟨lem2_alg2_feasible hrun hk, ?_⟩
  have hle2 := lem3_alg2_fairnessRatio_le_two hrun
  have hge := lem4_opt_fairnessRatio_ge_half_of_radius_pos V hk hq hpos
  linarith

/-- **Theorem 1** (first , `main.tex:489-491`): on any finite metric space with
`0 < k` and `k + q < |V|`, every execution of Algorithm 2 outputs a feasible solution whose
outlier-related fairness ratio is at most `4 * OPT`. -/
theorem thm1_alg2_four_approx {V : Type*} [Fintype V] [Nonempty V] [MetricSpace V]
    {k q : ℕ} (hk : 0 < k) (hkq : k + q < Fintype.card V)
    {sol : Solution V} (hrun : IsAlg2Run k q sol) :
    sol.IsFeasible k q ∧ fairnessRatio k q sol ≤ 4 * optFairnessRatio V k q :=
  thm1_alg2_four_approx_of_radius_pos hk (by omega)
    (outlierNeighborhoodRadius_pos hk hkq) hrun

/-- Concrete specialization of Theorem 1 to the functional algorithm `alg2`. -/
theorem thm1_alg2_four_approx_concrete (V : Type*) [Fintype V] [Nonempty V] [MetricSpace V]
    {k q : ℕ} (hk : 0 < k) (hkq : k + q < Fintype.card V) :
    (alg2 V k q).IsFeasible k q ∧
      fairnessRatio k q (alg2 V k q) ≤ 4 * optFairnessRatio V k q :=
  thm1_alg2_four_approx hk hkq (isAlg2Run_alg2 V k q)

end Algorithm2

section Example1Alg2

/-- Analysis of Algorithm 2 on Example 1 (`main.tex:493`): for any `M > 1`, every valid
execution of Algorithm 2 selects `i` or `j` as the unique center and outputs an optimal solution
(`α = OPT = 1`). However, contrary to the informal remark in `main.tex:493` stating that
Algorithm 2 leaves `h` as an outlier, the update rule `d_{hs} > 2 * NR_1(h)` removes `h` because
`d_{hs} = M ≤ 2 * M = 2 * NR_1(h)`, so Algorithm 2 always outputs `O = ∅` (`O ≠ {h}`). -/
theorem example1_alg2_optimal_no_outliers (M : ℝ) (hM : 1 < M)
    {sol : Solution (Example1Point M hM)} (hrun : IsAlg2Run 1 1 sol) :
    (sol.centers = {exI M hM} ∨ sol.centers = {exJ M hM}) ∧
      sol.outliers = ∅ ∧
      sol.outliers ≠ {exH M hM} ∧
      IsOptimal 1 1 sol := by
  classical
  obtain ⟨L, P, htr, hlen, hstop, hS, hO, -⟩ := isAlg2Run_iff_isParamBasicRun.1 hrun
  cases htr with
  | init =>
    rcases hstop with hemp | h01
    · exact absurd (hemp ▸ Finset.mem_univ (exH M hM)) (Finset.notMem_empty _)
    · simp only [List.length_nil, zero_ne_one] at h01
  | step htr_prev hs hmin hupd =>
    rename_i L₀ P₀ s
    have hL0 : L₀ = [] := by
      simp only [List.length_append, List.length_singleton] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    cases htr_prev with
    | step =>
      simp only [List.append_eq_nil_iff, List.cons_ne_self, and_false] at hL0
    | init =>
      have hs_ne_h : s ≠ exH M hM := by
        intro hEq
        subst hEq
        have hle := hmin (exI M hM) (Finset.mem_univ _)
        rw [example1_outlierNeighborhoodRadius_h M hM,
          example1_outlierNeighborhoodRadius_i M hM] at hle
        linarith
      have hs_ij : s = exI M hM ∨ s = exJ M hM := by
        rcases example1Point_eq M hM s with rfl | rfl | rfl
        · exact (hs_ne_h rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hS_eq : sol.centers = {s} := by
        ext v
        simp only [hS, List.nil_append, List.mem_toFinset, List.mem_singleton,
          Finset.mem_singleton]
      have hP_empty : P = ∅ := by
        ext v
        simp only [Finset.notMem_empty, iff_false]
        intro hvP
        have hlt : 2 * outlierNeighborhoodRadius 1 1 v < dist v s := (hupd v).1 hvP |>.2
        rcases hs_ij with rfl | rfl <;>
          rcases example1Point_eq M hM v with rfl | rfl | rfl
        · rw [example1_outlierNeighborhoodRadius_h M hM, example1_dist_h_i] at hlt; linarith
        · rw [example1_outlierNeighborhoodRadius_i M hM, dist_self] at hlt; linarith
        · rw [example1_outlierNeighborhoodRadius_j M hM, dist_comm, example1_dist_i_j] at hlt
          linarith
        · rw [example1_outlierNeighborhoodRadius_h M hM, example1_dist_h_j] at hlt; linarith
        · rw [example1_outlierNeighborhoodRadius_i M hM, example1_dist_i_j] at hlt; linarith
        · rw [example1_outlierNeighborhoodRadius_j M hM, dist_self] at hlt; linarith
      have hO_empty : sol.outliers = ∅ := by rw [hO, hP_empty]
      have hO_ne : sol.outliers ≠ {exH M hM} := by
        rw [hO_empty]
        intro heq
        exact Finset.notMem_empty (exH M hM) (heq.symm ▸ Finset.mem_singleton_self _)
      have hfeas : sol.IsFeasible 1 1 := lem2_alg2_feasible hrun Nat.one_pos
      have hratio_le : fairnessRatio 1 1 sol ≤ 1 := by
        rw [fairnessRatio_le_iff ⟨exH M hM, by rw [hO_empty]; exact Finset.notMem_empty _⟩]
        intro v hv
        have hmem : sol.assign v ∈ sol.centers := sol.assign_mem v hv
        rw [hS_eq, Finset.mem_singleton] at hmem
        rw [hmem]
        rcases hs_ij with rfl | rfl <;>
          rcases example1Point_eq M hM v with rfl | rfl | rfl
        · rw [dist_comm, example1_dist_h_i, example1_outlierNeighborhoodRadius_h M hM,
            div_self (by linarith)]
        · rw [dist_self, zero_div]; norm_num
        · rw [example1_dist_i_j, example1_outlierNeighborhoodRadius_j M hM, div_one]
        · rw [dist_comm, example1_dist_h_j, example1_outlierNeighborhoodRadius_h M hM,
            div_self (by linarith)]
        · rw [dist_comm, example1_dist_i_j, example1_outlierNeighborhoodRadius_i M hM, div_one]
        · rw [dist_self, zero_div]; norm_num
      have hopt : IsOptimal 1 1 sol := by
        rw [isOptimal_iff]
        refine ⟨hfeas, fun sol' hfeas' => ?_⟩
        have hopt_le : optFairnessRatio (Example1Point M hM) 1 1 ≤ fairnessRatio 1 1 sol' :=
          optFairnessRatio_le hfeas'
        rw [example1_optFairnessRatio_eq_one M hM] at hopt_le
        exact hratio_le.trans hopt_le
      refine ⟨?_, hO_empty, hO_ne, hopt⟩
      rcases hs_ij with rfl | rfl
      · exact Or.inl hS_eq
      · exact Or.inr hS_eq

end Example1Alg2

end Papers.arxiv_2201_04849
