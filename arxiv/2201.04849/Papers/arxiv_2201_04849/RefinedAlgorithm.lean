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

public import Papers.arxiv_2201_04849.BasicAlgorithm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refined 4-Approximation Algorithm (Algorithm 3), Algorithm 4, and Non-Vacuity Witnesses

This module formalizes Section 3.2 ("A refined algorithm") of Lu Han, Dachuan Xu, Yicheng Xu,
and Ping Yang, *Approximate the individually fair k-center with outliers* (`arXiv:2201.04849`,
`main.tex`, lines 496–699), together with concrete intended-domain
non-vacuity witnesses for Theorems 1 and 2.

## Main definitions

* `IsAlg3Steps`, `IsAlg3Run`, `alg3`: relational specification (arbitrary tie-breaking) and
  concrete functional realization of Algorithm 3 (`main.tex:503-551`), performing `l` iterations
  of binary search over `β ∈ [1, 2]` on top of Algorithm 2.
* `IsParamNaiveRun`, `paramNaiveAlg`, `IsAlg4Steps`, `IsAlg4Run`, `alg4`: relational
  specification and concrete functional realization of Algorithm 4 (`main.tex:650-698`), the
  parameterized version of Algorithm 1.
* `Witness5Point`: a concrete 5-point intended-domain metric space (`{0, 1, 10, 11, 100}` in `ℝ`)
  with `k = 2`, `q = 1` (`k + q = 3 < 5`) witnessing joint satisfiability of Theorems 1 and 2.

## Main results

* `isAlg3Run_alg3`: `alg3` satisfies `IsAlg3Run`.
* `IsAlg3Steps.invariant`: maintains `1 ≤ β₁ ≤ β ≤ β₂ ≤ 2`, feasibility, and distance bound
  `d(σ(i), i) ≤ β₂ * NR_q(i)`.
* `lem5_alg3_feasible` (Lemma 5, , `main.tex:609-615`): Algorithm 3 outputs a
  feasible solution.
* `lem6_alg3_dist_le_two_mul`, `lem6_alg3_fairnessRatio_le_two` (Lemma 6, ,
  `main.tex:619-641`): `α(S, O, σ) ≤ 2`.
* `thm2_alg3_four_approx_of_radius_pos`, `thm2_alg3_four_approx`,
  `thm2_alg3_four_approx_concrete` (Theorem 2, second , `main.tex:644-646`):
  Algorithm 3 is a 4-approximation algorithm for IFkCO.
* `isAlg4Run_alg4`, `alg4_feasible`, `alg4_ifkc_fairnessRatio_le_two`: feasibility and IFkC
  fairness ratio bound for Algorithm 4 (`main.tex:650-698`).
* `joint_nonvacuity_theorems_one_and_two`: non-degenerate intended-domain witness with `n = 5`,
  `k = 2`, `q = 1`, `l = 3` jointly satisfying all hypotheses of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2201_04849

open Finset

section Algorithm3

/-- `IsAlg3Steps k q t β₁ β₂ β sol` captures the binary-search state `(β₁, β₂, β, sol)` after `t`
iterations of Step 3 of Algorithm 3 (`main.tex:503-551`). -/
inductive IsAlg3Steps {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) : ℕ → ℝ → ℝ → ℝ → Solution V → Prop where
  /-- Steps 1–2: initialize with an Algorithm 2 solution and `(β₁, β₂, β) = (1, 2, 1)`. -/
  | init {sol₀ : Solution V} :
      IsAlg2Run k q sol₀ →
      IsAlg3Steps k q 0 1 2 1 sol₀
  /-- Step 3 (`|O_β| > q`): raise lower bound `β₁ := β`, update `β := (β + β₂) / 2`, keep `sol`. -/
  | step_gt {t : ℕ} {β₁ β₂ β : ℝ} {sol solβ : Solution V} :
      IsAlg3Steps k q t β₁ β₂ β sol →
      IsParamBasicRun k q β solβ →
      q < solβ.outliers.card →
      IsAlg3Steps k q (t + 1) β β₂ ((β + β₂) / 2) sol
  /-- Step 3 (`|O_β| ≤ q`): accept `solβ`, lower upper bound `β₂ := β`, update
  `β := (β₁ + β) / 2`. -/
  | step_le {t : ℕ} {β₁ β₂ β : ℝ} {sol solβ : Solution V} :
      IsAlg3Steps k q t β₁ β₂ β sol →
      IsParamBasicRun k q β solβ →
      solβ.outliers.card ≤ q →
      IsAlg3Steps k q (t + 1) β₁ β ((β₁ + β) / 2) solβ

/-- `IsAlg3Run k q l sol` means that `sol = (S, O, σ)` is a valid output of Algorithm 3
(`main.tex:503-551`) with iteration count `l` under arbitrary tie-breaking. -/
def IsAlg3Run {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q l : ℕ) (sol : Solution V) : Prop :=
  ∃ β₁ β₂ β : ℝ, IsAlg3Steps k q l β₁ β₂ β sol

private noncomputable def alg3Step (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) (st : ℝ × ℝ × ℝ × Solution V) : ℝ × ℝ × ℝ × Solution V :=
  let β₁ := st.1
  let β₂ := st.2.1
  let β := st.2.2.1
  let sol := st.2.2.2
  let solβ := paramBasicAlg V k q (max β 0) (le_max_right β 0)
  if q < solβ.outliers.card then
    (β, β₂, (β + β₂) / 2, sol)
  else
    (β₁, β, (β₁ + β) / 2, solβ)

private noncomputable def alg3State (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) : ℕ → ℝ × ℝ × ℝ × Solution V
  | 0 => (1, 2, 1, alg2 V k q)
  | t + 1 => alg3Step V k q (alg3State V k q t)

/-- Concrete functional realization of Algorithm 3 (`main.tex:503-551`) with `l` binary-search
iterations. -/
noncomputable def alg3 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q l : ℕ) : Solution V :=
  (alg3State V k q l).2.2.2

/-- Loop invariant of Algorithm 3: after any number `t` of iterations, the search parameters
satisfy `1 ≤ β₁ ≤ β ≤ β₂ ≤ 2`, the incumbent solution `sol` is feasible (`|S| ≤ k`, `|O| ≤ q`),
and every served vertex `i ∉ O` satisfies `dist (σ(i)) i ≤ β₂ * NR_q(i)`. -/
theorem IsAlg3Steps.invariant {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q t : ℕ} {β₁ β₂ β : ℝ} {sol : Solution V}
    (hsteps : IsAlg3Steps k q t β₁ β₂ β sol) (hk : 0 < k) :
    (1 ≤ β₁ ∧ β₁ ≤ β ∧ β ≤ β₂ ∧ β₂ ≤ 2) ∧
      sol.IsFeasible k q ∧
      ∀ i : V, i ∉ sol.outliers → dist (sol.assign i) i ≤ β₂ * outlierNeighborhoodRadius k q i := by
  induction hsteps with
  | init hrun₂ =>
    refine ⟨⟨le_rfl, le_rfl, by norm_num, le_rfl⟩, lem2_alg2_feasible hrun₂ hk, ?_⟩
    intro i hi
    exact lem3_alg2_dist_le_two_mul hrun₂ hi
  | step_gt _ _ _ ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, hfeas, hdist⟩ := ih
    exact ⟨⟨by linarith, by linarith, by linarith, h4⟩, hfeas, hdist⟩
  | step_le _ hrunβ hle ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, -, -⟩ := ih
    refine ⟨⟨h1, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
    · exact (Solution.isFeasible_iff _ _ _).2 ⟨hrunβ.card_centers_le, hle⟩
    · intro i hi
      exact hrunβ.dist_le_mul_radius hi

private theorem alg3State_steps (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k q : ℕ) :
    ∀ t : ℕ,
      let st := alg3State V k q t
      IsAlg3Steps k q t st.1 st.2.1 st.2.2.1 st.2.2.2 ∧
        (1 ≤ st.1 ∧ st.1 ≤ st.2.2.1 ∧ st.2.2.1 ≤ st.2.1 ∧ st.2.1 ≤ 2)
  | 0 => ⟨IsAlg3Steps.init (isAlg2Run_alg2 V k q), le_rfl, le_rfl,
      by dsimp only [alg3State]; norm_num, le_rfl⟩
  | t + 1 => by
    obtain ⟨hsteps, h1, h2, h3, h4⟩ := alg3State_steps V k q t
    set st := alg3State V k q t
    have hβ_nonneg : 0 ≤ st.2.2.1 := by linarith
    have hmax : max st.2.2.1 0 = st.2.2.1 := max_eq_left hβ_nonneg
    have hrunβ : IsParamBasicRun k q st.2.2.1
        (paramBasicAlg V k q (max st.2.2.1 0) (le_max_right _ _)) := by
      simpa only [hmax] using
        isParamBasicRun_paramBasicAlg V k q (max st.2.2.1 0) (le_max_right _ _)
    dsimp only [alg3State, alg3Step]
    split_ifs with hgt
    · exact ⟨IsAlg3Steps.step_gt hsteps hrunβ hgt, by linarith, by linarith, by linarith, h4⟩
    · exact ⟨IsAlg3Steps.step_le hsteps hrunβ (not_lt.1 hgt),
        h1, by linarith, by linarith, by linarith⟩

/-- The concrete function `alg3` satisfies `IsAlg3Run`. -/
theorem isAlg3Run_alg3 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V] (k q l : ℕ) :
    IsAlg3Run k q l (alg3 V k q l) :=
  let st := alg3State V k q l
  ⟨st.1, st.2.1, st.2.2.1, (alg3State_steps V k q l).1⟩

/-- **Lemma 5** (, `main.tex:609-615`): Algorithm 3 outputs a feasible solution
`(S, O, σ)` (`|S| ≤ k` and `|O| ≤ q`) for any IFkCO instance with `0 < k`. -/
theorem lem5_alg3_feasible {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q l : ℕ} {sol : Solution V} (hrun : IsAlg3Run k q l sol) (hk : 0 < k) :
    sol.IsFeasible k q := by
  obtain ⟨_, _, _, hsteps⟩ := hrun
  exact (hsteps.invariant hk).2.1

/-- **Lemma 6 (distance form)** (, `main.tex:630-639`): for every served vertex
`i ∉ O`, Algorithm 3 assigns `i` to a center at distance at most `2 * NR_q(i)`. -/
theorem lem6_alg3_dist_le_two_mul {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q l : ℕ} {sol : Solution V} (hrun : IsAlg3Run k q l sol) (hk : 0 < k)
    {i : V} (hi : i ∉ sol.outliers) :
    dist (sol.assign i) i ≤ 2 * outlierNeighborhoodRadius k q i := by
  obtain ⟨_, β₂, _, hsteps⟩ := hrun
  obtain ⟨⟨_, _, _, hβ₂⟩, -, hdist⟩ := hsteps.invariant hk
  have hnr : 0 ≤ outlierNeighborhoodRadius k q i := outlierNeighborhoodRadius_nonneg k q i
  exact (hdist i hi).trans (mul_le_mul_of_nonneg_right hβ₂ hnr)

/-- **Lemma 6** (, `main.tex:619-641`): the outlier-related fairness ratio of the
solution `(S, O, σ)` obtained from Algorithm 3 is at most `2`. -/
theorem lem6_alg3_fairnessRatio_le_two {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k q l : ℕ} {sol : Solution V} (hrun : IsAlg3Run k q l sol) (hk : 0 < k) :
    fairnessRatio k q sol ≤ 2 :=
  fairnessRatio_le_of_dist_le (by norm_num) fun _ hi => lem6_alg3_dist_le_two_mul hrun hk hi

/-- **Theorem 2 (general pseudometric form)** (second , `main.tex:644-646`):
Algorithm 3 is a 4-approximation algorithm for IFkCO whenever `0 < k`, `q < |V|`, and
`∀ i, 0 < NR_q(i)`. -/
theorem thm2_alg3_four_approx_of_radius_pos {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k q l : ℕ} (hk : 0 < k) (hq : q < Fintype.card V)
    (hpos : ∀ i : V, 0 < outlierNeighborhoodRadius k q i)
    {sol : Solution V} (hrun : IsAlg3Run k q l sol) :
    sol.IsFeasible k q ∧ fairnessRatio k q sol ≤ 4 * optFairnessRatio V k q := by
  refine ⟨lem5_alg3_feasible hrun hk, ?_⟩
  have hle2 := lem6_alg3_fairnessRatio_le_two hrun hk
  have hge := lem4_opt_fairnessRatio_ge_half_of_radius_pos V hk hq hpos
  linarith

/-- **Theorem 2** (second , `main.tex:644-646`): on any finite metric space with
`0 < k` and `k + q < |V|`, every execution of Algorithm 3 outputs a feasible solution whose
outlier-related fairness ratio is at most `4 * OPT`. -/
theorem thm2_alg3_four_approx {V : Type*} [Fintype V] [Nonempty V] [MetricSpace V]
    {k q l : ℕ} (hk : 0 < k) (hkq : k + q < Fintype.card V)
    {sol : Solution V} (hrun : IsAlg3Run k q l sol) :
    sol.IsFeasible k q ∧ fairnessRatio k q sol ≤ 4 * optFairnessRatio V k q :=
  thm2_alg3_four_approx_of_radius_pos hk (by omega)
    (outlierNeighborhoodRadius_pos hk hkq) hrun

/-- Concrete specialization of Theorem 2 to the functional algorithm `alg3`. -/
theorem thm2_alg3_four_approx_concrete (V : Type*) [Fintype V] [Nonempty V] [MetricSpace V]
    {k q : ℕ} (hk : 0 < k) (hkq : k + q < Fintype.card V) (l : ℕ) :
    (alg3 V k q l).IsFeasible k q ∧
      fairnessRatio k q (alg3 V k q l) ≤ 4 * optFairnessRatio V k q :=
  thm2_alg3_four_approx hk hkq (isAlg3Run_alg3 V k q l)

end Algorithm3

section Algorithm4

/-- `IsParamNaiveRun k β sol` specifies the inner greedy loop of Algorithm 4 (`main.tex:666-681`)
with threshold multiplier `β`: run the unbounded greedy loop with `NR` until `P_β = ∅`, set
`O_β = ∅`, and assign each vertex to a nearest center in `S_β`. -/
def IsParamNaiveRun {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) (β : ℝ) (sol : Solution V) : Prop :=
  ∃ L : List V,
    IsGreedyTrace (neighborhoodRadius k) β L ∅ ∧
    sol.centers = @List.toFinset V (Classical.decEq V) L ∧
    sol.outliers = ∅ ∧
    IsNearestAssign sol.centers sol.outliers sol.assign

/-- Concrete functional realization of the inner loop of Algorithm 4 with multiplier `β ≥ 0`. -/
noncomputable def paramNaiveAlg (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Solution V :=
  let res := greedyLoop (neighborhoodRadius (V := V) k) β hβ (neighborhoodRadius_nonneg k) none
  let S : Finset V := @List.toFinset V (Classical.decEq V) res.1
  mkNearestSolution S ∅ fun ⟨i, _⟩ => by
    have htr := isGreedyTrace_greedyLoop (neighborhoodRadius (V := V) k) β hβ
      (neighborhoodRadius_nonneg k) none
    have hemp := greedyLoop_none_rem_empty (neighborhoodRadius (V := V) k) β hβ
      (neighborhoodRadius_nonneg k)
    rw [hemp] at htr
    have hne : res.1 ≠ [] := htr.centers_nonempty_of_not_mem ⟨i, Finset.notMem_empty i⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil res.1 hne
    exact ⟨s, (@List.mem_toFinset V (Classical.decEq V) res.1 s).2 hs⟩

/-- `paramNaiveAlg` satisfies `IsParamNaiveRun`. -/
theorem isParamNaiveRun_paramNaiveAlg (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    IsParamNaiveRun k β (paramNaiveAlg V k β hβ) := by
  let res := greedyLoop (neighborhoodRadius (V := V) k) β hβ (neighborhoodRadius_nonneg k) none
  have htr := isGreedyTrace_greedyLoop (neighborhoodRadius (V := V) k) β hβ
    (neighborhoodRadius_nonneg k) none
  have hemp := greedyLoop_none_rem_empty (neighborhoodRadius (V := V) k) β hβ
    (neighborhoodRadius_nonneg k)
  rw [hemp] at htr
  unfold paramNaiveAlg
  refine ⟨res.1, htr, ?_, ?_, ?_⟩
  · exact mkNearestSolution_centers _ _ _
  · exact mkNearestSolution_outliers _ _ _
  · rw [mkNearestSolution_centers, mkNearestSolution_outliers]
    exact isNearestAssign_mkNearestSolution _ _ _

/-- Every parameterized naive run assigns every vertex within distance `β * NR(i)`. -/
theorem IsParamNaiveRun.dist_le_mul_radius {V : Type*} [Fintype V] [Nonempty V]
    [PseudoMetricSpace V] {k : ℕ} {β : ℝ} {sol : Solution V}
    (hrun : IsParamNaiveRun k β sol) (i : V) :
    dist (sol.assign i) i ≤ β * neighborhoodRadius k i := by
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

/-- `IsAlg4Steps k t β₁ β₂ β sol` captures the binary-search state `(β₁, β₂, β, sol)` after `t`
iterations of Step 3 of Algorithm 4 (`main.tex:650-698`). -/
inductive IsAlg4Steps {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) : ℕ → ℝ → ℝ → ℝ → Solution V → Prop where
  /-- Steps 1–2: initialize with an Algorithm 1 solution and `(β₁, β₂, β) = (1, 2, 1)`. -/
  | init {sol₀ : Solution V} :
      IsAlg1Run k sol₀ →
      IsAlg4Steps k 0 1 2 1 sol₀
  /-- Step 3 (`|S_β| > k`): raise `β₁ := β`, update `β := (β + β₂) / 2`, keep `sol`. -/
  | step_gt {t : ℕ} {β₁ β₂ β : ℝ} {sol solβ : Solution V} :
      IsAlg4Steps k t β₁ β₂ β sol →
      IsParamNaiveRun k β solβ →
      k < solβ.centers.card →
      IsAlg4Steps k (t + 1) β β₂ ((β + β₂) / 2) sol
  /-- Step 3 (`|S_β| ≤ k`): accept `solβ`, lower `β₂ := β`, update `β := (β₁ + β) / 2`. -/
  | step_le {t : ℕ} {β₁ β₂ β : ℝ} {sol solβ : Solution V} :
      IsAlg4Steps k t β₁ β₂ β sol →
      IsParamNaiveRun k β solβ →
      solβ.centers.card ≤ k →
      IsAlg4Steps k (t + 1) β₁ β ((β₁ + β) / 2) solβ

/-- `IsAlg4Run k l sol` means that `sol = (S, O, σ)` is a valid output of Algorithm 4
(`main.tex:650-698`) with iteration count `l` under arbitrary tie-breaking. -/
def IsAlg4Run {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k l : ℕ) (sol : Solution V) : Prop :=
  ∃ β₁ β₂ β : ℝ, IsAlg4Steps k l β₁ β₂ β sol

private noncomputable def alg4Step (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) (st : ℝ × ℝ × ℝ × Solution V) : ℝ × ℝ × ℝ × Solution V :=
  let β₁ := st.1
  let β₂ := st.2.1
  let β := st.2.2.1
  let sol := st.2.2.2
  let solβ := paramNaiveAlg V k (max β 0) (le_max_right β 0)
  if k < solβ.centers.card then
    (β, β₂, (β + β₂) / 2, sol)
  else
    (β₁, β, (β₁ + β) / 2, solβ)

private noncomputable def alg4State (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) : ℕ → ℝ × ℝ × ℝ × Solution V
  | 0 => (1, 2, 1, alg1 V k)
  | t + 1 => alg4Step V k (alg4State V k t)

/-- Concrete functional realization of Algorithm 4 (`main.tex:650-698`). -/
noncomputable def alg4 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k l : ℕ) : Solution V :=
  (alg4State V k l).2.2.2

private theorem alg4State_steps (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    (k : ℕ) :
    ∀ t : ℕ,
      let st := alg4State V k t
      IsAlg4Steps k t st.1 st.2.1 st.2.2.1 st.2.2.2 ∧
        (1 ≤ st.1 ∧ st.1 ≤ st.2.2.1 ∧ st.2.2.1 ≤ st.2.1 ∧ st.2.1 ≤ 2)
  | 0 => ⟨IsAlg4Steps.init (isAlg1Run_alg1 V k), le_rfl, le_rfl,
      by dsimp only [alg4State]; norm_num, le_rfl⟩
  | t + 1 => by
    obtain ⟨hsteps, h1, h2, h3, h4⟩ := alg4State_steps V k t
    set st := alg4State V k t
    have hβ_nonneg : 0 ≤ st.2.2.1 := by linarith
    have hmax : max st.2.2.1 0 = st.2.2.1 := max_eq_left hβ_nonneg
    have hrunβ : IsParamNaiveRun k st.2.2.1
        (paramNaiveAlg V k (max st.2.2.1 0) (le_max_right _ _)) := by
      simpa only [hmax] using
        isParamNaiveRun_paramNaiveAlg V k (max st.2.2.1 0) (le_max_right _ _)
    dsimp only [alg4State, alg4Step]
    split_ifs with hgt
    · exact ⟨IsAlg4Steps.step_gt hsteps hrunβ hgt, by linarith, by linarith, by linarith, h4⟩
    · exact ⟨IsAlg4Steps.step_le hsteps hrunβ (not_lt.1 hgt),
        h1, by linarith, by linarith, by linarith⟩

/-- The concrete function `alg4` satisfies `IsAlg4Run`. -/
theorem isAlg4Run_alg4 (V : Type*) [Fintype V] [Nonempty V] [PseudoMetricSpace V] (k l : ℕ) :
    IsAlg4Run k l (alg4 V k l) :=
  let st := alg4State V k l
  ⟨st.1, st.2.1, st.2.2.1, (alg4State_steps V k l).1⟩

/-- Loop invariant of Algorithm 4 (`main.tex:650-698`): preserves `1 ≤ β₁ ≤ β ≤ β₂ ≤ 2`,
feasibility with `O = ∅`, and `d(σ(i), i) ≤ β₂ * NR(i)`. -/
theorem IsAlg4Steps.invariant {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k t : ℕ} {β₁ β₂ β : ℝ} {sol : Solution V}
    (hsteps : IsAlg4Steps k t β₁ β₂ β sol) (hk : 0 < k) :
    (1 ≤ β₁ ∧ β₁ ≤ β ∧ β ≤ β₂ ∧ β₂ ≤ 2) ∧
      sol.centers.card ≤ k ∧
      sol.outliers = ∅ ∧
      ∀ i : V, dist (sol.assign i) i ≤ β₂ * neighborhoodRadius k i := by
  induction hsteps with
  | init hrun₁ =>
    have hfeas := (Solution.isFeasible_iff _ _ _).1 (lem1_alg1_feasible hrun₁ hk 0)
    exact ⟨⟨le_rfl, le_rfl, by norm_num, le_rfl⟩, hfeas.1, hrun₁.outliers_eq_empty,
      hrun₁.dist_le_two_mul_radius⟩
  | step_gt _ _ _ ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, hcard, hO, hdist⟩ := ih
    exact ⟨⟨by linarith, by linarith, by linarith, h4⟩, hcard, hO, hdist⟩
  | step_le _ hrunβ hle ih =>
    obtain ⟨⟨h1, h2, h3, h4⟩, -, -, -⟩ := ih
    have hdistβ := hrunβ.dist_le_mul_radius
    obtain ⟨_, _, _, hO, _⟩ := hrunβ
    exact ⟨⟨h1, by linarith, by linarith, by linarith⟩, hle, hO, hdistβ⟩

/-- Algorithm 4 outputs a feasible IFkCO solution with `O = ∅` for any `0 < k` and `q : ℕ`. -/
theorem alg4_feasible {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k l : ℕ} {sol : Solution V} (hrun : IsAlg4Run k l sol) (hk : 0 < k) (q : ℕ) :
    sol.IsFeasible k q ∧ sol.outliers = ∅ := by
  obtain ⟨_, _, _, hsteps⟩ := hrun
  obtain ⟨-, hcard, hO, -⟩ := hsteps.invariant hk
  exact ⟨(Solution.isFeasible_iff _ _ _).2 ⟨hcard, by simp only [hO, Finset.card_empty,
    Nat.zero_le]⟩, hO⟩

/-- Algorithm 4 achieves IFkC (`q = 0`) fairness ratio at most `2`. -/
theorem alg4_ifkc_fairnessRatio_le_two {V : Type*} [Fintype V] [Nonempty V] [PseudoMetricSpace V]
    {k l : ℕ} {sol : Solution V} (hrun : IsAlg4Run k l sol) (hk : 0 < k) :
    fairnessRatio k 0 sol ≤ 2 := by
  obtain ⟨_, β₂, _, hsteps⟩ := hrun
  obtain ⟨⟨_, _, _, hβ₂⟩, -, -, hdist⟩ := hsteps.invariant hk
  refine fairnessRatio_le_of_dist_le (by norm_num) fun i _ => ?_
  have hnr : 0 ≤ neighborhoodRadius k i := neighborhoodRadius_nonneg k i
  rw [← neighborhoodRadius_eq_outlierNeighborhoodRadius_zero]
  exact (hdist i).trans (mul_le_mul_of_nonneg_right hβ₂ hnr)

end Algorithm4

section NonVacuityWitness

/-- A concrete 5-point intended-domain metric space on the real line at coordinates
`{0, 1, 10, 11, 100}` (two tight clusters plus one distant outlier), used to witness joint
non-vacuity of Theorems 1 and 2 with `k = 2`, `q = 1`, `n = 5`. -/
@[ext]
structure Witness5Point where
  /-- Vertex index in `Fin 5`. -/
  idx : Fin 5
  deriving DecidableEq

/-- Real-line coordinates `{0, 1, 10, 11, 100}` for `Witness5Point`. -/
def witness5Coord : Fin 5 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 10
  | 3 => 11
  | 4 => 100

/-- Equivalence `Witness5Point ≃ Fin 5`. -/
def witness5Equiv : Witness5Point ≃ Fin 5 where
  toFun := Witness5Point.idx
  invFun := Witness5Point.mk
  left_inv := fun v => by cases v; rfl
  right_inv := fun _ => rfl

/-- `Witness5Point` is finite of cardinality `5`. -/
instance instFintypeWitness5Point : Fintype Witness5Point :=
  Fintype.ofEquiv (Fin 5) witness5Equiv.symm

/-- `Witness5Point` is nonempty. -/
instance instNonemptyWitness5Point : Nonempty Witness5Point := ⟨⟨0⟩⟩

/-- Cardinality of `Witness5Point` is `5`. -/
theorem card_witness5Point : Fintype.card Witness5Point = 5 := by
  rw [Fintype.card_congr witness5Equiv, Fintype.card_fin]

/-- Metric space structure on `Witness5Point` induced by `|witness5Coord x - witness5Coord y|`. -/
noncomputable instance instMetricSpaceWitness5Point : MetricSpace Witness5Point where
  dist x y := |witness5Coord x.idx - witness5Coord y.idx|
  dist_self x := by simp only [sub_self, abs_zero]
  dist_comm x y := abs_sub_comm _ _
  dist_triangle x y z :=
    abs_sub_le (witness5Coord x.idx) (witness5Coord y.idx) (witness5Coord z.idx)
  eq_of_dist_eq_zero {x y} hxy := by
    rcases x with ⟨i⟩
    rcases y with ⟨j⟩
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (change |witness5Coord _ - witness5Coord _| = 0 at hxy;
         simp only [witness5Coord] at hxy; norm_num at hxy)

/-- Joint non-vacuity witness for Theorems 1 and 2 on the non-degenerate intended-domain
5-point metric space `Witness5Point` with `k = 2`, `q = 1`, and `l = 3` (`k + q = 3 < 5`):
both `alg2` and `alg3` produce feasible solutions achieving the 4-approximation guarantee with
`1 / 2 ≤ OPT`. -/
theorem joint_nonvacuity_theorems_one_and_two :
    ∃ (sol₂ sol₃ : Solution Witness5Point),
      IsAlg2Run 2 1 sol₂ ∧
      IsAlg3Run 2 1 3 sol₃ ∧
      sol₂.IsFeasible 2 1 ∧
      sol₃.IsFeasible 2 1 ∧
      (1 / 2 : ℝ) ≤ optFairnessRatio Witness5Point 2 1 ∧
      fairnessRatio 2 1 sol₂ ≤ 4 * optFairnessRatio Witness5Point 2 1 ∧
      fairnessRatio 2 1 sol₃ ≤ 4 * optFairnessRatio Witness5Point 2 1 := by
  have hk : (0 : ℕ) < 2 := by decide
  have hkq : 2 + 1 < Fintype.card Witness5Point := by
    rw [card_witness5Point]
    decide
  have hrun₂ := isAlg2Run_alg2 Witness5Point 2 1
  have hrun₃ := isAlg3Run_alg3 Witness5Point 2 1 3
  have hthm₁ := thm1_alg2_four_approx hk hkq hrun₂
  have hthm₂ := thm2_alg3_four_approx hk hkq hrun₃
  have hopt := lem4_opt_fairnessRatio_ge_half Witness5Point hk hkq
  exact ⟨alg2 Witness5Point 2 1, alg3 Witness5Point 2 1 3, hrun₂, hrun₃,
    hthm₁.1, hthm₂.1, hopt, hthm₁.2, hthm₂.2⟩

end NonVacuityWitness

end Papers.arxiv_2201_04849
