module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir, Shushman Choudhury, Stephen
   Zoepf, Ke Ma, and Chase Dowling, "Optimal, centralized dynamic curbside parking space zoning",
   arXiv:2207.10232 (2022-07-20), https://arxiv.org/abs/2207.10232. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10232.MIPFormulation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dynamic Programming, Bellman Recursion, and Time-Step Separability

Formalization of the dynamic programming formulation (`eq:DP_1`, `eq:DP_2`, `eq:DP_3`, `eq:DP_sep`)
in Section IV (`sec:ADP`) of Nawaf Nazir, Shushman Choudhury, Stephen Zoepf, Ke Ma, and Chase
Dowling, *Optimal, centralized dynamic curbside parking space zoning* (`arXiv:2207.10232`,
`2022-07-20`, compiled source `main.tex`), inside `namespace Papers.arxiv_2207_10232`:

1. **Finite-horizon DP (`eq:DP_1`–`eq:DP_3`)**: `DeterministicDP.stateSeq`, `trajectoryReward`,
   `IsAdmissibleSeq`, `bellmanVal`, `reward_add_bellmanVal_le`, `bellmanVal_ge_trajectoryReward`,
   `exists_policy_attaining_bellmanVal`, `bellmanVal_separable_eq`.
2. **Infinite-horizon DP (`eq:DP_1`–`eq:DP_sep`)**: `infHorizonVal`, `infHorizonVal_bellman_eq`,
   `infHorizonVal_separable_eq` under a uniform summable reward majorant.
3. **Curb-zoning DP (`eq:MIP_opt` ↔ `eq:DP_3`)**: `CurbZoningInstance.toDeterministicDP`,
   `curbDPAdmFin`, `trajectoryReward_toDeterministicDP_eq`,
   `isAdmissibleSeq_toDeterministicDP_iff`, `exists_isMIPOptimal_eq_bellmanVal`.
4. **Curb-zoning separability (`eq:DP_sep`)**: `curbUtility_le_max`, `stageMaxUtility`,
   `totalUtility_le_sum_stageMaxUtility`, `exists_assign_totalUtility_eq_sum_stageMaxUtility`,
   `exists_strict_coupling_gap_witness`.

## Formalization Notes

None in `eq:DP_1`–`eq:DP_sep`. (Infinite-horizon theorems explicitly assume a uniform summable
reward majorant `∃ M, Summable M ∧ ∀ k u, |F k u| ≤ M k`, omitted in `eq:DP_1`–`eq:DP_sep`.)
-/

public section

namespace Papers.arxiv_2207_10232

open scoped Matrix

/-! ### 1. Finite-horizon deterministic dynamic programming and Bellman optimality -/

section FiniteHorizonBellman
variable {X U : Type*}

/-- State trajectory generated from initial state `x₀` by action sequence `u : ℕ → U`. -/
def DeterministicDP.stateSeq (dp : DeterministicDP X U) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | k + 1 => dp.trans (dp.stateSeq x₀ u k) (u k)

@[simp] lemma DeterministicDP.stateSeq_zero (dp : DeterministicDP X U) (x₀ : X) (u : ℕ → U) :
    dp.stateSeq x₀ u 0 = x₀ := by exact stateSeq.eq_1 dp x₀ u

@[simp] lemma DeterministicDP.stateSeq_succ (dp : DeterministicDP X U) (x₀ : X) (u : ℕ → U)
    (k : ℕ) : dp.stateSeq x₀ u (k + 1) = dp.trans (dp.stateSeq x₀ u k) (u k) :=
  by exact stateSeq.eq_2 dp x₀ u k

private lemma stateSeq_shift (dp : DeterministicDP X U) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    dp.stateSeq x₀ u (t + 1) = dp.stateSeq (dp.trans x₀ (u 0)) (fun s ↦ u (s + 1)) t := by
  induction t with | zero => simp | succ _ ih => rw [DeterministicDP.stateSeq_succ, ih]; simp

/-- Total reward over `n` stages starting at step `k₀` for action sequence `u : ℕ → U`. -/
def DeterministicDP.trajectoryReward (dp : DeterministicDP X U) (k₀ n : ℕ) (u : ℕ → U) : ℝ :=
  ∑ t ∈ Finset.range n, dp.reward (k₀ + t) (u t)

lemma DeterministicDP.trajectoryReward_def (dp : DeterministicDP X U) (k₀ n : ℕ) (u : ℕ → U) :
    dp.trajectoryReward k₀ n u = ∑ t ∈ Finset.range n, dp.reward (k₀ + t) (u t) :=
  by unfold trajectoryReward; rfl

@[simp] lemma DeterministicDP.trajectoryReward_zero (dp : DeterministicDP X U)
    (k₀ : ℕ) (u : ℕ → U) : dp.trajectoryReward k₀ 0 u = 0 := by simp [trajectoryReward_def]

lemma DeterministicDP.trajectoryReward_succ (dp : DeterministicDP X U) (k₀ n : ℕ) (u : ℕ → U) :
    dp.trajectoryReward k₀ (n + 1) u =
      dp.reward k₀ (u 0) + dp.trajectoryReward (k₀ + 1) n (fun t ↦ u (t + 1)) := by
  simp only [trajectoryReward_def, Finset.sum_range_succ', add_zero]; rw [add_comm]
  exact congrArg (dp.reward k₀ (u 0) + ·)
    (Finset.sum_congr rfl fun t _ ↦ by rw [show k₀ + (t + 1) = k₀ + 1 + t by omega])

/-- Admissibility of an action sequence `u` for `n` stages starting from `(k₀, x₀)` under
state-dependent feasible action sets `adm : ℕ → X → Set U`. -/
def DeterministicDP.IsAdmissibleSeq (dp : DeterministicDP X U)
    (adm : ℕ → X → Set U) (k₀ n : ℕ) (x₀ : X) (u : ℕ → U) : Prop :=
  ∀ t < n, u t ∈ adm (k₀ + t) (dp.stateSeq x₀ u t)

@[simp, grind =] lemma DeterministicDP.isAdmissibleSeq_iff (dp : DeterministicDP X U)
    (adm : ℕ → X → Set U) (k₀ n : ℕ) (x₀ : X) (u : ℕ → U) :
    dp.IsAdmissibleSeq adm k₀ n x₀ u ↔ ∀ t < n, u t ∈ adm (k₀ + t) (dp.stateSeq x₀ u t) := .rfl

lemma DeterministicDP.isAdmissibleSeq_zero (dp : DeterministicDP X U)
    (adm : ℕ → X → Set U) (k₀ : ℕ) (x₀ : X) (u : ℕ → U) : dp.IsAdmissibleSeq adm k₀ 0 x₀ u :=
  by rw [isAdmissibleSeq_iff]; exact fun _ ht ↦ (Nat.not_lt_zero _ ht).elim

lemma DeterministicDP.isAdmissibleSeq_succ_iff (dp : DeterministicDP X U)
    (adm : ℕ → X → Set U) (k₀ n : ℕ) (x₀ : X) (u : ℕ → U) :
    dp.IsAdmissibleSeq adm k₀ (n + 1) x₀ u ↔ u 0 ∈ adm k₀ x₀ ∧
      dp.IsAdmissibleSeq adm (k₀ + 1) n (dp.trans x₀ (u 0)) (fun t ↦ u (t + 1)) := by
  simp only [isAdmissibleSeq_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun t ht ↦ ?_⟩, ?_⟩
  · rw [← stateSeq_shift dp x₀ u t, show k₀ + 1 + t = k₀ + (t + 1) by omega]
    exact h (t + 1) (Nat.succ_lt_succ ht)
  · rintro ⟨h0, htail⟩ (_ | t) ht
    · simpa using h0
    · have ht' := htail t (Nat.lt_of_succ_lt_succ ht)
      rwa [← stateSeq_shift dp x₀ u t, show k₀ + 1 + t = k₀ + (t + 1) by omega] at ht'

/-- Finite-horizon Bellman value function `V_{k₀}^{(n)}(x)` defined recursively via the Bellman
equation (`eq:DP_3`) over nonempty finite admissible action sets `admFin k x : Finset U`. -/
noncomputable def DeterministicDP.bellmanVal (dp : DeterministicDP X U)
    (admFin : ℕ → X → Finset U) (hne : ∀ k x, (admFin k x).Nonempty) : ℕ → ℕ → X → ℝ
  | _, 0, _ => 0
  | k₀, n + 1, x => ((admFin k₀ x).image fun u ↦
      dp.reward k₀ u + dp.bellmanVal admFin hne (k₀ + 1) n (dp.trans x u)).max'
      ((hne k₀ x).image _)

@[simp] lemma DeterministicDP.bellmanVal_zero (dp : DeterministicDP X U)
    (admFin : ℕ → X → Finset U) (hne : ∀ k x, (admFin k x).Nonempty) (k₀ : ℕ) (x : X) :
    dp.bellmanVal admFin hne k₀ 0 x = 0 := by exact bellmanVal.eq_1 dp admFin hne k₀ x

lemma DeterministicDP.bellmanVal_succ (dp : DeterministicDP X U)
    (admFin : ℕ → X → Finset U) (hne : ∀ k x, (admFin k x).Nonempty) (k₀ n : ℕ) (x : X) :
    dp.bellmanVal admFin hne k₀ (n + 1) x = ((admFin k₀ x).image fun u ↦
      dp.reward k₀ u + dp.bellmanVal admFin hne (k₀ + 1) n (dp.trans x u)).max'
      ((hne k₀ x).image _) := by exact bellmanVal.eq_2 dp admFin hne k₀ x n

/-- One-step Bellman inequality: every admissible action `u ∈ admFin k₀ x` yields stage reward plus
continuation value at most `bellmanVal (n + 1) x`. -/
theorem DeterministicDP.reward_add_bellmanVal_le (dp : DeterministicDP X U)
    (admFin : ℕ → X → Finset U) (hne : ∀ k x, (admFin k x).Nonempty)
    (k₀ n : ℕ) (x : X) {u : U} (hu : u ∈ admFin k₀ x) :
    dp.reward k₀ u + dp.bellmanVal admFin hne (k₀ + 1) n (dp.trans x u) ≤
      dp.bellmanVal admFin hne k₀ (n + 1) x := by
  classical rw [bellmanVal_succ]
  exact Finset.le_max' ((admFin k₀ x).image fun u' ↦
    dp.reward k₀ u' + dp.bellmanVal admFin hne (k₀ + 1) n (dp.trans x u')) _
    (Finset.mem_image.mpr ⟨u, hu, rfl⟩)

/-- **Bellman verification theorem (upper bound)**: for every admissible finite-horizon action
sequence `u`, its total reward is bounded above by the Bellman value function `bellmanVal`. -/
theorem DeterministicDP.bellmanVal_ge_trajectoryReward (dp : DeterministicDP X U)
    (admFin : ℕ → X → Finset U) (hne : ∀ k x, (admFin k x).Nonempty)
    (k₀ n : ℕ) (x₀ : X) {u : ℕ → U}
    (hadm : dp.IsAdmissibleSeq (fun k x ↦ (admFin k x : Set U)) k₀ n x₀ u) :
    dp.trajectoryReward k₀ n u ≤ dp.bellmanVal admFin hne k₀ n x₀ := by
  induction n generalizing k₀ x₀ u with
  | zero => simp
  | succ n ih =>
    rw [isAdmissibleSeq_succ_iff] at hadm; rw [trajectoryReward_succ]
    linarith [ih (k₀ + 1) (dp.trans x₀ (u 0)) hadm.2,
      dp.reward_add_bellmanVal_le admFin hne k₀ n x₀ hadm.1]

/-- **Bellman optimality attainment**: for every horizon `n`, initial stage `k₀`, and initial state
`x₀`, there exists an admissible action sequence attaining `bellmanVal` exactly. -/
theorem DeterministicDP.exists_policy_attaining_bellmanVal (dp : DeterministicDP X U)
    (admFin : ℕ → X → Finset U) (hne : ∀ k x, (admFin k x).Nonempty) (k₀ n : ℕ) (x₀ : X) :
    ∃ u : ℕ → U, dp.IsAdmissibleSeq (fun k x ↦ (admFin k x : Set U)) k₀ n x₀ u ∧
      dp.trajectoryReward k₀ n u = dp.bellmanVal admFin hne k₀ n x₀ := by
  classical
  induction n generalizing k₀ x₀ with
  | zero =>
    obtain ⟨u₀, _⟩ := hne k₀ x₀
    exact ⟨fun _ ↦ u₀, dp.isAdmissibleSeq_zero _ k₀ x₀ _, by simp⟩
  | succ n ih =>
    obtain ⟨u₀, hu₀Mem, hu₀Eq⟩ := Finset.mem_image.mp (Finset.max'_mem
      ((admFin k₀ x₀).image fun u ↦
        dp.reward k₀ u + dp.bellmanVal admFin hne (k₀ + 1) n (dp.trans x₀ u))
      ((hne k₀ x₀).image _))
    obtain ⟨uTail, huTailAdm, huTailEq⟩ := ih (k₀ + 1) (dp.trans x₀ u₀)
    refine ⟨fun t ↦ match t with | 0 => u₀ | t + 1 => uTail t,
      (dp.isAdmissibleSeq_succ_iff _ k₀ n x₀ _).mpr ⟨hu₀Mem, huTailAdm⟩, ?_⟩
    rw [trajectoryReward_succ]
    change dp.reward k₀ u₀ + dp.trajectoryReward (k₀ + 1) n uTail = _
    rw [huTailEq, hu₀Eq, bellmanVal_succ]

/-- **Finite-horizon separability (`eq:DP_sep` finite-horizon counterpart)**: when the admissible
action set `admFin k` does not depend on the state `x`, the Bellman value function is independent
of `x` and equals the sum of independent stage maxima `∑ t < n, max_{u ∈ admFin (k₀ + t)} F(u)`. -/
theorem DeterministicDP.bellmanVal_separable_eq (dp : DeterministicDP X U)
    (admFin : ℕ → Finset U) (hne : ∀ k, (admFin k).Nonempty) (k₀ n : ℕ) (x : X) :
    dp.bellmanVal (fun k _ ↦ admFin k) (fun k _ ↦ hne k) k₀ n x =
      ∑ t ∈ Finset.range n,
        ((admFin (k₀ + t)).image (dp.reward (k₀ + t))).max' ((hne (k₀ + t)).image _) := by
  classical
  induction n generalizing k₀ x with
  | zero => simp
  | succ n ih =>
    let stageMax : ℕ → ℝ := fun m ↦ ((admFin m).image (dp.reward m)).max' ((hne m).image _)
    have htail : ∀ u : U,
        dp.bellmanVal (fun k _ ↦ admFin k) (fun k _ ↦ hne k) (k₀ + 1) n (dp.trans x u) =
          ∑ t ∈ Finset.range n, stageMax (k₀ + 1 + t) := fun u ↦ ih (k₀ + 1) (dp.trans x u)
    have hsumRhs : (∑ t ∈ Finset.range (n + 1), stageMax (k₀ + t)) =
        stageMax k₀ + ∑ t ∈ Finset.range n, stageMax (k₀ + 1 + t) := by
      rw [Finset.sum_range_succ', add_comm, add_zero]
      exact congrArg (stageMax k₀ + ·)
        (Finset.sum_congr rfl fun t _ ↦ by rw [show k₀ + (t + 1) = k₀ + 1 + t by omega])
    rw [bellmanVal_succ, hsumRhs]
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; rw [htail u]
      linarith [Finset.le_max' ((admFin k₀).image (dp.reward k₀)) _
        (Finset.mem_image.mpr ⟨u, hu, rfl⟩)]
    · obtain ⟨u₀, hu₀, hmax⟩ :=
        Finset.mem_image.mp (Finset.max'_mem _ ((hne k₀).image (dp.reward k₀)))
      have hle := dp.reward_add_bellmanVal_le (fun k _ ↦ admFin k) (fun k _ ↦ hne k) k₀ n x hu₀
      rw [htail u₀, bellmanVal_succ, show dp.reward k₀ u₀ = stageMax k₀ from hmax] at hle
      exact hle

end FiniteHorizonBellman

/-! ### 2. Infinite-horizon Bellman equation and separability (`eq:DP_1`–`eq:DP_sep`) -/

section InfiniteHorizonBellman
variable {X U : Type*}

/-- Infinite-horizon value function `V_{k₀}(x₀) = sup_{u} ∑'_{t=0}^∞ F_{k₀+t}(u_t)` over all
sequences `u : ℕ → U` satisfying `∀ t, u t ∈ adm (k₀ + t) (stateSeq x₀ u t)` (`eq:DP_1`). -/
noncomputable def infHorizonVal (dp : DeterministicDP X U) (adm : ℕ → X → Set U)
    (k₀ : ℕ) (x₀ : X) : ℝ :=
  sSup {v : ℝ | ∃ u : ℕ → U,
    (∀ t, u t ∈ adm (k₀ + t) (dp.stateSeq x₀ u t)) ∧ v = ∑' t : ℕ, dp.reward (k₀ + t) (u t)}

lemma infHorizonVal_def (dp : DeterministicDP X U) (adm : ℕ → X → Set U) (k₀ : ℕ) (x₀ : X) :
    infHorizonVal dp adm k₀ x₀ =
      sSup {v : ℝ | ∃ u : ℕ → U, (∀ t, u t ∈ adm (k₀ + t) (dp.stateSeq x₀ u t)) ∧
        v = ∑' t : ℕ, dp.reward (k₀ + t) (u t)} := by unfold infHorizonVal; rfl

private lemma summable_shift {M : ℕ → ℝ} (hM : Summable M) (k₀ : ℕ) :
    Summable (fun t : ℕ ↦ M (k₀ + t)) := by
  simpa [Function.comp_def, add_comm] using hM.comp_injective (add_right_injective k₀)

private lemma summable_reward_of_majorant {dp : DeterministicDP X U} {M : ℕ → ℝ}
    (hM : Summable M) (hbdd : ∀ k u, |dp.reward k u| ≤ M k) (k₀ : ℕ) (u : ℕ → U) :
    Summable (fun t : ℕ ↦ dp.reward (k₀ + t) (u t)) :=
  Summable.of_norm_bounded (summable_shift hM k₀)
    fun t ↦ by simpa [Real.norm_eq_abs] using hbdd (k₀ + t) (u t)

private lemma tsum_reward_le_majorant {dp : DeterministicDP X U} {M : ℕ → ℝ}
    (hM : Summable M) (hbdd : ∀ k u, |dp.reward k u| ≤ M k) (k₀ : ℕ) (u : ℕ → U) :
    ∑' t : ℕ, dp.reward (k₀ + t) (u t) ≤ ∑' t : ℕ, M (k₀ + t) :=
  (summable_reward_of_majorant hM hbdd k₀ u).tsum_le_tsum
    (fun t ↦ (le_abs_self _).trans (hbdd (k₀ + t) (u t))) (summable_shift hM k₀)

private lemma tsum_reward_split {dp : DeterministicDP X U} {M : ℕ → ℝ}
    (hM : Summable M) (hbdd : ∀ k u, |dp.reward k u| ≤ M k) (k₀ : ℕ) (u : ℕ → U) :
    ∑' t : ℕ, dp.reward (k₀ + t) (u t) =
      dp.reward k₀ (u 0) + ∑' t : ℕ, dp.reward (k₀ + 1 + t) (u (t + 1)) := by
  rw [(summable_reward_of_majorant hM hbdd k₀ u).tsum_eq_zero_add]
  exact congrArg (dp.reward k₀ (u 0) + ·)
    (tsum_congr fun t ↦ by rw [show k₀ + (t + 1) = k₀ + 1 + t by omega])

private lemma rewardSet_nonempty (dp : DeterministicDP X U) (adm : ℕ → X → Set U)
    (hne : ∀ k x, (adm k x).Nonempty) (k : ℕ) (x : X) :
    {v : ℝ | ∃ u : ℕ → U, (∀ t, u t ∈ adm (k + t) (dp.stateSeq x u t)) ∧
      v = ∑' t : ℕ, dp.reward (k + t) (u t)}.Nonempty := by
  choose f hf using hne
  let step : ℕ → X × U := Nat.rec (x, f k x)
    fun t p ↦ let x' := dp.trans p.1 p.2; (x', f (k + (t + 1)) x')
  have hst : ∀ t, dp.stateSeq x (fun s ↦ (step s).2) t = (step t).1 := fun t ↦ by
    induction t with | zero => simp [step] | succ _ ih => simp [ih, step]
  exact ⟨_, fun s ↦ (step s).2, fun t ↦ by
    rw [hst t]; cases t with | zero => exact hf k x | succ t => exact hf (k + (t + 1)) _, rfl⟩

private lemma tsum_reward_le_infHorizonVal {dp : DeterministicDP X U} (adm : ℕ → X → Set U)
    {M : ℕ → ℝ} (hM : Summable M) (hbdd : ∀ k u, |dp.reward k u| ≤ M k)
    {k : ℕ} {x : X} {u : ℕ → U} (hu : ∀ t, u t ∈ adm (k + t) (dp.stateSeq x u t)) :
    ∑' t : ℕ, dp.reward (k + t) (u t) ≤ infHorizonVal dp adm k x := by
  rw [infHorizonVal_def]
  exact le_csSup ⟨∑' t : ℕ, M (k + t),
    by rintro _ ⟨u', _, rfl⟩; exact tsum_reward_le_majorant hM hbdd k u'⟩ ⟨u, hu, rfl⟩

/-- **Infinite-horizon Bellman recursion (`eq:DP_2`, `eq:DP_3`)**: under a uniform summable reward
majorant `M` and nonempty admissible sets `adm k x`, the infinite-horizon optimal value satisfies
`V_{k₀}(x₀) = sup_{u₀ ∈ adm k₀ x₀} (F_{k₀}(u₀) + V_{k₀+1}(G(x₀, u₀)))`. -/
theorem infHorizonVal_bellman_eq (dp : DeterministicDP X U) (adm : ℕ → X → Set U)
    (hne : ∀ k x, (adm k x).Nonempty)
    {M : ℕ → ℝ} (hM : Summable M) (hbdd : ∀ k u, |dp.reward k u| ≤ M k) (k₀ : ℕ) (x₀ : X) :
    infHorizonVal dp adm k₀ x₀ =
      sSup {r : ℝ | ∃ u₀ ∈ adm k₀ x₀,
        r = dp.reward k₀ u₀ + infHorizonVal dp adm (k₀ + 1) (dp.trans x₀ u₀)} := by
  let R : Set ℝ := {r : ℝ | ∃ u₀ ∈ adm k₀ x₀,
    r = dp.reward k₀ u₀ + infHorizonVal dp adm (k₀ + 1) (dp.trans x₀ u₀)}
  have hRne : R.Nonempty := let ⟨u₀, hu₀⟩ := hne k₀ x₀; ⟨_, u₀, hu₀, rfl⟩
  have hRbdd : BddAbove R := ⟨M k₀ + ∑' t : ℕ, M (k₀ + 1 + t), fun _ ⟨u₀, _, h⟩ ↦ h ▸
    add_le_add ((le_abs_self _).trans (hbdd k₀ u₀)) (by
      rw [infHorizonVal_def]
      exact csSup_le (rewardSet_nonempty dp adm hne (k₀ + 1) (dp.trans x₀ u₀))
        fun _ ⟨u, _, hu⟩ ↦ hu ▸ tsum_reward_le_majorant hM hbdd (k₀ + 1) u)⟩
  apply le_antisymm
  · rw [infHorizonVal_def]
    refine csSup_le (rewardSet_nonempty dp adm hne k₀ x₀) fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_
    have htail := tsum_reward_le_infHorizonVal adm hM hbdd (k := k₀ + 1) (x := dp.trans x₀ (u 0))
      (u := fun t ↦ u (t + 1)) fun t ↦ by
        rw [← stateSeq_shift dp x₀ u t, show k₀ + 1 + t = k₀ + (t + 1) by omega]; exact hu (t + 1)
    linarith [tsum_reward_split hM hbdd k₀ u, le_csSup hRbdd ⟨u 0, by simpa using hu 0, rfl⟩]
  · refine csSup_le hRne fun _ ⟨u₀, hu₀, h⟩ ↦ h ▸ ?_
    have hsub : infHorizonVal dp adm (k₀ + 1) (dp.trans x₀ u₀) ≤
        infHorizonVal dp adm k₀ x₀ - dp.reward k₀ u₀ := by
      rw [infHorizonVal_def]
      refine csSup_le (rewardSet_nonempty dp adm hne (k₀ + 1) (dp.trans x₀ u₀)) ?_
      rintro _ ⟨u', hu', rfl⟩
      let u : ℕ → U := fun t ↦ match t with | 0 => u₀ | t + 1 => u' t
      have huAdm : ∀ t, u t ∈ adm (k₀ + t) (dp.stateSeq x₀ u t) := fun t ↦ by
        cases t with
        | zero => simpa [u] using hu₀
        | succ t =>
          rw [stateSeq_shift dp x₀ u t, show k₀ + (t + 1) = k₀ + 1 + t by omega]; exact hu' t
      linarith [tsum_reward_split hM hbdd k₀ u, tsum_reward_le_infHorizonVal adm hM hbdd huAdm]
    linarith

/-- **Infinite-horizon separability (`eq:DP_sep`)**: when admissible sets do not depend on the
state (`adm k _ = U_k`) and stage rewards satisfy a uniform summable bound `|F_k(u)| ≤ M_k` with
`Summable M`, the infinite-horizon optimal value decomposes into the series of independent stage
suprema `V_0 = ∑'_{k=0}^∞ sup_{u ∈ U_k} F_k(u)`. -/
theorem infHorizonVal_separable_eq (dp : DeterministicDP X U) (adm : ℕ → Set U)
    (hne : ∀ k, (adm k).Nonempty)
    {M : ℕ → ℝ} (hM : Summable M) (hbdd : ∀ k u, |dp.reward k u| ≤ M k) (x₀ : X) :
    infHorizonVal dp (fun k _ ↦ adm k) 0 x₀ = ∑' k : ℕ, sSup ((dp.reward k) '' (adm k)) := by
  have hstageBdd : ∀ k, BddAbove ((dp.reward k) '' (adm k)) := fun k ↦
    ⟨M k, by rintro _ ⟨u, _, rfl⟩; exact (le_abs_self _).trans (hbdd k u)⟩
  have hstageNe : ∀ k, ((dp.reward k) '' (adm k)).Nonempty := fun k ↦ (hne k).image _
  have hsupSummable : Summable (fun k : ℕ ↦ sSup ((dp.reward k) '' (adm k))) := by
    refine Summable.of_norm_bounded hM fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_le]; obtain ⟨u, hu⟩ := hne k
    exact ⟨((abs_le.mp (hbdd k u)).1).trans (le_csSup (hstageBdd k) ⟨u, hu, rfl⟩),
      csSup_le (hstageNe k) (by rintro _ ⟨u', _, rfl⟩; exact (le_abs_self _).trans (hbdd k u'))⟩
  apply le_antisymm
  · rw [infHorizonVal_def]
    refine csSup_le (rewardSet_nonempty dp (fun k _ ↦ adm k) (fun k _ ↦ hne k) 0 x₀) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsum : Summable (fun t : ℕ ↦ dp.reward t (u t)) := by
      simpa using summable_reward_of_majorant hM hbdd 0 u
    simpa only [zero_add] using hsum.tsum_le_tsum
      (fun t ↦ le_csSup (hstageBdd t) ⟨u t, by simpa using hu t, rfl⟩) hsupSummable
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hgeom : Summable (fun k : ℕ ↦ (ε / 2) * ((1 : ℝ) / 2) ^ k) :=
      summable_geometric_two.mul_left (ε / 2)
    have hgeomSum : ∑' k : ℕ, (ε / 2) * ((1 : ℝ) / 2) ^ k = ε := by
      rw [tsum_mul_left, tsum_geometric_two]; ring
    have hex : ∀ k : ℕ, ∃ u ∈ adm k,
        sSup ((dp.reward k) '' (adm k)) - (ε / 2) * ((1 : ℝ) / 2) ^ k < dp.reward k u := fun k ↦ by
      have hpos : 0 < (ε / 2) * ((1 : ℝ) / 2) ^ k := by positivity
      obtain ⟨r, ⟨u, hu, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hstageNe k) (sub_lt_self _ hpos)
      exact ⟨u, hu, hr⟩
    choose u huAdm huLt using hex
    have hle1 : (∑' k : ℕ, sSup ((dp.reward k) '' (adm k))) - ε ≤ ∑' k : ℕ, dp.reward k (u k) := by
      rw [← hgeomSum, ← hsupSummable.tsum_sub hgeom]
      exact (hsupSummable.sub hgeom).tsum_le_tsum (fun k ↦ le_of_lt (huLt k))
        (by simpa using summable_reward_of_majorant hM hbdd 0 u)
    linarith [hle1, show ∑' k : ℕ, dp.reward k (u k) ≤ infHorizonVal dp (fun k _ ↦ adm k) 0 x₀ by
      simpa using tsum_reward_le_infHorizonVal (fun k _ ↦ adm k) hM hbdd (k := 0) (x := x₀)
        fun t ↦ by simpa using huAdm t]

end InfiniteHorizonBellman

/-! ### 3. Exact `DeterministicDP` instantiation of `CurbZoningInstance` -/

section CurbDeterministicDP
variable {T : ℕ} {N M : Type*} [Fintype N] [DecidableEq M] [Fintype M]

/-- Canonical `DeterministicDP` associated with a `CurbZoningInstance`, recording the previous
count-feasible stage assignment in `Option { a : N → M // P.SatisfiesStepTypeCount a }` (`none`
initially at `k = 0`) and evaluating `P.stageMIPReward` at each stage. -/
noncomputable def CurbZoningInstance.toDeterministicDP (P : CurbZoningInstance T N M) :
    DeterministicDP (Option { a : N → M // P.SatisfiesStepTypeCount a }) (N → M) where
  trans _ a := by classical exact if ha : P.SatisfiesStepTypeCount a then some ⟨a, ha⟩ else none
  reward := P.stageMIPReward

@[simp] lemma CurbZoningInstance.toDeterministicDP_trans (P : CurbZoningInstance T N M)
    (x : Option { a : N → M // P.SatisfiesStepTypeCount a }) (a : N → M) :
    P.toDeterministicDP.trans x a =
      by classical exact if ha : P.SatisfiesStepTypeCount a then some ⟨a, ha⟩ else none :=
  by unfold toDeterministicDP; rfl

@[simp] lemma CurbZoningInstance.toDeterministicDP_reward (P : CurbZoningInstance T N M) :
    P.toDeterministicDP.reward = P.stageMIPReward := by unfold toDeterministicDP; rfl

/-- Finite state-dependent admissible action set for `P.toDeterministicDP` at step `k` and state
`x`: enforces per-type count bounds `P.SatisfiesStepTypeCount a` for `k < T` together with the
inter-temporal switching bound `≤ P.changeBound` relative to `prev` whenever `x = some prev` and
`0 < k`. -/
noncomputable def CurbZoningInstance.curbDPAdmFin (P : CurbZoningInstance T N M) (k : ℕ)
    (x : Option { a : N → M // P.SatisfiesStepTypeCount a }) : Finset (N → M) := by
  classical exact if k < T then Finset.univ.filter fun a : N → M ↦ P.SatisfiesStepTypeCount a ∧
    ∀ prev, x = some prev → 0 < k →
      ((Finset.univ.filter fun j : N ↦ a j ≠ prev.1 j).card : ℝ) ≤ P.changeBound
  else Finset.univ

@[simp] lemma CurbZoningInstance.mem_curbDPAdmFin_iff (P : CurbZoningInstance T N M) {k : ℕ}
    {x : Option { a : N → M // P.SatisfiesStepTypeCount a }} {a : N → M} :
    a ∈ P.curbDPAdmFin k x ↔ (k < T → P.SatisfiesStepTypeCount a ∧
      ∀ prev, x = some prev → 0 < k →
        ((Finset.univ.filter fun j : N ↦ a j ≠ prev.1 j).card : ℝ) ≤ P.changeBound) := by
  classical unfold curbDPAdmFin; split_ifs with hk <;> simp [hk]

/-- When `0 ≤ P.changeBound` and at least one single-step count-feasible assignment exists, every
stage-state admissible set `P.curbDPAdmFin k x` is nonempty. -/
theorem CurbZoningInstance.curbDPAdmFin_nonempty (P : CurbZoningInstance T N M)
    (hb : 0 ≤ P.changeBound) (hstat : ∃ a₀ : N → M, P.SatisfiesStepTypeCount a₀)
    (k : ℕ) (x : Option { a : N → M // P.SatisfiesStepTypeCount a }) :
    (P.curbDPAdmFin k x).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hstat
  cases x with
  | none => exact ⟨a₀, P.mem_curbDPAdmFin_iff.mpr fun _ ↦ ⟨ha₀, by rintro _ ⟨⟩⟩⟩
  | some prev => exact ⟨prev.1, P.mem_curbDPAdmFin_iff.mpr fun _ ↦
      ⟨prev.2, by rintro _ ⟨⟩ _; simpa using hb⟩⟩

/-- **Exact DP trajectory-reward identity**: over horizon `T`, the DP trajectory reward of any
stage-action sequence `u : ℕ → (N → M)` on `P.toDeterministicDP` equals the pure-binary MIP
objective `P.pureBinaryMIPObj` of the corresponding one-hot schedule. -/
theorem CurbZoningInstance.trajectoryReward_toDeterministicDP_eq
    (P : CurbZoningInstance T N M) (u : ℕ → (N → M)) :
    P.toDeterministicDP.trajectoryReward 0 T u =
      P.pureBinaryMIPObj (oneHotOfAssign fun k : Fin T ↦ u k.1) := by
  rw [P.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward,
    DeterministicDP.trajectoryReward_def, toDeterministicDP_reward]
  simp [← Fin.sum_univ_eq_sum_range]

/-- **Exact DP admissibility equivalence**: a stage-action sequence `u : ℕ → (N → M)` is admissible
for `P.toDeterministicDP` over `T` steps from initial state `none` iff its induced one-hot schedule
satisfies pure-binary MIP feasibility (`eq:MIP_b`, `eq:MIP_c`, `eq:MIP_e`). -/
theorem CurbZoningInstance.isAdmissibleSeq_toDeterministicDP_iff
    (P : CurbZoningInstance T N M) (u : ℕ → (N → M)) :
    P.toDeterministicDP.IsAdmissibleSeq
      (fun k x ↦ (P.curbDPAdmFin k x : Set (N → M))) 0 T none u ↔
      P.IsPureBinaryFeasible (oneHotOfAssign fun k : Fin T ↦ u k.1) := by
  let a : Fin T → N → M := fun k ↦ u k.1
  have hstSucc : ∀ s (hs : P.SatisfiesStepTypeCount (u s)),
      P.toDeterministicDP.stateSeq none u (s + 1) = some ⟨u s, hs⟩ := fun s hs ↦ by
    classical simp only [DeterministicDP.stateSeq_succ, toDeterministicDP_trans]; split_ifs; rfl
  rw [DeterministicDP.isAdmissibleSeq_iff]
  constructor
  · intro hadm
    have hstep : ∀ t < T, P.SatisfiesStepTypeCount (u t) := fun t ht ↦
      (P.mem_curbDPAdmFin_iff.mp (by simpa using hadm t ht) ht).1
    refine (P.isPureBinaryFeasible_iff).mpr
      ⟨isBinaryOneHot_oneHotOfAssign a, (P.satisfiesChangeBound_iff).mpr fun k ↦ ?_,
        (P.satisfiesTypeCountBounds_iff).mpr fun k i ↦ ?_⟩
    · rw [stepChangeCount_oneHotOfAssign_eq, switchCard_def]
      exact (P.mem_curbDPAdmFin_iff.mp (by simpa using hadm (k.1 + 1) (by omega)) (by omega)).2
        ⟨u k.1, hstep k.1 (by omega)⟩ (hstSucc k.1 (hstep k.1 (by omega))) (Nat.succ_pos _)
    · simpa only [typeCount_apply, oneHotOfAssign_apply, a] using
        (P.satisfiesStepTypeCount_iff).mp (hstep k.1 k.2) i
  · intro hfeas
    rcases (P.isPureBinaryFeasible_iff).mp hfeas with ⟨_, hchg, hcnt⟩
    have hstep : ∀ t (ht : t < T), P.SatisfiesStepTypeCount (u t) := fun t ht ↦
      (P.satisfiesStepTypeCount_iff).mpr fun i ↦ by
        simpa only [typeCount_apply, oneHotOfAssign_apply, a] using
          (P.satisfiesTypeCountBounds_iff).mp hcnt ⟨t, ht⟩ i
    intro t ht; rw [zero_add, Finset.mem_coe, P.mem_curbDPAdmFin_iff]
    refine fun _ ↦ ⟨hstep t ht, fun prev hprev _ ↦ ?_⟩
    cases t with | zero => omega | succ s =>
      have hprevEq : prev.1 = u s := congrArg Subtype.val
        (Option.some.inj ((hstSucc s (hstep s (by omega))).symm.trans hprev)).symm
      have hc := (stepChangeCount_oneHotOfAssign_eq a ⟨s, by omega⟩).symm.trans_le
        ((P.satisfiesChangeBound_iff).mp hchg ⟨s, by omega⟩)
      rw [switchCard_def] at hc; simpa only [hprevEq, a] using hc

/-- **Exact Bellman optimality for the curb-zoning MIP (`eq:MIP_opt` = `eq:DP_3`)**: when
`0 ≤ P.regWeight`, `0 ≤ P.changeBound`, and a count-feasible single-step assignment exists, there
exists `aStar : Fin T → N → M` whose one-hot schedule is globally optimal for the full MIP and
whose objective value equals the finite-horizon Bellman value `bellmanVal` of `P.toDeterministicDP`
from initial state `none`. -/
theorem CurbZoningInstance.exists_isMIPOptimal_eq_bellmanVal (P : CurbZoningInstance T N M)
    (hρ : 0 ≤ P.regWeight) (hb : 0 ≤ P.changeBound)
    (hstat : ∃ a₀ : N → M, P.SatisfiesStepTypeCount a₀) :
    ∃ aStar : Fin T → N → M,
      P.IsMIPOptimal (oneHotOfAssign aStar) (P.distQuadForm (oneHotOfAssign aStar)) ∧
      P.pureBinaryMIPObj (oneHotOfAssign aStar) =
        P.toDeterministicDP.bellmanVal P.curbDPAdmFin
          (P.curbDPAdmFin_nonempty hb hstat) 0 T none := by
  let hne := P.curbDPAdmFin_nonempty hb hstat
  obtain ⟨uStar, huStarAdm, huStarRew⟩ :=
    P.toDeterministicDP.exists_policy_attaining_bellmanVal P.curbDPAdmFin hne 0 T none
  let aStar : Fin T → N → M := fun k ↦ uStar k.1
  have haStarVal : P.pureBinaryMIPObj (oneHotOfAssign aStar) =
      P.toDeterministicDP.bellmanVal P.curbDPAdmFin hne 0 T none := by
    rw [← P.trajectoryReward_toDeterministicDP_eq uStar, huStarRew]
  refine ⟨aStar, (P.isMIPOptimal_iff).mpr ⟨P.isMIPFeasible_distQuadForm
    ((P.isAdmissibleSeq_toDeterministicDP_iff uStar).mp huStarAdm), fun u' w' h' ↦ ?_⟩, haStarVal⟩
  rcases (P.isMIPFeasible_iff).mp h' with ⟨hu'Pure, hw'Dist⟩
  obtain ⟨a', rfl, _⟩ :=
    (isBinaryOneHot_iff_existsUnique_assign u').mp ((P.isPureBinaryFeasible_iff).mp hu'Pure).1
  obtain ⟨a₀, _⟩ := hstat
  let u'Seq : ℕ → (N → M) := fun t ↦ if ht : t < T then a' ⟨t, ht⟩ else a₀
  have hu'Eq : (fun k : Fin T ↦ u'Seq k.1) = a' := by funext k; simp [u'Seq, k.2]
  have hbell := P.toDeterministicDP.bellmanVal_ge_trajectoryReward P.curbDPAdmFin hne 0 T none
    ((P.isAdmissibleSeq_toDeterministicDP_iff u'Seq).mpr (hu'Eq.symm ▸ hu'Pure))
  rw [P.trajectoryReward_toDeterministicDP_eq u'Seq, hu'Eq, ← haStarVal] at hbell
  exact le_trans (P.mipObj_le_pureBinaryMIPObj hρ hw'Dist)
    (hbell.trans_eq (P.pureBinaryMIPObj_apply (oneHotOfAssign aStar)))

end CurbDeterministicDP

/-! ### 4. Curb-zoning time-step separability bound, attainment, and strict coupling gap -/

section CurbSeparability
variable {T : ℕ} {N M : Type*} [Fintype M]

/-- At every time step `k` and curb `j`, any binary one-hot allocation achieves curb utility at most
`max_{i ∈ M} H_{k, j}^{(i)}`. -/
theorem CurbZoningInstance.curbUtility_le_max [Nonempty M] (P : CurbZoningInstance T N M)
    {u : Fin T → N → M → ℝ} (hu : IsBinaryOneHot u) (k : Fin T) (j : N) :
    P.curbUtility u k j ≤
      (Finset.univ.image fun i : M ↦ P.val k j i).max' (Finset.univ_nonempty.image _) := by
  classical
  obtain ⟨a, rfl, _⟩ := (isBinaryOneHot_iff_existsUnique_assign u).mp hu
  rw [P.curbUtility_oneHotOfAssign a k j]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a k j, Finset.mem_univ _, rfl⟩)

variable [Fintype N]

/-- Unconstrained maximum utility achievable at time step `k` by choosing the highest-valued zone
type at every curb space independently. -/
noncomputable def CurbZoningInstance.stageMaxUtility [Nonempty M]
    (P : CurbZoningInstance T N M) (k : Fin T) : ℝ :=
  ∑ j : N, (Finset.univ.image fun i : M ↦ P.val k j i).max' (Finset.univ_nonempty.image _)

lemma CurbZoningInstance.stageMaxUtility_def [Nonempty M]
    (P : CurbZoningInstance T N M) (k : Fin T) : P.stageMaxUtility k =
      ∑ j : N, (Finset.univ.image fun i : M ↦ P.val k j i).max' (Finset.univ_nonempty.image _) :=
  by unfold stageMaxUtility; rfl

/-- **Separable linear-utility upper bound**: for any binary one-hot allocation `u`, total linear
utility is bounded above by `∑ k, P.stageMaxUtility k`. -/
theorem CurbZoningInstance.totalUtility_le_sum_stageMaxUtility [Nonempty M]
    (P : CurbZoningInstance T N M) {u : Fin T → N → M → ℝ} (hu : IsBinaryOneHot u) :
    P.totalUtility u ≤ ∑ k : Fin T, P.stageMaxUtility k := by
  simp only [totalUtility_def, stageMaxUtility_def]
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ P.curbUtility_le_max hu k j

/-- **Exact unconstrained separability attainment (`eq:DP_sep` on `CurbZoningInstance`)**: some zone
assignment `a : Fin T → N → M` attains `∑ k, P.stageMaxUtility k` exactly. -/
theorem CurbZoningInstance.exists_assign_totalUtility_eq_sum_stageMaxUtility
    [DecidableEq M] [Nonempty M] (P : CurbZoningInstance T N M) :
    ∃ a : Fin T → N → M, P.totalUtility (oneHotOfAssign a) = ∑ k : Fin T, P.stageMaxUtility k := by
  have hex : ∀ (k : Fin T) (j : N), ∃ i : M, P.val k j i =
      (Finset.univ.image fun i' : M ↦ P.val k j i').max' (Finset.univ_nonempty.image _) :=
    fun k j ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ (Finset.univ_nonempty.image fun i' : M ↦ P.val k j i'))
      exact ⟨i, hi⟩
  choose a ha using hex
  exact ⟨a, by simp only [totalUtility_apply, curbUtility_oneHotOfAssign, stageMaxUtility_def, ha]⟩

/-- Concrete witness on `T = 2`, `N = Fin 2`, `M = ZoneType` showing that the inter-temporal
switching constraint (`eq:MIP_b`, `b = 0`) strictly separates the coupled MIP optimum from
`∑ k, P.stageMaxUtility k`. -/
theorem exists_strict_coupling_gap_witness :
    ∃ (P : CurbZoningInstance 2 (Fin 2) ZoneType),
      P.regWeight = 0 ∧ (∃ u, P.IsPureBinaryFeasible u) ∧
      ∀ u, P.IsPureBinaryFeasible u → P.totalUtility u < ∑ k : Fin 2, P.stageMaxUtility k := by
  let P : CurbZoningInstance 2 (Fin 2) ZoneType :=
    { val := fun k _ i ↦ if k = 0 then (match i with | .pp => 10 | .cv => 0 | .bus => 0)
        else (match i with | .pp => 0 | .cv => 10 | .bus => 0)
      changeBound := 0, lower := fun _ ↦ 0, upper := fun _ ↦ 2, distMat := 0, regWeight := 0 }
  refine ⟨P, rfl, ⟨oneHotOfAssign (fun _ _ ↦ .pp), (P.isPureBinaryFeasible_iff).mpr
    ⟨isBinaryOneHot_oneHotOfAssign _, (P.satisfiesChangeBound_iff).mpr fun k ↦ by
        rw [stepChangeCount_const],
      (P.satisfiesTypeCountBounds_iff).mpr fun k i ↦ by
        cases i <;> simp [P, oneHotOfAssign_apply]⟩⟩, fun u hu ↦ ?_⟩
  rcases (P.isPureBinaryFeasible_iff).mp hu with ⟨hbin, hchg, _⟩
  obtain ⟨a, rfl, _⟩ := (isBinaryOneHot_iff_existsUnique_assign u).mp hbin
  have hconst : ∀ j : Fin 2, a 1 j = a 0 j := fun j ↦ by
    by_contra hne
    have hch : (switchCard a ⟨0, by omega⟩ : ℝ) ≤ 0 := by
      simpa only [stepChangeCount_oneHotOfAssign_eq] using
        (P.satisfiesChangeBound_iff).mp hchg ⟨0, by omega⟩
    exact absurd (Nat.cast_pos.mpr (by
      rw [switchCard_def]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩))
      (not_lt.mpr hch)
  have hcurbLe : ∀ j : Fin 2,
      P.curbUtility (oneHotOfAssign a) 0 j + P.curbUtility (oneHotOfAssign a) 1 j ≤ 10 := fun j ↦ by
    rw [P.curbUtility_oneHotOfAssign a 0 j, P.curbUtility_oneHotOfAssign a 1 j, hconst j]
    cases a 0 j <;> norm_num [P]
  have h0j : ∀ j : Fin 2, (10 : ℝ) ≤
      (Finset.univ.image fun i : ZoneType ↦ P.val 0 j i).max' (Finset.univ_nonempty.image _) :=
    fun j ↦ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨.pp, Finset.mem_univ _, by simp [P]⟩)
  have h1j : ∀ j : Fin 2, (10 : ℝ) ≤
      (Finset.univ.image fun i : ZoneType ↦ P.val 1 j i).max' (Finset.univ_nonempty.image _) :=
    fun j ↦ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨.cv, Finset.mem_univ _, by simp [P]⟩)
  simp only [CurbZoningInstance.totalUtility_def, CurbZoningInstance.stageMaxUtility_def,
    Fin.sum_univ_two]
  linarith [hcurbLe 0, hcurbLe 1, h0j 0, h0j 1, h1j 0, h1j 1]

end CurbSeparability

end Papers.arxiv_2207_10232
