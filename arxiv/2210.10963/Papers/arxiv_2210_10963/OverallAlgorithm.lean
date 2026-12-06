module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Yong Zhou, Yuanming Shi, Chunxiao
   Jiang, Wei Zhang, "UAV-Assisted Multi-Cluster Over-the-Air Computation", arXiv:2210.10963
   (v1), https://arxiv.org/abs/2210.10963. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10963.Defs
public import Papers.arxiv_2210_10963.ProblemReformulation
public import Papers.arxiv_2210_10963.SchedulingDuality
public import Papers.arxiv_2210_10963.PowerAndNormFactor
public import Papers.arxiv_2210_10963.TrajectorySCA
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall BCD-SCA Algorithm, Repaired Integer Bisection, Initialization, and Orthogonal TDMA

Formalization of Section III.E (`Algo:BCD-SCA`, `Algo:main`, initialization procedures) and the
orthogonal TDMA benchmark (`Section:simulation`, multi-UAV benchmark) of
`multiUAV_draft.tex` (`arXiv:2210.10963v1`) under standard Lean
axioms:

1. **BCD-SCA algorithm for `\mathscr{P}_1` (`Algo:BCD-SCA`)**:
   - `BCDIterate`, `IsFeasibleIterate`, and `slotMseRatios` linking `\mathscr{P}_1` to
     `IsFeasibleSubA` (`isFeasibleP1_iff_isFeasibleSubA`).
   - Feasibility and non-increasing objective transitions for all four block subproblems
     (association, transmit power with `zeroUnscheduledPower`, closed-form normalizing factor
     `optNormFactor`/`optGammaOfNormFactor`, and SCA trajectory `IsFeasibleSubQSCA`).
   - Monotone convergence (`bcdScaSeq_converges`, `bcdScaSeq_sweep_converges`), a constructive
     `canonicalBcdScaSeq`, and a non-vacuous instantiation on `sampleAirCompNetwork`.
2. **Repaired integer bisection for `\mathscr{P}_2` (`Algo:main`)**:
   - `maxTaskUpperBound` (`⌊(M * N) / L⌋`) and infeasibility of `maxTaskUpperBound P + 1`.
   - `repairedBisectionStep` and `repairedBisectionIter` on `(0, maxTaskUpperBound P + 1)` using
     floor midpoints `(l + u) / 2` and termination `u ≤ l + 1`, proving invariant preservation,
     geometric contraction (`2 ^ k` bound), exact global optimality on antitone tests, and exact
     characterization of `\mathscr{P}_2` via `p2FeasibleTest`.
3. **Initialization & orthogonal transmission**:
   - `initEqualPower` (`P_{l,k} / D`) budget condition vs unconditional feasibility of
     `uniformBudgetPower` (`P_{l,k} / N`).
   - `circularTrajectory` and endpoint periodicity `q m 0 = q m (Fin.last N)` plus step speed bound.
   - `IsOrthogonalSchedule` (TDMA), binary embedding, zero active inter-cluster interference, and
     the interference-free orthogonal task ceiling `D ≤ N / L`.

## Source correspondence (`arXiv:2210.10963v1`, Sections III.E & IV.B)

- Algorithm 2: `BCDIterate`, `IsFeasibleIterate`, `IsBcdScaSweep`,
  `bcdScaSeq_converges`, `canonicalBcdScaStep`, `canonicalBcdScaSeq`.
- Algorithm 3: `maxTaskUpperBound`, `repairedBisectionStep`,
  `repairedBisectionIter`, `repairedBisectionIter_width_pow_two`,
  `repairedBisectionIter_eq_max_of_width_one`, `repairedBisectionIter_p2_optimal`.
- Initialization (`multiUAV_draft.tex:793-798`): `initEqualPower`,
  `withinPowerBudget_initEqualPower_iff`, `circularTrajectory`, `circularTrajectory_periodic`.
- Orthogonal transmission (`multiUAV_draft.tex:960-967`): `IsOrthogonalSchedule`,
  `IsOrthogonalSchedule.toBinary`, `activeInterference_eq_zero_of_orthogonal`,
  `minTasks_le_slots_div_clusters_of_orthogonal`.

## Formalization Notes

- Algorithm 3 (`multiUAV_draft.tex:763-774`) initializes `D_max = ⌊TM/(δL)⌋` with ceiling
  midpoint `⌈(D_min + D_max)/2⌉` and stopping rule `D_max - D_min ≤ 1`, which stops without
  testing `D_max` whenever `D_max ≥ 2` (for example `(0, 2)` steps to `(1, 2)` and terminates).
  Initializing at `(0, maxTaskUpperBound P + 1)` with floor midpoint `(l + u) / 2` in
  `repairedBisectionStep` yields exact termination at the true maximum.
- Power initialization (`multiUAV_draft.tex:794`) sets `p_k[n] = P_k / D`, which violates the
  total power budget `\eqref{Cons:power}` when `D < N` and `P_k > 0`; `uniformBudgetPower`
  (`P_k / N`) is unconditionally budget-feasible.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset Filter
open scoped Topology

/-! ### Algorithm 2: BCD-SCA Iterates, Block Transitions, and Monotone Convergence -/

section BCDSCA

/-- Iterate of Algorithm 2 holding cluster association, transmit power,
normalizing factor, UAV trajectory, and objective ratio `Γ`. -/
@[ext]
structure BCDIterate (P : AirCompNetwork) where
  /-- Cluster scheduling and UAV association variables `A`. -/
  assoc : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ
  /-- Device transmit powers `P`. -/
  power : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ
  /-- Receiver normalizing factors `η`. -/
  normFactor : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ
  /-- UAV horizontal trajectories `Q`. -/
  traj : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Epigraph MSE-ratio objective value `Γ`. -/
  gamma : ℝ

variable (P : AirCompNetwork)

/-- Feasibility of a BCD-SCA iterate for `\mathscr{P}_1(D)`. -/
def IsFeasibleIterate (D : ℕ) (it : BCDIterate P) : Prop :=
  IsFeasibleP1 P (D : ℝ) it.gamma it.assoc it.power it.normFactor it.traj

lemma isFeasibleIterate_def (D : ℕ) (it : BCDIterate P) :
    IsFeasibleIterate P D it =
      IsFeasibleP1 P (D : ℝ) it.gamma it.assoc it.power it.normFactor it.traj := by rfl

@[simp]
lemma isFeasibleIterate_iff {D : ℕ} {it : BCDIterate P} :
    IsFeasibleIterate P D it ↔
      IsFeasibleP1 P (D : ℝ) it.gamma it.assoc it.power it.normFactor it.traj := by
  rw [isFeasibleIterate_def]

section IterateAccessors

variable {P} {D : ℕ} {it : BCDIterate P}

lemma IsFeasibleIterate.gamma_nonneg (hit : IsFeasibleIterate P D it) : 0 ≤ it.gamma :=
  ((isFeasibleIterate_iff P).mp hit).gamma_nonneg P

lemma IsFeasibleIterate.binarySchedule (hit : IsFeasibleIterate P D it) :
    IsBinarySchedule P it.assoc :=
  ((isFeasibleP1_iff P).mp ((isFeasibleIterate_iff P).mp hit)).2.2.2.2.2

lemma IsFeasibleIterate.meetsMinTasks (hit : IsFeasibleIterate P D it) :
    MeetsMinTasks P it.assoc (D : ℝ) :=
  ((isFeasibleP1_iff P).mp ((isFeasibleIterate_iff P).mp hit)).2.1

lemma IsFeasibleIterate.withinPowerBudget (hit : IsFeasibleIterate P D it) :
    WithinPowerBudget P it.power :=
  ((isFeasibleP1_iff P).mp ((isFeasibleIterate_iff P).mp hit)).2.2.1

lemma IsFeasibleIterate.power_nonneg (hit : IsFeasibleIterate P D it) :
    ∀ l k n, 0 ≤ it.power l k n :=
  ((withinPowerBudget_iff P).mp hit.withinPowerBudget).1

lemma IsFeasibleIterate.feasibleTrajectory (hit : IsFeasibleIterate P D it) :
    IsFeasibleTrajectory P it.traj :=
  ((isFeasibleP1_iff P).mp ((isFeasibleIterate_iff P).mp hit)).2.2.2.1

lemma IsFeasibleIterate.nonnegNormFactor (hit : IsFeasibleIterate P D it) :
    IsNonnegNormFactor P it.normFactor :=
  ((isFeasibleP1_iff P).mp ((isFeasibleIterate_iff P).mp hit)).2.2.2.2.1

lemma IsFeasibleIterate.mse_le (hit : IsFeasibleIterate P D it)
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    clusterSlotMse P it.assoc it.power it.normFactor it.traj l n ≤
      it.gamma * P.mseThreshold l :=
  ((isFeasibleP1_iff P).mp ((isFeasibleIterate_iff P).mp hit)).1 l n

lemma IsFeasibleIterate.antitone_tasks {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (hit : IsFeasibleIterate P D₂ it) : IsFeasibleIterate P D₁ it :=
  (isFeasibleIterate_iff P).mpr
    (((isFeasibleIterate_iff P).mp hit).antitone_tasks P (Nat.cast_le.mpr hD))

lemma IsFeasibleIterate.toFeasibleP (hit : IsFeasibleIterate P D it) (hle : it.gamma ≤ 1) :
    IsFeasibleP P it.assoc it.power it.normFactor it.traj ∧ MeetsMinTasks P it.assoc (D : ℝ) := by
  refine ⟨(isFeasibleP_iff P).mpr ⟨fun l n ↦ ?_, hit.withinPowerBudget,
    hit.feasibleTrajectory, hit.nonnegNormFactor, hit.binarySchedule⟩, hit.meetsMinTasks⟩
  exact (hit.mse_le l n).trans (mul_le_of_le_one_left (P.mseThreshold_pos l).le hle)

end IterateAccessors

/-- Normalized per-UAV MSE ratio `mse_{l,m,n} / ε_l` fed into the scheduling subproblem
`\eqref{Subproblem:A original}`. -/
noncomputable def slotMseRatios
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  alignedSlotMse P p eta q l m n / P.mseThreshold l

lemma slotMseRatios_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    slotMseRatios P p eta q = fun l m n ↦ alignedSlotMse P p eta q l m n / P.mseThreshold l := by
  rfl

@[simp]
lemma slotMseRatios_apply
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    slotMseRatios P p eta q l m n = alignedSlotMse P p eta q l m n / P.mseThreshold l := by rfl

lemma slotMseRatios_nonneg
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ slotMseRatios P p eta q l m n :=
  div_nonneg (alignedSlotMse_nonneg P hp eta q l m n) (P.mseThreshold_pos l).le

lemma sum_slotMseRatios_eq_clusterSlotMse_div
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    (∑ m : Fin P.numUAVs, a l m n * slotMseRatios P p eta q l m n) =
      clusterSlotMse P a p eta q l n / P.mseThreshold l := by
  simp only [slotMseRatios_apply, mul_div_assoc', ← sum_div, clusterSlotMse_def]

/-- Equivalence between `\mathscr{P}_1(D)` feasibility and scheduling subproblem feasibility
`IsFeasibleSubA` on `slotMseRatios` when `(p, η, q)` are feasible. -/
theorem isFeasibleP1_iff_isFeasibleSubA {D : ℕ} {Γ : ℝ}
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
    (hp : WithinPowerBudget P p) (hq : IsFeasibleTrajectory P q)
    (heta : IsNonnegNormFactor P eta) :
    IsFeasibleP1 P (D : ℝ) Γ a p eta q ↔ IsFeasibleSubA P (slotMseRatios P p eta q) D Γ a := by
  rw [isFeasibleP1_iff, isFeasibleSubA_iff]
  simp_rw [sum_slotMseRatios_eq_clusterSlotMse_div, clusterSlotMse_div_le_iff]
  tauto

/-- Association block update (`Algo:BCD-SCA` step 1) preserves iterate feasibility. -/
theorem bcdAssocStep_feasible {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) {γ' : ℝ}
    {a' : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hsub : IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D γ' a') :
    IsFeasibleIterate P D ⟨a', it.power, it.normFactor, it.traj, γ'⟩ := by
  rw [isFeasibleIterate_iff]
  exact (isFeasibleP1_iff_isFeasibleSubA P hit.withinPowerBudget hit.feasibleTrajectory
    hit.nonnegNormFactor).mpr hsub

/-- Optimal ratio `optGammaFromAssoc` (`\eqref{Eq:Gamma-solution}`) upper-bounds any feasible ratio
for `IsFeasibleSubA`. -/
theorem bcdAssocStep_optGamma_le
    {mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} {D : ℕ} {γ₀ : ℝ}
    {a' : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hsub : IsFeasibleSubA P mseRatios D γ₀ a') :
    optGammaFromAssoc P mseRatios a' ≤ γ₀ :=
  (optGammaFromAssoc_le_iff P mseRatios a' γ₀).mpr ((isFeasibleSubA_iff P).mp hsub).2.2

/-- Updating `(Γ, A)` with `optGammaFromAssoc` for any binary schedule meeting `D` tasks yields a
feasible iterate. -/
theorem bcdAssocStep_optGamma_feasible {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it)
    {a' : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hbin : IsBinarySchedule P a') (hmin : MeetsMinTasks P a' (D : ℝ)) :
    IsFeasibleIterate P D
      ⟨a', it.power, it.normFactor, it.traj,
        optGammaFromAssoc P (slotMseRatios P it.power it.normFactor it.traj) a'⟩ :=
  bcdAssocStep_feasible P hit (isFeasibleSubA_optGammaFromAssoc P _ hbin hmin)

/-- Keeping `it.assoc` and evaluating `optGammaFromAssoc` preserves feasibility and does not
increase `gamma`. -/
theorem bcdAssocStep_keep_feasible_and_le {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) :
    let γ' := optGammaFromAssoc P (slotMseRatios P it.power it.normFactor it.traj) it.assoc
    IsFeasibleIterate P D ⟨it.assoc, it.power, it.normFactor, it.traj, γ'⟩ ∧ γ' ≤ it.gamma := by
  have hsub : IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D it.gamma
      it.assoc :=
    (isFeasibleP1_iff_isFeasibleSubA P hit.withinPowerBudget hit.feasibleTrajectory
      hit.nonnegNormFactor).mp ((isFeasibleIterate_iff P).mp hit)
  exact ⟨bcdAssocStep_optGamma_feasible P hit hit.binarySchedule hit.meetsMinTasks,
    bcdAssocStep_optGamma_le P hsub⟩

/-- Transmit-power block update (`Algo:BCD-SCA` step 2) preserves iterate feasibility. -/
theorem bcdPowerStep_feasible {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) {γ' : ℝ}
    {p' : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hsub : IsFeasibleSubP P it.assoc it.normFactor it.traj γ' p') :
    IsFeasibleIterate P D ⟨it.assoc, p', it.normFactor, it.traj, γ'⟩ := by
  rw [isFeasibleSubP_iff] at hsub
  rw [isFeasibleIterate_iff, isFeasibleP1_iff]
  exact ⟨hsub.2, hit.meetsMinTasks, hsub.1, hit.feasibleTrajectory, hit.nonnegNormFactor,
    hit.binarySchedule⟩

/-- Zeroing unscheduled transmit powers (`zeroUnscheduledPower`, `Remark \ref{power remark}`)
gives a feasible power-block transition without increasing `gamma`. -/
theorem bcdPowerStep_zeroUnscheduled_feasible {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) :
    IsFeasibleIterate P D
      ⟨it.assoc, zeroUnscheduledPower P it.assoc it.power, it.normFactor, it.traj, it.gamma⟩ := by
  have hsub : IsFeasibleSubP P it.assoc it.normFactor it.traj it.gamma it.power :=
    (isFeasibleSubP_iff P).mpr ⟨hit.withinPowerBudget, hit.mse_le⟩
  exact bcdPowerStep_feasible P hit (feasibleSubP_zeroUnscheduled P hit.binarySchedule hsub)

/-- Normalizing-factor block update (`Algo:BCD-SCA` step 3) preserves iterate feasibility. -/
theorem bcdNormFactorStep_feasible {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) {γ' : ℝ}
    {eta' : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hsub : IsFeasibleSubEta P it.assoc it.power it.traj γ' eta') :
    IsFeasibleIterate P D ⟨it.assoc, it.power, eta', it.traj, γ'⟩ := by
  rw [isFeasibleSubEta_iff] at hsub
  rw [isFeasibleIterate_iff, isFeasibleP1_iff]
  exact ⟨hsub.2, hit.meetsMinTasks, hit.withinPowerBudget, hit.feasibleTrajectory, hsub.1,
    hit.binarySchedule⟩

/-- Closed-form normalizing factor update (`optNormFactor`, `optGammaOfNormFactor`,
`\eqref{Solution:eta}`) unconditionally preserves feasibility and non-increases `gamma`. -/
theorem bcdNormFactorStep_opt_feasible_and_le {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) :
    let eta' := optNormFactor P it.assoc it.power it.traj
    let γ' := optGammaOfNormFactor P it.assoc it.power it.traj
    IsFeasibleIterate P D ⟨it.assoc, it.power, eta', it.traj, γ'⟩ ∧ γ' ≤ it.gamma := by
  have hopt := optNormFactor_isOptimal_subEta P hit.binarySchedule hit.power_nonneg it.traj
  have hprev : IsFeasibleSubEta P it.assoc it.power it.traj it.gamma it.normFactor :=
    (isFeasibleSubEta_iff P).mpr ⟨hit.nonnegNormFactor, hit.mse_le⟩
  exact ⟨bcdNormFactorStep_feasible P hit hopt.1, hopt.2 it.gamma it.normFactor hprev⟩

/-- Trajectory SCA block update (`Algo:BCD-SCA` step 4) preserves iterate feasibility via
`feasibleSubQSCA_to_feasibleSubQ`. -/
theorem bcdTrajStep_feasible {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) {γ' : ℝ}
    {q' : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
    {s' : (l' : Fin P.numClusters) → Fin (P.clusterSize l') → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hsub : IsFeasibleSubQSCA P it.assoc it.power it.normFactor it.traj γ' q' s') :
    IsFeasibleIterate P D ⟨it.assoc, it.power, it.normFactor, q', γ'⟩ := by
  have hq := feasibleSubQSCA_to_feasibleSubQ P hit.binarySchedule hit.power_nonneg
    ((isNonnegNormFactor_iff P).mp hit.nonnegNormFactor) hsub
  rw [isFeasibleSubQ_iff] at hq
  rw [isFeasibleIterate_iff, isFeasibleP1_iff]
  exact ⟨hq.2, hit.meetsMinTasks, hit.withinPowerBudget, hq.1, hit.nonnegNormFactor,
    hit.binarySchedule⟩

/-- The trajectory SCA subproblem around `it.traj` is always feasible at `(it.gamma, it.traj)`
via `feasibleSubQ_self_to_feasibleSubQSCA`. -/
theorem bcdTrajStep_self_subQSCA {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) :
    IsFeasibleSubQSCA P it.assoc it.power it.normFactor it.traj it.gamma it.traj
      (uavDistSq P it.traj) :=
  feasibleSubQ_self_to_feasibleSubQSCA P hit.binarySchedule hit.power_nonneg
    ((isFeasibleSubQ_iff P).mpr ⟨hit.feasibleTrajectory, hit.mse_le⟩)

/-- Full 4-block BCD-SCA sweep transition (`Algo:BCD-SCA`, lines 705–708) with non-increasing
objective values across the association, transmit power, normalizing factor, and SCA trajectory
subproblems. -/
def IsBcdScaSweep (D : ℕ) (it itNext : BCDIterate P) : Prop :=
  ∃ γ₁ γ₂ γ₃ s',
    IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D γ₁ itNext.assoc ∧
    γ₁ ≤ it.gamma ∧
    IsFeasibleSubP P itNext.assoc it.normFactor it.traj γ₂ itNext.power ∧
    γ₂ ≤ γ₁ ∧
    IsFeasibleSubEta P itNext.assoc itNext.power it.traj γ₃ itNext.normFactor ∧
    γ₃ ≤ γ₂ ∧
    IsFeasibleSubQSCA P itNext.assoc itNext.power itNext.normFactor it.traj
      itNext.gamma itNext.traj s' ∧
    itNext.gamma ≤ γ₃

lemma isBcdScaSweep_def (D : ℕ) (it itNext : BCDIterate P) :
    IsBcdScaSweep P D it itNext =
      (∃ γ₁ γ₂ γ₃ s',
        IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D γ₁ itNext.assoc ∧
        γ₁ ≤ it.gamma ∧
        IsFeasibleSubP P itNext.assoc it.normFactor it.traj γ₂ itNext.power ∧
        γ₂ ≤ γ₁ ∧
        IsFeasibleSubEta P itNext.assoc itNext.power it.traj γ₃ itNext.normFactor ∧
        γ₃ ≤ γ₂ ∧
        IsFeasibleSubQSCA P itNext.assoc itNext.power itNext.normFactor it.traj
          itNext.gamma itNext.traj s' ∧
        itNext.gamma ≤ γ₃) := by rfl

@[simp]
lemma isBcdScaSweep_iff {D : ℕ} {it itNext : BCDIterate P} :
    IsBcdScaSweep P D it itNext ↔
      ∃ γ₁ γ₂ γ₃ s',
        IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D γ₁ itNext.assoc ∧
        γ₁ ≤ it.gamma ∧
        IsFeasibleSubP P itNext.assoc it.normFactor it.traj γ₂ itNext.power ∧
        γ₂ ≤ γ₁ ∧
        IsFeasibleSubEta P itNext.assoc itNext.power it.traj γ₃ itNext.normFactor ∧
        γ₃ ≤ γ₂ ∧
        IsFeasibleSubQSCA P itNext.assoc itNext.power itNext.normFactor it.traj
          itNext.gamma itNext.traj s' ∧
        itNext.gamma ≤ γ₃ := by
  rw [isBcdScaSweep_def]

lemma IsBcdScaSweep.preserves {D : ℕ} {it itNext : BCDIterate P}
    (hit : IsFeasibleIterate P D it) (hsweep : IsBcdScaSweep P D it itNext) :
    IsFeasibleIterate P D itNext ∧ itNext.gamma ≤ it.gamma := by
  rcases (isBcdScaSweep_iff P).mp hsweep with
    ⟨γ₁, γ₂, γ₃, s', hA, h1, hP, h2, hEta, h3, hQ, h4⟩
  have hit₁ : IsFeasibleIterate P D ⟨itNext.assoc, it.power, it.normFactor, it.traj, γ₁⟩ :=
    bcdAssocStep_feasible P hit hA
  have hit₂ : IsFeasibleIterate P D ⟨itNext.assoc, itNext.power, it.normFactor, it.traj, γ₂⟩ :=
    bcdPowerStep_feasible P hit₁ hP
  have hit₃ :
      IsFeasibleIterate P D ⟨itNext.assoc, itNext.power, itNext.normFactor, it.traj, γ₃⟩ :=
    bcdNormFactorStep_feasible P hit₂ hEta
  have hit₄ : IsFeasibleIterate P D itNext := bcdTrajStep_feasible P hit₃ hQ
  exact ⟨hit₄, h4.trans (h3.trans (h2.trans h1))⟩

/-- Monotone convergence of any feasible, objective-nonincreasing BCD-SCA iterate sequence for
`\mathscr{P}_1(D)`. -/
theorem bcdScaSeq_converges {D : ℕ} {it : ℕ → BCDIterate P}
    (hinit : IsFeasibleIterate P D (it 0))
    (hstep : ∀ r, IsFeasibleIterate P D (it r) →
      IsFeasibleIterate P D (it (r + 1)) ∧ (it (r + 1)).gamma ≤ (it r).gamma) :
    (∀ r, IsFeasibleIterate P D (it r)) ∧
    (∀ r, 0 ≤ (it r).gamma) ∧
    Antitone (fun r ↦ (it r).gamma) ∧
    Tendsto (fun r ↦ (it r).gamma) atTop (𝓝 (⨅ r, (it r).gamma)) ∧
    0 ≤ ⨅ r, (it r).gamma := by
  have hfeas : ∀ r, IsFeasibleIterate P D (it r) := by
    intro r; induction r with
    | zero => exact hinit
    | succ r ih => exact (hstep r ih).1
  have hnonneg : ∀ r, 0 ≤ (it r).gamma := fun r ↦ (hfeas r).gamma_nonneg
  have hanti : Antitone (fun r ↦ (it r).gamma) :=
    antitone_nat_of_succ_le fun r ↦ (hstep r (hfeas r)).2
  have hbdd : BddBelow (Set.range fun r ↦ (it r).gamma) :=
    ⟨0, Set.forall_mem_range.mpr hnonneg⟩
  exact ⟨hfeas, hnonneg, hanti, tendsto_atTop_ciInf hanti hbdd, le_ciInf hnonneg⟩

/-- Monotone convergence corollary specialized to sequences whose consecutive terms satisfy
`IsBcdScaSweep`. -/
theorem bcdScaSeq_sweep_converges {D : ℕ} {it : ℕ → BCDIterate P}
    (hinit : IsFeasibleIterate P D (it 0))
    (hsweep : ∀ r, IsBcdScaSweep P D (it r) (it (r + 1))) :
    (∀ r, IsFeasibleIterate P D (it r)) ∧
    (∀ r, 0 ≤ (it r).gamma) ∧
    Antitone (fun r ↦ (it r).gamma) ∧
    Tendsto (fun r ↦ (it r).gamma) atTop (𝓝 (⨅ r, (it r).gamma)) ∧
    0 ≤ ⨅ r, (it r).gamma :=
  bcdScaSeq_converges P hinit fun r hr ↦ (hsweep r).preserves P hr

/-- Constructive BCD-SCA sweep combining `zeroUnscheduledPower`, closed-form `optNormFactor` /
`optGammaOfNormFactor`, and the SCA reference trajectory `it.traj`. -/
noncomputable def canonicalBcdScaStep (it : BCDIterate P) : BCDIterate P :=
  let p₁ := zeroUnscheduledPower P it.assoc it.power
  { assoc := it.assoc
    power := p₁
    normFactor := optNormFactor P it.assoc p₁ it.traj
    traj := it.traj
    gamma := optGammaOfNormFactor P it.assoc p₁ it.traj }

lemma canonicalBcdScaStep_def (it : BCDIterate P) :
    canonicalBcdScaStep P it =
      let p₁ := zeroUnscheduledPower P it.assoc it.power
      { assoc := it.assoc
        power := p₁
        normFactor := optNormFactor P it.assoc p₁ it.traj
        traj := it.traj
        gamma := optGammaOfNormFactor P it.assoc p₁ it.traj } := by rfl

@[simp]
lemma canonicalBcdScaStep_apply (it : BCDIterate P) :
    canonicalBcdScaStep P it =
      { assoc := it.assoc
        power := zeroUnscheduledPower P it.assoc it.power
        normFactor := optNormFactor P it.assoc (zeroUnscheduledPower P it.assoc it.power) it.traj
        traj := it.traj
        gamma :=
          optGammaOfNormFactor P it.assoc (zeroUnscheduledPower P it.assoc it.power) it.traj } := by
  rfl

/-- Sequence of iterates generated by repeatedly applying `canonicalBcdScaStep`. -/
noncomputable def canonicalBcdScaSeq (it₀ : BCDIterate P) (r : ℕ) : BCDIterate P :=
  (canonicalBcdScaStep P)^[r] it₀

lemma canonicalBcdScaSeq_def (it₀ : BCDIterate P) :
    canonicalBcdScaSeq P it₀ = fun r ↦ (canonicalBcdScaStep P)^[r] it₀ := by rfl

@[simp]
lemma canonicalBcdScaSeq_apply (it₀ : BCDIterate P) (r : ℕ) :
    canonicalBcdScaSeq P it₀ r = (canonicalBcdScaStep P)^[r] it₀ := by rfl

theorem canonicalBcdScaStep_isBcdScaSweep {D : ℕ} {it : BCDIterate P}
    (hit : IsFeasibleIterate P D it) :
    IsBcdScaSweep P D it (canonicalBcdScaStep P it) := by
  let γ₁ := optGammaFromAssoc P (slotMseRatios P it.power it.normFactor it.traj) it.assoc
  let p₁ := zeroUnscheduledPower P it.assoc it.power
  let eta₁ := optNormFactor P it.assoc p₁ it.traj
  let γ₃ := optGammaOfNormFactor P it.assoc p₁ it.traj
  have hsubA₀ : IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D it.gamma
      it.assoc :=
    (isFeasibleP1_iff_isFeasibleSubA P hit.withinPowerBudget hit.feasibleTrajectory
      hit.nonnegNormFactor).mp ((isFeasibleIterate_iff P).mp hit)
  have hsubA : IsFeasibleSubA P (slotMseRatios P it.power it.normFactor it.traj) D γ₁ it.assoc :=
    isFeasibleSubA_optGammaFromAssoc P _ hit.binarySchedule hit.meetsMinTasks
  have hγ₁ : γ₁ ≤ it.gamma := bcdAssocStep_optGamma_le P hsubA₀
  have hit₁ : IsFeasibleIterate P D ⟨it.assoc, it.power, it.normFactor, it.traj, γ₁⟩ :=
    bcdAssocStep_feasible P hit hsubA
  have hsubP₀ : IsFeasibleSubP P it.assoc it.normFactor it.traj γ₁ it.power :=
    (isFeasibleSubP_iff P).mpr ⟨hit₁.withinPowerBudget, hit₁.mse_le⟩
  have hsubP : IsFeasibleSubP P it.assoc it.normFactor it.traj γ₁ p₁ :=
    feasibleSubP_zeroUnscheduled P hit₁.binarySchedule hsubP₀
  have hit₂ : IsFeasibleIterate P D ⟨it.assoc, p₁, it.normFactor, it.traj, γ₁⟩ :=
    bcdPowerStep_feasible P hit₁ hsubP
  have hopt := optNormFactor_isOptimal_subEta P hit₂.binarySchedule hit₂.power_nonneg it.traj
  have hprev : IsFeasibleSubEta P it.assoc p₁ it.traj γ₁ it.normFactor :=
    (isFeasibleSubEta_iff P).mpr ⟨hit₂.nonnegNormFactor, hit₂.mse_le⟩
  have hγ₃ : γ₃ ≤ γ₁ := hopt.2 γ₁ it.normFactor hprev
  have hit₃ : IsFeasibleIterate P D ⟨it.assoc, p₁, eta₁, it.traj, γ₃⟩ :=
    bcdNormFactorStep_feasible P hit₂ hopt.1
  have hQ := bcdTrajStep_self_subQSCA P hit₃
  rw [isBcdScaSweep_iff]
  exact ⟨γ₁, γ₁, γ₃, uavDistSq P it.traj, hsubA, hγ₁, hsubP, le_rfl, hopt.1, hγ₃, hQ, le_rfl⟩

theorem canonicalBcdScaSeq_converges {D : ℕ} {it₀ : BCDIterate P}
    (hinit : IsFeasibleIterate P D it₀) :
    (∀ r, IsFeasibleIterate P D (canonicalBcdScaSeq P it₀ r)) ∧
    (∀ r, 0 ≤ (canonicalBcdScaSeq P it₀ r).gamma) ∧
    Antitone (fun r ↦ (canonicalBcdScaSeq P it₀ r).gamma) ∧
    Tendsto (fun r ↦ (canonicalBcdScaSeq P it₀ r).gamma) atTop
      (𝓝 (⨅ r, (canonicalBcdScaSeq P it₀ r).gamma)) ∧
    0 ≤ ⨅ r, (canonicalBcdScaSeq P it₀ r).gamma := by
  refine bcdScaSeq_converges P hinit fun r hr ↦ ?_
  have hr' : IsFeasibleIterate P D ((canonicalBcdScaStep P)^[r] it₀) := by simpa using hr
  have hs := (canonicalBcdScaStep_isBcdScaSweep P hr').preserves P hr'
  simpa [Function.iterate_succ_apply'] using hs

/-- Non-vacuous initial BCD-SCA iterate on `sampleAirCompNetwork` (`D = 2`, `Γ = 1`) built from
`sample_active_feasibleP`. -/
noncomputable def sampleInitIterate : BCDIterate sampleAirCompNetwork where
  assoc := activeDiagonalSchedule sampleAirCompNetwork
  power := uniformBudgetPower sampleAirCompNetwork
  normFactor := fun _ _ _ ↦ 10
  traj := spacedHoverTrajectory sampleAirCompNetwork 200
  gamma := 1

lemma sampleInitIterate_def :
    sampleInitIterate =
      { assoc := activeDiagonalSchedule sampleAirCompNetwork
        power := uniformBudgetPower sampleAirCompNetwork
        normFactor := fun _ _ _ ↦ 10
        traj := spacedHoverTrajectory sampleAirCompNetwork 200
        gamma := 1 } := by rfl

theorem sampleInitIterate_feasible : IsFeasibleIterate sampleAirCompNetwork 2 sampleInitIterate :=
  (isFeasibleIterate_iff _).mpr
    ((feasibleP_and_minTasks_iff_feasibleP1_one sampleAirCompNetwork).mp sample_active_feasibleP)

theorem sample_canonicalBcdScaSeq_converges :
    let seq := canonicalBcdScaSeq sampleAirCompNetwork sampleInitIterate
    (∀ r, IsFeasibleIterate sampleAirCompNetwork 2 (seq r)) ∧
    (∀ r, (seq r).gamma ≤ 1) ∧
    (∀ r, 0 ≤ (seq r).gamma) ∧
    Antitone (fun r ↦ (seq r).gamma) ∧
    Tendsto (fun r ↦ (seq r).gamma) atTop (𝓝 (⨅ r, (seq r).gamma)) ∧
    0 ≤ ⨅ r, (seq r).gamma ∧
    (⨅ r, (seq r).gamma) ≤ 1 := by
  intro seq
  obtain ⟨hfeas, hnn, hanti, htend, hinf⟩ :=
    canonicalBcdScaSeq_converges sampleAirCompNetwork sampleInitIterate_feasible
  have hle : ∀ r, (seq r).gamma ≤ 1 := fun r ↦ by
    have h0 : (seq 0).gamma = 1 := rfl
    exact h0 ▸ hanti (Nat.zero_le r)
  exact ⟨hfeas, hle, hnn, hanti, htend, hinf,
    (ciInf_le ⟨0, Set.forall_mem_range.mpr hnn⟩ 0).trans (hle 0)⟩

end BCDSCA

/-! ### Algorithm 3: Task Upper Bound and Repaired Integer Bisection -/

section IntegerBisection

variable (P : AirCompNetwork)

/-- Integer task-count upper bound `D_ub = ⌊(M * N) / L⌋` (`\eqref{Eq:upper Bound}`). -/
def maxTaskUpperBound : ℕ := (P.numUAVs * P.numSlots) / P.numClusters

lemma maxTaskUpperBound_def :
    maxTaskUpperBound P = (P.numUAVs * P.numSlots) / P.numClusters := by rfl

theorem feasibleP_tasks_le_maxTaskUpperBound {D : ℕ}
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP : IsFeasibleP P a p eta q) (hmin : MeetsMinTasks P a (D : ℝ)) :
    D ≤ maxTaskUpperBound P :=
  minTasks_le_div_clusters P ((isFeasibleP_iff P).mp hP).2.2.2.2 hmin

theorem feasibleP1_tasks_le_maxTaskUpperBound {D : ℕ} {Γ : ℝ}
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP1 : IsFeasibleP1 P (D : ℝ) Γ a p eta q) :
    D ≤ maxTaskUpperBound P :=
  minTasks_le_div_clusters P ((isFeasibleP1_iff P).mp hP1).2.2.2.2.2
    ((isFeasibleP1_iff P).mp hP1).2.1

theorem not_feasibleP_succ_maxTaskUpperBound :
    ¬ ∃ a p eta q,
      IsFeasibleP P a p eta q ∧ MeetsMinTasks P a ((maxTaskUpperBound P + 1 : ℕ) : ℝ) := by
  rintro ⟨a, p, eta, q, hP, hmin⟩
  have hle := feasibleP_tasks_le_maxTaskUpperBound P hP hmin
  omega

theorem not_feasibleP1_succ_maxTaskUpperBound :
    ¬ ∃ Γ a p eta q, IsFeasibleP1 P ((maxTaskUpperBound P + 1 : ℕ) : ℝ) Γ a p eta q := by
  rintro ⟨Γ, a, p, eta, q, hP1⟩
  have hle := feasibleP1_tasks_le_maxTaskUpperBound P hP1
  omega

theorem gammaOptWithTop_succ_maxTaskUpperBound :
    gammaOptWithTop P ((maxTaskUpperBound P + 1 : ℕ) : ℝ) = ⊤ :=
  gammaOptWithTop_eq_top P (not_feasibleP1_succ_maxTaskUpperBound P)

lemma zero_feasibleP1_zero :
    IsFeasibleP1 P (0 : ℝ) 0 0 0 0 (spacedHoverTrajectory P P.minSep) := by
  rw [isFeasibleP1_iff]
  refine ⟨fun l n ↦ ?_, (meetsMinTasks_iff P).mpr fun _ ↦ by simp, ?_,
    spacedHoverTrajectory_isFeasible P le_rfl,
    (isNonnegNormFactor_iff P).mpr fun _ _ _ ↦ le_rfl, ?_⟩
  · rw [clusterSlotMse_def]; simp
  · rw [withinPowerBudget_iff]
    exact ⟨fun _ _ _ ↦ le_rfl, fun l k ↦ by simpa using P.powerBudget_nonneg l k⟩
  · rw [isBinarySchedule_iff]
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ Or.inl rfl⟩

theorem gammaOptWithTop_zero_eq_zero : gammaOptWithTop P (0 : ℝ) = (0 : ℝ) := by
  have hfeas : ∃ Γ a p eta q, IsFeasibleP1 P (0 : ℝ) Γ a p eta q :=
    ⟨0, 0, 0, 0, spacedHoverTrajectory P P.minSep, zero_feasibleP1_zero P⟩
  rw [gammaOptWithTop_eq_coe P hfeas]
  congr 1
  refine le_antisymm ?_ (gammaOpt_nonneg P 0)
  rw [gammaOpt_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h.gamma_nonneg P⟩
    ⟨0, 0, 0, spacedHoverTrajectory P P.minSep, zero_feasibleP1_zero P⟩

/-- One step of the repaired integer bisection search using floor midpoint `(l + u) / 2` and
termination threshold `u ≤ l + 1`. -/
def repairedBisectionStep (P_test : ℕ → Bool) (lu : ℕ × ℕ) : ℕ × ℕ :=
  if lu.2 ≤ lu.1 + 1 then lu
  else
    let d := (lu.1 + lu.2) / 2
    if P_test d then (d, lu.2) else (lu.1, d)

lemma repairedBisectionStep_def (P_test : ℕ → Bool) :
    repairedBisectionStep P_test = fun lu ↦
      if lu.2 ≤ lu.1 + 1 then lu
      else
        let d := (lu.1 + lu.2) / 2
        if P_test d then (d, lu.2) else (lu.1, d) := by rfl

@[simp]
lemma repairedBisectionStep_apply (P_test : ℕ → Bool) (lu : ℕ × ℕ) :
    repairedBisectionStep P_test lu =
      if lu.2 ≤ lu.1 + 1 then lu
      else
        let d := (lu.1 + lu.2) / 2
        if P_test d then (d, lu.2) else (lu.1, d) := by rfl

/-- `k`-th bracket `(l_k, u_k)` of the repaired integer bisection search from `(l₀, u₀)`. -/
def repairedBisectionIter (P_test : ℕ → Bool) (l₀ u₀ k : ℕ) : ℕ × ℕ :=
  (repairedBisectionStep P_test)^[k] (l₀, u₀)

lemma repairedBisectionIter_def (P_test : ℕ → Bool) (l₀ u₀ : ℕ) :
    repairedBisectionIter P_test l₀ u₀ =
      fun k ↦ (repairedBisectionStep P_test)^[k] (l₀, u₀) := by rfl

@[simp]
lemma repairedBisectionIter_apply (P_test : ℕ → Bool) (l₀ u₀ k : ℕ) :
    repairedBisectionIter P_test l₀ u₀ k =
      (repairedBisectionStep P_test)^[k] (l₀, u₀) := by rfl

lemma repairedBisectionIter_zero (P_test : ℕ → Bool) (l₀ u₀ : ℕ) :
    repairedBisectionIter P_test l₀ u₀ 0 = (l₀, u₀) := by rfl

lemma repairedBisectionIter_succ (P_test : ℕ → Bool) (l₀ u₀ k : ℕ) :
    repairedBisectionIter P_test l₀ u₀ (k + 1) =
      repairedBisectionStep P_test (repairedBisectionIter P_test l₀ u₀ k) :=
  Function.iterate_succ_apply' (repairedBisectionStep P_test) k (l₀, u₀)

private lemma repairedBisectionStep_preserves (P_test : ℕ → Bool) {lu : ℕ × ℕ}
    (hlt : lu.1 < lu.2) (hl : P_test lu.1 = true) (hu : P_test lu.2 = false) :
    let lu' := repairedBisectionStep P_test lu
    lu'.1 < lu'.2 ∧ P_test lu'.1 = true ∧ P_test lu'.2 = false := by
  rw [repairedBisectionStep_apply]
  by_cases hstop : lu.2 ≤ lu.1 + 1
  · simp [hstop, hlt, hl, hu]
  · dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ (hstop h).elim]
    by_cases htest : P_test ((lu.1 + lu.2) / 2) = true
    · simp [htest, hu]; omega
    · have hfalse : P_test ((lu.1 + lu.2) / 2) = false := Bool.eq_false_iff.mpr htest
      simp [hfalse, hl]; omega

theorem repairedBisectionIter_invariant (P_test : ℕ → Bool) {l₀ u₀ : ℕ}
    (hlt : l₀ < u₀) (hl : P_test l₀ = true) (hu : P_test u₀ = false) (k : ℕ) :
    let lu := repairedBisectionIter P_test l₀ u₀ k
    lu.1 < lu.2 ∧ P_test lu.1 = true ∧ P_test lu.2 = false := by
  induction k with
  | zero => exact ⟨hlt, hl, hu⟩
  | succ k ih =>
      rw [repairedBisectionIter_succ]
      exact repairedBisectionStep_preserves P_test ih.1 ih.2.1 ih.2.2

lemma repairedBisectionStep_width_le (P_test : ℕ → Bool) {lu : ℕ × ℕ} (hw : 1 < lu.2 - lu.1) :
    (repairedBisectionStep P_test lu).2 - (repairedBisectionStep P_test lu).1 ≤
      (lu.2 - lu.1 + 1) / 2 := by
  rw [repairedBisectionStep_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
  dsimp only
  split_ifs <;> omega

theorem repairedBisectionIter_width_step_le (P_test : ℕ → Bool) (l₀ u₀ k : ℕ)
    (hw : 1 < (repairedBisectionIter P_test l₀ u₀ k).2 -
      (repairedBisectionIter P_test l₀ u₀ k).1) :
    (repairedBisectionIter P_test l₀ u₀ (k + 1)).2 -
        (repairedBisectionIter P_test l₀ u₀ (k + 1)).1 ≤
      ((repairedBisectionIter P_test l₀ u₀ k).2 -
        (repairedBisectionIter P_test l₀ u₀ k).1 + 1) / 2 := by
  rw [repairedBisectionIter_succ]
  exact repairedBisectionStep_width_le P_test hw

theorem repairedBisectionIter_width_pow_two (P_test : ℕ → Bool) :
    ∀ k l₀ u₀ : ℕ, l₀ < u₀ → u₀ - l₀ ≤ 2 ^ k →
      (repairedBisectionIter P_test l₀ u₀ k).2 -
        (repairedBisectionIter P_test l₀ u₀ k).1 = 1 := by
  intro k
  induction k with
  | zero =>
      intro l₀ u₀ hlt hle
      rw [repairedBisectionIter_zero]
      omega
  | succ k ih =>
      intro l₀ u₀ hlt hle
      rw [repairedBisectionIter_apply, Function.iterate_succ_apply]
      set lu₁ := repairedBisectionStep P_test (l₀, u₀)
      have hlt₁ : lu₁.1 < lu₁.2 := by
        dsimp [lu₁]; rw [repairedBisectionStep_apply]
        by_cases hstop : u₀ ≤ l₀ + 1
        · simp [hstop, hlt]
        · dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hstop h).elim]; split_ifs <;> omega
      have hw₁ : lu₁.2 - lu₁.1 ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        by_cases hstop : u₀ ≤ l₀ + 1
        · have heq : lu₁ = (l₀, u₀) := by
            dsimp [lu₁]; rw [repairedBisectionStep_apply]; simp [hstop]
          rw [heq]; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
        · have hw := repairedBisectionStep_width_le P_test (lu := (l₀, u₀)) (by omega)
          change lu₁.2 - lu₁.1 ≤ (u₀ - l₀ + 1) / 2 at hw
          omega
      simpa [repairedBisectionIter_apply] using ih lu₁.1 lu₁.2 hlt₁ hw₁

theorem repairedBisectionIter_eq_max_of_width_one (P_test : ℕ → Bool)
    (hanti : ∀ ⦃d₁ d₂ : ℕ⦄, d₁ ≤ d₂ → P_test d₂ = true → P_test d₁ = true)
    {l₀ u₀ k : ℕ} (hlt : l₀ < u₀) (hl : P_test l₀ = true) (hu : P_test u₀ = false)
    (hdone : (repairedBisectionIter P_test l₀ u₀ k).2 =
      (repairedBisectionIter P_test l₀ u₀ k).1 + 1) :
    let lₖ := (repairedBisectionIter P_test l₀ u₀ k).1
    P_test lₖ = true ∧ ∀ d : ℕ, P_test d = true → d ≤ lₖ := by
  intro lₖ
  have hinv := repairedBisectionIter_invariant P_test hlt hl hu k
  refine ⟨hinv.2.1, fun d hd ↦ ?_⟩
  by_contra hnot
  have hge : (repairedBisectionIter P_test l₀ u₀ k).2 ≤ d := by omega
  have htrue : P_test (repairedBisectionIter P_test l₀ u₀ k).2 = true := hanti hge hd
  rw [hinv.2.2] at htrue
  exact Bool.false_ne_true htrue

/-- Feasibility oracle `decide (Γ⋆(d) ≤ 1)` for `\mathscr{P}_2`. -/
noncomputable def p2FeasibleTest (d : ℕ) : Bool := by
  classical
  exact decide (gammaOptWithTop P (d : ℝ) ≤ (1 : ℝ))

lemma p2FeasibleTest_def :
    p2FeasibleTest P = fun d ↦ by
      classical
      exact decide (gammaOptWithTop P (d : ℝ) ≤ (1 : ℝ)) := by rfl

@[simp]
lemma p2FeasibleTest_eq_true_iff (d : ℕ) :
    p2FeasibleTest P d = true ↔ gammaOptWithTop P (d : ℝ) ≤ (1 : ℝ) := by
  classical
  simp [p2FeasibleTest]

lemma p2FeasibleTest_zero : p2FeasibleTest P 0 = true := by
  rw [p2FeasibleTest_eq_true_iff, Nat.cast_zero, gammaOptWithTop_zero_eq_zero]
  exact WithTop.coe_le_coe.mpr zero_le_one

lemma p2FeasibleTest_succ_maxTaskUpperBound :
    p2FeasibleTest P (maxTaskUpperBound P + 1) = false := by
  rw [Bool.eq_false_iff, ne_eq, p2FeasibleTest_eq_true_iff,
    gammaOptWithTop_succ_maxTaskUpperBound P]
  simp

lemma p2FeasibleTest_antitone {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h₂ : p2FeasibleTest P d₂ = true) :
    p2FeasibleTest P d₁ = true := by
  rw [p2FeasibleTest_eq_true_iff] at h₂ ⊢
  exact (gammaOptWithTop_mono P (Nat.cast_le.mpr hd)).trans h₂

/-- Exact global optimality of the repaired integer bisection on `\mathscr{P}_2` within
`⌈log₂ (maxTaskUpperBound P + 1)⌉` iterations. -/
theorem repairedBisectionIter_p2_optimal {k : ℕ} (hk : maxTaskUpperBound P + 1 ≤ 2 ^ k) :
    let dOpt := (repairedBisectionIter (p2FeasibleTest P) 0 (maxTaskUpperBound P + 1) k).1
    gammaOptWithTop P (dOpt : ℝ) ≤ (1 : ℝ) ∧
    (∀ d : ℕ, gammaOptWithTop P (d : ℝ) ≤ (1 : ℝ) → d ≤ dOpt) ∧
    (∀ a p eta q (d : ℕ), IsFeasibleP P a p eta q → MeetsMinTasks P a (d : ℝ) → d ≤ dOpt) ∧
    dOpt ≤ maxTaskUpperBound P := by
  intro dOpt
  have hlt : 0 < maxTaskUpperBound P + 1 := Nat.succ_pos _
  have hw := repairedBisectionIter_width_pow_two (p2FeasibleTest P) k 0
    (maxTaskUpperBound P + 1) hlt hk
  have hinv := repairedBisectionIter_invariant (p2FeasibleTest P) hlt (p2FeasibleTest_zero P)
    (p2FeasibleTest_succ_maxTaskUpperBound P) k
  have hdone : (repairedBisectionIter (p2FeasibleTest P) 0 (maxTaskUpperBound P + 1) k).2 =
      dOpt + 1 := by
    have hlt_k := hinv.1
    omega
  have hmax := repairedBisectionIter_eq_max_of_width_one (p2FeasibleTest P)
    (fun _ _ hd h₂ ↦ p2FeasibleTest_antitone P hd h₂) hlt (p2FeasibleTest_zero P)
    (p2FeasibleTest_succ_maxTaskUpperBound P) hdone
  have hle_opt : gammaOptWithTop P (dOpt : ℝ) ≤ (1 : ℝ) :=
    (p2FeasibleTest_eq_true_iff P dOpt).mp hmax.1
  have hmax_gamma : ∀ d : ℕ, gammaOptWithTop P (d : ℝ) ≤ (1 : ℝ) → d ≤ dOpt := fun d hd ↦
    hmax.2 d ((p2FeasibleTest_eq_true_iff P d).mpr hd)
  have hmax_feas : ∀ a p eta q (d : ℕ), IsFeasibleP P a p eta q →
      MeetsMinTasks P a (d : ℝ) → d ≤ dOpt := by
    intro a p eta q d hP hmin
    have hP1 : IsFeasibleP1 P (d : ℝ) 1 a p eta q :=
      (feasibleP_and_minTasks_iff_feasibleP1_one P).mp ⟨hP, hmin⟩
    have hcoe : gammaOptWithTop P (d : ℝ) = (gammaOpt P (d : ℝ) : WithTop ℝ) :=
      gammaOptWithTop_eq_coe P ⟨1, a, p, eta, q, hP1⟩
    have hle1 : gammaOptWithTop P (d : ℝ) ≤ (1 : ℝ) := by
      rw [hcoe]
      exact WithTop.coe_le_coe.mpr (gammaOpt_le_one_of_feasibleP P hP hmin)
    exact hmax_gamma d hle1
  have hub : dOpt ≤ maxTaskUpperBound P := by
    by_contra hgt
    have hge : maxTaskUpperBound P + 1 ≤ dOpt := by omega
    have htop := (gammaOptWithTop_mono P (Nat.cast_le.mpr hge)).trans hle_opt
    rw [gammaOptWithTop_succ_maxTaskUpperBound P] at htop
    simp at htop
  exact ⟨hle_opt, hmax_gamma, hmax_feas, hub⟩

theorem feasibleP_of_repairedBisection_lt_one (k : ℕ)
    (hlt : gammaOptWithTop P
      ((repairedBisectionIter (p2FeasibleTest P) 0 (maxTaskUpperBound P + 1) k).1 : ℝ) <
        (1 : ℝ)) :
    ∃ a p eta q, IsFeasibleP P a p eta q ∧
      MeetsMinTasks P a
        ((repairedBisectionIter (p2FeasibleTest P) 0 (maxTaskUpperBound P + 1) k).1 : ℝ) :=
  feasibleP_of_gammaOptWithTop_lt_one P hlt

end IntegerBisection

/-! ### Initialization Procedures and Orthogonal TDMA Benchmark -/

section InitializationAndTDMA

variable (P : AirCompNetwork)

/-- Equal transmit power initialization `p_{l,k}[n] = P_{l,k} / D` (`multiUAV_draft.tex:794`). -/
noncomputable def initEqualPower (D : ℕ)
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l)) (_n : Fin P.numSlots) : ℝ :=
  P.powerBudget l k / D

lemma initEqualPower_def (D : ℕ) :
    initEqualPower P D = fun l k _ ↦ P.powerBudget l k / D := by rfl

@[simp]
lemma initEqualPower_apply (D : ℕ) (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (n : Fin P.numSlots) :
    initEqualPower P D l k n = P.powerBudget l k / D := by rfl

lemma initEqualPower_numSlots_eq_uniformBudgetPower :
    initEqualPower P P.numSlots = uniformBudgetPower P := by
  funext l k n
  rw [initEqualPower_apply, uniformBudgetPower_apply]

theorem withinPowerBudget_uniformBudgetPower :
    WithinPowerBudget P (uniformBudgetPower P) := by
  rw [withinPowerBudget_iff]
  refine ⟨fun l k _ ↦ ?_, fun l k ↦ ?_⟩
  · rw [uniformBudgetPower_apply]
    exact div_nonneg (P.powerBudget_nonneg l k) (Nat.cast_nonneg _)
  · have hN : (P.numSlots : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.numSlots_pos).ne'
    simp only [uniformBudgetPower_apply, sum_const, card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN]

/-- Exact characterization of when `initEqualPower P D` (`P_{l,k} / D`) satisfies the total power
budget `\eqref{Cons:power}`: it holds iff `N ≤ D` or every device has `P_{l,k} = 0`. -/
theorem withinPowerBudget_initEqualPower_iff {D : ℕ} (hD : 0 < D) :
    WithinPowerBudget P (initEqualPower P D) ↔
      ∀ l k, (P.numSlots : ℝ) ≤ (D : ℝ) ∨ P.powerBudget l k = 0 := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [withinPowerBudget_iff]
  constructor
  · intro h l k
    have hsum := h.2 l k
    simp only [initEqualPower_apply, sum_const, card_fin, nsmul_eq_mul] at hsum
    rcases (P.powerBudget_nonneg l k).eq_or_lt with h0 | hpos
    · exact Or.inr h0.symm
    · left
      have hmul : (P.numSlots : ℝ) * P.powerBudget l k ≤ (D : ℝ) * P.powerBudget l k := by
        have : (P.numSlots : ℝ) * P.powerBudget l k / (D : ℝ) ≤ P.powerBudget l k := by
          simpa [mul_div_assoc] using hsum
        exact (div_le_iff₀ hDr).mp this |>.trans_eq (mul_comm _ _)
      exact le_of_mul_le_mul_right hmul hpos
  · intro h
    refine ⟨fun l k _ ↦ div_nonneg (P.powerBudget_nonneg l k) hDr.le, fun l k ↦ ?_⟩
    simp only [initEqualPower_apply, sum_const, card_fin, nsmul_eq_mul]
    rcases h l k with hND | h0
    · have hdiv : (P.numSlots : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDr).mpr hND
      calc (P.numSlots : ℝ) * (P.powerBudget l k / (D : ℝ))
          = ((P.numSlots : ℝ) / (D : ℝ)) * P.powerBudget l k := by ring
        _ ≤ 1 * P.powerBudget l k := mul_le_mul_of_nonneg_right hdiv (P.powerBudget_nonneg l k)
        _ = P.powerBudget l k := one_mul _
    · simp [h0]

/-- Circular initial UAV trajectory (`multiUAV_draft.tex:795-796`) around `center` of given
`radius` and per-UAV angular offset `phase m`. -/
noncomputable def circularTrajectory (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (phase : Fin P.numUAVs → ℝ) (m : Fin P.numUAVs)
    (t : Fin (P.numSlots + 1)) : EuclideanSpace ℝ (Fin 2) :=
  center + !₂[radius * Real.cos (2 * Real.pi * (t : ℝ) / P.numSlots + phase m),
    radius * Real.sin (2 * Real.pi * (t : ℝ) / P.numSlots + phase m)]

lemma circularTrajectory_def (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (phase : Fin P.numUAVs → ℝ) :
    circularTrajectory P center radius phase = fun m (t : Fin (P.numSlots + 1)) ↦
      center + !₂[radius * Real.cos (2 * Real.pi * (t : ℝ) / P.numSlots + phase m),
        radius * Real.sin (2 * Real.pi * (t : ℝ) / P.numSlots + phase m)] := by rfl

@[simp]
lemma circularTrajectory_apply (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (phase : Fin P.numUAVs → ℝ) (m : Fin P.numUAVs) (t : Fin (P.numSlots + 1)) :
    circularTrajectory P center radius phase m t =
      center + !₂[radius * Real.cos (2 * Real.pi * (t : ℝ) / P.numSlots + phase m),
        radius * Real.sin (2 * Real.pi * (t : ℝ) / P.numSlots + phase m)] := by rfl

/-- Endpoint periodicity `\eqref{Cons:Q position}` of `circularTrajectory`. -/
theorem circularTrajectory_periodic (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (phase : Fin P.numUAVs → ℝ) (m : Fin P.numUAVs) :
    circularTrajectory P center radius phase m 0 =
      circularTrajectory P center radius phase m (Fin.last P.numSlots) := by
  have hN : (P.numSlots : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.numSlots_pos).ne'
  simp only [circularTrajectory_apply, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
    zero_add, Fin.val_last]
  have hang : 2 * Real.pi * (P.numSlots : ℝ) / (P.numSlots : ℝ) + phase m =
      phase m + 2 * Real.pi := by
    field_simp [hN]; ring
  rw [hang, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma norm_euclideanTwo_cos_sin_diff (r θ₁ θ₀ : ℝ) :
    ‖(!₂[r * Real.cos θ₁, r * Real.sin θ₁] : EuclideanSpace ℝ (Fin 2)) -
        !₂[r * Real.cos θ₀, r * Real.sin θ₀]‖ =
      2 * |r| * |Real.sin ((θ₁ - θ₀) / 2)| := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  have htrig :
      (r * Real.cos θ₁ - r * Real.cos θ₀) ^ 2 + (r * Real.sin θ₁ - r * Real.sin θ₀) ^ 2 =
        r ^ 2 * (2 * Real.sin ((θ₁ - θ₀) / 2)) ^ 2 := by
    have hcos2 : Real.cos (θ₁ - θ₀) =
        Real.cos ((θ₁ - θ₀) / 2) ^ 2 - Real.sin ((θ₁ - θ₀) / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
        Real.cos_two_mul' ((θ₁ - θ₀) / 2)
    have hhalf := Real.sin_sq_add_cos_sq ((θ₁ - θ₀) / 2)
    have hcos : Real.cos (θ₁ - θ₀) = 1 - 2 * Real.sin ((θ₁ - θ₀) / 2) ^ 2 := by linarith
    have hsub := Real.cos_sub θ₁ θ₀
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h0 := Real.sin_sq_add_cos_sq θ₀
    nlinarith [hcos, hsub, h1, h0]
  rw [htrig, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Single-slot step distance bound for `circularTrajectory`. -/
theorem circularTrajectory_speed_le (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (phase : Fin P.numUAVs → ℝ) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    ‖circularTrajectory P center radius phase m (slotIdx P n) -
        circularTrajectory P center radius phase m (trajPrevIdx P n)‖ ≤
      2 * |radius| * Real.pi / P.numSlots := by
  have hNpos : (0 : ℝ) < P.numSlots := Nat.cast_pos.mpr P.numSlots_pos
  simp only [circularTrajectory_apply, add_sub_add_left_eq_sub, norm_euclideanTwo_cos_sin_diff]
  have hdiff :
      ((2 * Real.pi * ((slotIdx P n : Fin (P.numSlots + 1)) : ℝ) / P.numSlots + phase m) -
        (2 * Real.pi * ((trajPrevIdx P n : Fin (P.numSlots + 1)) : ℝ) / P.numSlots + phase m)) /
          2 = Real.pi / P.numSlots := by
    simp only [slotIdx_apply, trajPrevIdx_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [hdiff]
  have hsin : |Real.sin (Real.pi / P.numSlots)| ≤ Real.pi / P.numSlots :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (div_nonneg Real.pi_pos.le hNpos.le))
  calc 2 * |radius| * |Real.sin (Real.pi / P.numSlots)|
      ≤ 2 * |radius| * (Real.pi / P.numSlots) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = 2 * |radius| * Real.pi / P.numSlots := by ring

/-- Orthogonal TDMA cluster-UAV transmission schedule (`multiUAV_draft.tex:960-965`): at most one
cluster-UAV pair is active in any time slot `n`. -/
def IsOrthogonalSchedule (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  (∀ n, (∑ l : Fin P.numClusters, ∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
    ∀ l m n, a l m n = 0 ∨ a l m n = 1

lemma isOrthogonalSchedule_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsOrthogonalSchedule P a =
      ((∀ n, (∑ l : Fin P.numClusters, ∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
        ∀ l m n, a l m n = 0 ∨ a l m n = 1) := by rfl

@[simp]
lemma isOrthogonalSchedule_iff
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsOrthogonalSchedule P a ↔
      (∀ n, (∑ l : Fin P.numClusters, ∑ m : Fin P.numUAVs, a l m n) ≤ 1) ∧
        ∀ l m n, a l m n = 0 ∨ a l m n = 1 := by
  rw [isOrthogonalSchedule_def]

theorem IsOrthogonalSchedule.toBinary
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsOrthogonalSchedule P a) : IsBinarySchedule P a := by
  rw [isOrthogonalSchedule_iff] at ha
  rw [isBinarySchedule_iff]
  have ha0 : ∀ l m n, 0 ≤ a l m n := fun l m n ↦ by
    rcases ha.2 l m n with h | h <;> simp [h]
  refine ⟨fun l n ↦ ?_, fun m n ↦ ?_, ha.2⟩
  · exact (single_le_sum (fun l' _ ↦ sum_nonneg fun m _ ↦ ha0 l' m n) (mem_univ l)).trans
      (ha.1 n)
  · exact (sum_le_sum fun l _ ↦ single_le_sum (fun m' _ ↦ ha0 l m' n) (mem_univ m)).trans
      (ha.1 n)

/-- When cluster `l` is scheduled at slot `n` under an orthogonal TDMA schedule, no other cluster
can be active at slot `n`, so `activeInterference` vanishes. -/
theorem activeInterference_eq_zero_of_orthogonal
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsOrthogonalSchedule P a)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} (m : Fin P.numUAVs) {n : Fin P.numSlots}
    (hact : (∑ m' : Fin P.numUAVs, a l m' n) = 1) :
    activeInterference P a b q l m n = 0 := by
  rw [activeInterference_def]
  have hempty :
      univ.filter (fun j : Fin P.numClusters ↦
        (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro j _ ⟨hj1, hjne⟩
    have ha0 : ∀ l' m', 0 ≤ a l' m' n := fun l' m' ↦ by
      rcases ((isOrthogonalSchedule_iff P).mp ha).2 l' m' n with h | h <;> simp [h]
    have hnonneg : ∀ l' ∈ (univ : Finset (Fin P.numClusters)),
        0 ≤ ∑ m' : Fin P.numUAVs, a l' m' n := fun l' _ ↦ sum_nonneg fun m' _ ↦ ha0 l' m'
    have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({l, j} : Finset (Fin P.numClusters)))
      fun l' hl' _ ↦ hnonneg l' hl'
    rw [sum_pair hjne.symm, hact, hj1] at hsub
    linarith [((isOrthogonalSchedule_iff P).mp ha).1 n]
  rw [hempty, sum_empty]

theorem activeInterference_eq_zero_of_orthogonal_active
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsOrthogonalSchedule P a)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m₀ : Fin P.numUAVs} (m : Fin P.numUAVs) {n : Fin P.numSlots}
    (hact : activePair P a l m₀ n) :
    activeInterference P a b q l m n = 0 := by
  have hbin := (isBinarySchedule_iff P).mp ha.toBinary
  have ha0 : ∀ m', 0 ≤ a l m' n := fun m' ↦ by
    rcases hbin.2.2 l m' n with h | h <;> simp [h]
  have hge : 1 ≤ ∑ m' : Fin P.numUAVs, a l m' n := by
    rw [← (activePair_iff P).mp hact]
    exact single_le_sum (fun m' _ ↦ ha0 m') (mem_univ m₀)
  exact activeInterference_eq_zero_of_orthogonal P ha b q m (le_antisymm (hbin.1 l n) hge)

theorem interferencePower_zeroUnscheduled_eq_zero_of_orthogonal
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsOrthogonalSchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} (m : Fin P.numUAVs) {n : Fin P.numSlots}
    (hact : (∑ m' : Fin P.numUAVs, a l m' n) = 1) :
    interferencePower P (zeroUnscheduledPower P a p) q l m n = 0 := by
  rw [interferencePower_def]
  refine sum_eq_zero fun j hj ↦ sum_eq_zero fun i _ ↦ ?_
  have hjne : j ≠ l := (mem_erase.mp hj).1
  have ha0 : ∀ l' m', 0 ≤ a l' m' n := fun l' m' ↦ by
    rcases ((isOrthogonalSchedule_iff P).mp ha).2 l' m' n with h | h <;> simp [h]
  have hnonneg : ∀ l' ∈ (univ : Finset (Fin P.numClusters)),
      0 ≤ ∑ m' : Fin P.numUAVs, a l' m' n := fun l' _ ↦ sum_nonneg fun m' _ ↦ ha0 l' m'
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({l, j} : Finset (Fin P.numClusters)))
    fun l' hl' _ ↦ hnonneg l' hl'
  rw [sum_pair hjne.symm, hact] at hsub
  have hj_le0 : (∑ m' : Fin P.numUAVs, a j m' n) ≤ 0 := by
    linarith [((isOrthogonalSchedule_iff P).mp ha).1 n]
  have hj_eq0 : (∑ m' : Fin P.numUAVs, a j m' n) = 0 :=
    le_antisymm hj_le0 (sum_nonneg fun m' _ ↦ ha0 j m')
  simp [zeroUnscheduledPower_apply, hj_eq0]

/-- Under orthogonal TDMA transmission (`IsOrthogonalSchedule`), the minimum cluster task count
is upper-bounded by `⌊N / L⌋`, independently of the number of UAVs `M`. -/
theorem minTasks_le_slots_div_clusters_of_orthogonal {D : ℕ}
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsOrthogonalSchedule P a) (hmin : MeetsMinTasks P a (D : ℝ)) :
    D ≤ P.numSlots / P.numClusters := by
  rw [isOrthogonalSchedule_iff] at ha
  rw [meetsMinTasks_iff] at hmin
  have hsum : (P.numClusters : ℝ) * (D : ℝ) ≤ (P.numSlots : ℝ) := by
    calc (P.numClusters : ℝ) * (D : ℝ)
        = ∑ _l : Fin P.numClusters, (D : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ l : Fin P.numClusters, ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n :=
          sum_le_sum fun l _ ↦ hmin l
      _ = ∑ n : Fin P.numSlots, ∑ l : Fin P.numClusters, ∑ m : Fin P.numUAVs, a l m n :=
          sum_comm
      _ ≤ ∑ _n : Fin P.numSlots, (1 : ℝ) := sum_le_sum fun n _ ↦ ha.1 n
      _ = (P.numSlots : ℝ) := by simp
  have hnat : P.numClusters * D ≤ P.numSlots := by exact_mod_cast hsum
  exact (Nat.le_div_iff_mul_le P.numClusters_pos).mpr (by linarith)

end InitializationAndTDMA

end Papers.arxiv_2210_10963
