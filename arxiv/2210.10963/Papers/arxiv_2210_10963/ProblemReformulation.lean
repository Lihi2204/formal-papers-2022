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

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Problem Formulation, Epigraph Reformulation, and Structural Bounds

Formalization of the max-min AirComp task problem `\mathscr{P}`, the epigraph-style MSE-ratio
minimization subproblem `\mathscr{P}_1(D)`, and the outer problem `\mathscr{P}_2`, together with
monotonicity of `\Gamma^{\star}(D)` (Proposition 1), equivalence between `\mathscr{P}` and
`\mathscr{P}_2`, task-count saturation (Remark 2), upper bounds on `D`, the zero-power
triviality threshold, and concrete non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2210_10963.IsFeasibleP`, `Papers.arxiv_2210_10963.minClusterTasks`,
  `Papers.arxiv_2210_10963.minClusterTasksNat`: Feasibility and objective of `\mathscr{P}`.
- `Papers.arxiv_2210_10963.IsFeasibleP1`, `Papers.arxiv_2210_10963.IsOptimalP1`,
  `Papers.arxiv_2210_10963.gammaOptWithTop`, `Papers.arxiv_2210_10963.gammaOpt`:
  Feasibility, optimality, and optimal value `\Gamma^{\star}(D)` of `\mathscr{P}_1(D)`.
- `Papers.arxiv_2210_10963.gammaOptWithTop_mono`,
  `Papers.arxiv_2210_10963.gammaOpt_mono_of_feasible`: Proposition 1.
- `Papers.arxiv_2210_10963.feasibleP_and_minTasks_iff_feasibleP1_one`,
  `Papers.arxiv_2210_10963.feasibleP_of_gammaOpt_lt_one`,
  `Papers.arxiv_2210_10963.gammaOpt_le_one_of_feasibleP`,
  `Papers.arxiv_2210_10963.feasibleP_of_isMinimumP1_le_one`: `\mathscr{P}`–`\mathscr{P}_2` link.
- `Papers.arxiv_2210_10963.exists_feasibleP1_eq_taskCount`,
  `Papers.arxiv_2210_10963.exists_optimalP1_eq_taskCount`: Remark 2 (task-count saturation).
- `Papers.arxiv_2210_10963.minTasks_le_div_clusters`,
  `Papers.arxiv_2210_10963.minTasks_le_floor_upperBound`,
  `Papers.arxiv_2210_10963.minTasks_le_numSlots`: Upper bounds on `D`.
- `Papers.arxiv_2210_10963.trivial_zero_power_feasible_iff`,
  `Papers.arxiv_2210_10963.all_ge_one_implies_trivial`: Zero-power triviality threshold.

## Source correspondence

`multiUAV_draft.tex` (`arXiv:2210.10963v1`, Sections II.C–D, IV.A):
- `\eqref{Problem:original}`–`\eqref{Cons:normalizing factor}`, lines 349–350 (`\varepsilon_l < 1`).
- `\eqref{Cons:target MSE1}`–`\eqref{Cons:target amount}`, Proposition 1 (`Proposition:P1 feature`),
  lines 395–403 (`\mathscr{P}_2`, `\eqref{Cons:Gamma}`), Remark 2 (`Remark:original problem`),
  `\eqref{Eq:upper Bound}`.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset

section Formulations

variable (P : AirCompNetwork)

/-- Feasibility predicate for the original max-min AirComp problem `\mathscr{P}`
(`\eqref{Problem:original}`). -/
def IsFeasibleP (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ l n, clusterSlotMse P a p eta q l n ≤ P.mseThreshold l) ∧
  WithinPowerBudget P p ∧ IsFeasibleTrajectory P q ∧
  IsNonnegNormFactor P eta ∧ IsBinarySchedule P a

lemma isFeasibleP_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleP P a p eta q =
      ((∀ l n, clusterSlotMse P a p eta q l n ≤ P.mseThreshold l) ∧
       WithinPowerBudget P p ∧ IsFeasibleTrajectory P q ∧
       IsNonnegNormFactor P eta ∧ IsBinarySchedule P a) := by rfl

/-- Minimum scheduled AirComp task amount `min_l ∑_{n,m} a_{l,m}[n]` over all clusters. -/
noncomputable def minClusterTasks
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, P.numClusters_pos⟩⟩) fun l ↦
    ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n

lemma minClusterTasks_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    minClusterTasks P a =
      univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, P.numClusters_pos⟩⟩) fun l ↦
        ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n := by rfl

/-- Natural-number floor of the minimum scheduled AirComp task count across all clusters. -/
noncomputable def minClusterTasksNat
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : ℕ :=
  Nat.floor (minClusterTasks P a)

lemma minClusterTasksNat_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    minClusterTasksNat P a = Nat.floor (minClusterTasks P a) := by rfl

/-- Feasibility predicate for `\mathscr{P}_1(D)`
(`\eqref{Cons:target MSE1}`–`\eqref{Cons:target amount}`). -/
def IsFeasibleP1 (D Γ : ℝ) (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) ∧
  MeetsMinTasks P a D ∧ WithinPowerBudget P p ∧
  IsFeasibleTrajectory P q ∧ IsNonnegNormFactor P eta ∧ IsBinarySchedule P a

lemma isFeasibleP1_def (D Γ : ℝ) (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleP1 P D Γ a p eta q =
      ((∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) ∧
       MeetsMinTasks P a D ∧ WithinPowerBudget P p ∧
       IsFeasibleTrajectory P q ∧ IsNonnegNormFactor P eta ∧ IsBinarySchedule P a) := by rfl

/-- Optimality predicate stating that `(Γ, a, p, eta, q)` achieves the minimum MSE ratio for
`\mathscr{P}_1(D)`. -/
def IsOptimalP1 (D Γ : ℝ) (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsFeasibleP1 P D Γ a p eta q ∧
  ∀ Γ' a' p' eta' q', IsFeasibleP1 P D Γ' a' p' eta' q' → Γ ≤ Γ'

lemma isOptimalP1_def (D Γ : ℝ) (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsOptimalP1 P D Γ a p eta q =
      (IsFeasibleP1 P D Γ a p eta q ∧
       ∀ Γ' a' p' eta' q', IsFeasibleP1 P D Γ' a' p' eta' q' → Γ ≤ Γ') := by rfl

/-- Extended real optimal MSE ratio `\Gamma^{\star}(D) ∈ WithTop ℝ` (`⊤` when infeasible). -/
noncomputable def gammaOptWithTop (D : ℝ) : WithTop ℝ :=
  ⨅ Γ : {Γ : ℝ // ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q}, (Γ.1 : WithTop ℝ)

lemma gammaOptWithTop_def (D : ℝ) : gammaOptWithTop P D =
    ⨅ Γ : {Γ : ℝ // ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q}, (Γ.1 : WithTop ℝ) := by rfl

/-- Real-valued infimum `\Gamma^{\star}(D)` of feasible MSE ratios for `\mathscr{P}_1(D)`. -/
noncomputable def gammaOpt (D : ℝ) : ℝ :=
  sInf {Γ : ℝ | ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q}

lemma gammaOpt_def (D : ℝ) :
    gammaOpt P D = sInf {Γ : ℝ | ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q} := by rfl

section FormulationLemmas

variable {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
variable {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}

@[simp]
lemma isFeasibleP_iff : IsFeasibleP P a p eta q ↔
    (∀ l n, clusterSlotMse P a p eta q l n ≤ P.mseThreshold l) ∧ WithinPowerBudget P p ∧
    IsFeasibleTrajectory P q ∧ IsNonnegNormFactor P eta ∧ IsBinarySchedule P a := by
  rw [isFeasibleP_def]

lemma minClusterTasks_le (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) :
    minClusterTasks P a ≤ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n := by
  rw [minClusterTasks_def]; exact inf'_le _ (mem_univ l)

lemma le_minClusterTasks_iff (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (D : ℝ) : D ≤ minClusterTasks P a ↔ MeetsMinTasks P a D := by
  rw [minClusterTasks_def, meetsMinTasks_iff, le_inf'_iff]; simp only [mem_univ, true_implies]

lemma minClusterTasksNat_cast_eq (ha : IsBinarySchedule P a) :
    (minClusterTasksNat P a : ℝ) = minClusterTasks P a := by
  classical
  rw [minClusterTasksNat_def, minClusterTasks_def]
  obtain ⟨l, _, hl⟩ := exists_mem_eq_inf'
    (univ_nonempty_iff.mpr ⟨⟨0, P.numClusters_pos⟩⟩)
    (fun l ↦ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n)
  have hnat : ∃ k : ℕ, (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n) = (k : ℝ) := by
    refine ⟨∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, if a l m n = 1 then 1 else 0, ?_⟩
    rw [isBinarySchedule_iff] at ha; push_cast
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
    rcases ha.2.2 l m n with h | h <;> simp [h]
  obtain ⟨k, hk⟩ := hnat; rw [hl, hk, Nat.floor_natCast]

lemma natCast_le_minClusterTasks_iff (ha : IsBinarySchedule P a) (D : ℕ) :
    D ≤ minClusterTasksNat P a ↔ MeetsMinTasks P a (D : ℝ) := by
  rw [← le_minClusterTasks_iff, ← minClusterTasksNat_cast_eq P ha]; exact Nat.cast_le.symm

@[simp]
lemma isFeasibleP1_iff {D Γ : ℝ} : IsFeasibleP1 P D Γ a p eta q ↔
    (∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) ∧ MeetsMinTasks P a D ∧
    WithinPowerBudget P p ∧ IsFeasibleTrajectory P q ∧ IsNonnegNormFactor P eta ∧
    IsBinarySchedule P a := by rw [isFeasibleP1_def]

@[simp]
lemma isOptimalP1_iff {D Γ : ℝ} : IsOptimalP1 P D Γ a p eta q ↔
    IsFeasibleP1 P D Γ a p eta q ∧
    ∀ Γ' a' p' eta' q', IsFeasibleP1 P D Γ' a' p' eta' q' → Γ ≤ Γ' := by rw [isOptimalP1_def]

lemma clusterSlotMse_div_le_iff {Γ : ℝ} (l : Fin P.numClusters) (n : Fin P.numSlots) :
    clusterSlotMse P a p eta q l n / P.mseThreshold l ≤ Γ ↔
      clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l :=
  div_le_iff₀ (P.mseThreshold_pos l)

lemma IsFeasibleP1.gamma_nonneg {D Γ : ℝ} (h : IsFeasibleP1 P D Γ a p eta q) : 0 ≤ Γ := by
  rw [isFeasibleP1_iff] at h
  have ha : ∀ l m n, 0 ≤ a l m n :=
    fun l m n ↦ ((isRelaxedSchedule_iff P).mp h.2.2.2.2.2.toRelaxed).2.2 l m n |>.1
  have hp : ∀ l k n, 0 ≤ p l k n := ((withinPowerBudget_iff P).mp h.2.2.1).1
  let l₀ : Fin P.numClusters := ⟨0, P.numClusters_pos⟩
  let n₀ : Fin P.numSlots := ⟨0, P.numSlots_pos⟩
  exact nonneg_of_mul_nonneg_left
    ((clusterSlotMse_nonneg P ha hp eta q l₀ n₀).trans (h.1 l₀ n₀)) (P.mseThreshold_pos l₀)

lemma IsFeasibleP1.antitone_tasks {D₁ D₂ Γ : ℝ} (hD : D₁ ≤ D₂)
    (h : IsFeasibleP1 P D₂ Γ a p eta q) : IsFeasibleP1 P D₁ Γ a p eta q := by
  rw [isFeasibleP1_iff] at h ⊢
  exact ⟨h.1, (meetsMinTasks_iff P).mpr fun l ↦ hD.trans ((meetsMinTasks_iff P).mp h.2.1 l), h.2.2⟩

private lemma feasibleGammaSet_bddBelow (D : ℝ) :
    BddBelow {Γ : ℝ | ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q} :=
  ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h.gamma_nonneg P⟩

lemma gammaOpt_nonneg (D : ℝ) : 0 ≤ gammaOpt P D := by
  rw [gammaOpt_def]
  by_cases hne : ({Γ : ℝ | ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q}).Nonempty
  · exact le_csInf hne fun _ ⟨_, _, _, _, h⟩ ↦ h.gamma_nonneg P
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma gammaOptWithTop_eq_sInf (D : ℝ) : gammaOptWithTop P D =
    sInf ((fun Γ : ℝ ↦ (Γ : WithTop ℝ)) ''
      {Γ : ℝ | ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q}) := by
  rw [gammaOptWithTop_def, iInf]; congr 1; ext x; simp

lemma gammaOptWithTop_eq_coe {D : ℝ} (h : ∃ Γ a p eta q, IsFeasibleP1 P D Γ a p eta q) :
    gammaOptWithTop P D = (gammaOpt P D : WithTop ℝ) := by
  rw [gammaOptWithTop_eq_sInf, gammaOpt_def]; obtain ⟨Γ, hΓ⟩ := h
  exact (WithTop.coe_sInf' ⟨Γ, hΓ⟩ (feasibleGammaSet_bddBelow P D)).symm

lemma gammaOptWithTop_eq_top {D : ℝ} (h : ¬ ∃ Γ a p eta q, IsFeasibleP1 P D Γ a p eta q) :
    gammaOptWithTop P D = ⊤ := by
  rw [gammaOptWithTop_eq_sInf]
  have hempty : {Γ : ℝ | ∃ a p eta q, IsFeasibleP1 P D Γ a p eta q} = ∅ := by
    ext Γ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hΓ ↦ h ⟨Γ, hΓ⟩
  rw [hempty, Set.image_empty, WithTop.sInf_empty]

lemma gammaOptWithTop_nonneg (D : ℝ) : (0 : WithTop ℝ) ≤ gammaOptWithTop P D := by
  by_cases h : ∃ Γ a p eta q, IsFeasibleP1 P D Γ a p eta q
  · rw [gammaOptWithTop_eq_coe P h]; exact WithTop.coe_le_coe.mpr (gammaOpt_nonneg P D)
  · rw [gammaOptWithTop_eq_top P h]; exact le_top

lemma isOptimalP1_iff_eq_gammaOpt {D Γ : ℝ} :
    IsOptimalP1 P D Γ a p eta q ↔ IsFeasibleP1 P D Γ a p eta q ∧ Γ = gammaOpt P D := by
  rw [isOptimalP1_iff, gammaOpt_def]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, le_antisymm ?_ ?_⟩, fun ⟨hfeas, hEq⟩ ↦ ⟨hfeas, ?_⟩⟩
  · exact le_csInf ⟨Γ, a, p, eta, q, hfeas⟩
      fun Γ' ⟨a', p', eta', q', h'⟩ ↦ hmin Γ' a' p' eta' q' h'
  · exact csInf_le (feasibleGammaSet_bddBelow P D) ⟨a, p, eta, q, hfeas⟩
  · subst hEq
    exact fun Γ' a' p' eta' q' h' ↦ csInf_le (feasibleGammaSet_bddBelow P D) ⟨a', p', eta', q', h'⟩

end FormulationLemmas

end Formulations

section ReformulationProperties

variable (P : AirCompNetwork)
variable {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
variable {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}

/-- Proposition 1 (`Proposition:P1 feature`): `\Gamma^{\star}(D)` is non-decreasing in `D` on
`WithTop ℝ`. -/
theorem gammaOptWithTop_mono {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    gammaOptWithTop P D₁ ≤ gammaOptWithTop P D₂ := by
  by_cases h₂ : ∃ Γ a p eta q, IsFeasibleP1 P D₂ Γ a p eta q
  · obtain ⟨Γ, a, p, eta, q, hfeas₂⟩ := h₂
    have h₁ : ∃ Γ a p eta q, IsFeasibleP1 P D₁ Γ a p eta q :=
      ⟨Γ, a, p, eta, q, hfeas₂.antitone_tasks P hD⟩
    rw [gammaOptWithTop_eq_coe P h₁, gammaOptWithTop_eq_coe P ⟨Γ, a, p, eta, q, hfeas₂⟩,
      WithTop.coe_le_coe, gammaOpt_def, gammaOpt_def]
    exact csInf_le_csInf (feasibleGammaSet_bddBelow P D₁) ⟨Γ, a, p, eta, q, hfeas₂⟩
      fun _ ⟨a', p', eta', q', h'⟩ ↦ ⟨a', p', eta', q', h'.antitone_tasks P hD⟩
  · rw [gammaOptWithTop_eq_top P h₂]; exact le_top

/-- Proposition 1 (`Proposition:P1 feature`) on `ℝ` when `\mathscr{P}_1(D₂)` is feasible. -/
theorem gammaOpt_mono_of_feasible {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂)
    (h₂ : ∃ Γ a p eta q, IsFeasibleP1 P D₂ Γ a p eta q) : gammaOpt P D₁ ≤ gammaOpt P D₂ := by
  have hle := gammaOptWithTop_mono P hD
  obtain ⟨Γ, a, p, eta, q, hfeas₂⟩ := h₂
  have h₁ : ∃ Γ a p eta q, IsFeasibleP1 P D₁ Γ a p eta q :=
    ⟨Γ, a, p, eta, q, hfeas₂.antitone_tasks P hD⟩
  rw [gammaOptWithTop_eq_coe P h₁, gammaOptWithTop_eq_coe P ⟨Γ, a, p, eta, q, hfeas₂⟩,
    WithTop.coe_le_coe] at hle
  exact hle

/-- Equivalence between `\mathscr{P}` with task target `D` and `\mathscr{P}_1(D)` at `Γ = 1`. -/
theorem feasibleP_and_minTasks_iff_feasibleP1_one {D : ℝ} :
    (IsFeasibleP P a p eta q ∧ MeetsMinTasks P a D) ↔ IsFeasibleP1 P D 1 a p eta q := by
  simp only [isFeasibleP_iff, isFeasibleP1_iff, one_mul]; tauto

/-- If `\Gamma^{\star}(D) < 1` and `\mathscr{P}_1(D)` is feasible, `\mathscr{P}` has a feasible
solution achieving at least `D` tasks. -/
theorem feasibleP_of_gammaOpt_lt_one {D : ℝ} (hlt : gammaOpt P D < 1)
    (hfeas : ∃ Γ a p eta q, IsFeasibleP1 P D Γ a p eta q) :
    ∃ a p eta q, IsFeasibleP P a p eta q ∧ MeetsMinTasks P a D := by
  rw [gammaOpt_def] at hlt
  obtain ⟨Γ, hΓmem⟩ := hfeas
  obtain ⟨Γ', ⟨a, p, eta, q, hP1⟩, hΓ⟩ := exists_lt_of_csInf_lt ⟨Γ, hΓmem⟩ hlt
  refine ⟨a, p, eta, q, (feasibleP_and_minTasks_iff_feasibleP1_one P).mpr ?_⟩
  rw [isFeasibleP1_iff] at hP1 ⊢
  refine ⟨fun l n ↦ (hP1.1 l n).trans ?_, hP1.2⟩
  exact (mul_le_of_le_one_left (P.mseThreshold_pos l).le hΓ.le).trans_eq (one_mul _).symm

/-- Extended-real version of `feasibleP_of_gammaOpt_lt_one`. -/
theorem feasibleP_of_gammaOptWithTop_lt_one {D : ℝ} (hlt : gammaOptWithTop P D < (1 : ℝ)) :
    ∃ a p eta q, IsFeasibleP P a p eta q ∧ MeetsMinTasks P a D := by
  have hfeas : ∃ Γ a p eta q, IsFeasibleP1 P D Γ a p eta q := by
    by_contra hno; rw [gammaOptWithTop_eq_top P hno] at hlt; exact not_top_lt hlt
  rw [gammaOptWithTop_eq_coe P hfeas, WithTop.coe_lt_coe] at hlt
  exact feasibleP_of_gammaOpt_lt_one P hlt hfeas

/-- Any feasible solution of `\mathscr{P}` achieving `D` tasks yields `\Gamma^{\star}(D) ≤ 1`. -/
theorem gammaOpt_le_one_of_feasibleP {D : ℝ} (hP : IsFeasibleP P a p eta q)
    (hD : MeetsMinTasks P a D) : gammaOpt P D ≤ 1 := by
  rw [gammaOpt_def]
  exact csInf_le (feasibleGammaSet_bddBelow P D)
    ⟨a, p, eta, q, (feasibleP_and_minTasks_iff_feasibleP1_one P).mp ⟨hP, hD⟩⟩

/-- When `\Gamma^{\star}(D)` is attained by an optimal solution of `\mathscr{P}_1(D)`,
`\Gamma^{\star}(D) ≤ 1` holds iff `\mathscr{P}` is feasible with task target `D`
(`\eqref{Cons:Gamma}`). -/
theorem feasibleP_of_isMinimumP1_le_one {D Γ : ℝ} (hopt : IsOptimalP1 P D Γ a p eta q) :
    Γ ≤ 1 ↔ ∃ a' p' eta' q', IsFeasibleP P a' p' eta' q' ∧ MeetsMinTasks P a' D := by
  rw [isOptimalP1_iff_eq_gammaOpt] at hopt
  rcases hopt with ⟨hfeas, rfl⟩
  constructor
  · intro hle
    refine ⟨a, p, eta, q, (feasibleP_and_minTasks_iff_feasibleP1_one P).mpr ?_⟩
    rw [isFeasibleP1_iff] at hfeas ⊢
    refine ⟨fun l n ↦ (hfeas.1 l n).trans ?_, hfeas.2⟩
    exact (mul_le_of_le_one_left (P.mseThreshold_pos l).le hle).trans_eq (one_mul _).symm
  · rintro ⟨a', p', eta', q', hP, hD⟩; exact gammaOpt_le_one_of_feasibleP P hP hD

/-- Remark 2 (`Remark:original problem`): Pruning excess active `(n, m)` slots per cluster from a
feasible solution of `\mathscr{P}_1(D)` (`D : ℕ`) preserves feasibility at the same `Γ` while
saturating every cluster task-count constraint to equality. -/
theorem exists_feasibleP1_eq_taskCount {D : ℕ} {Γ : ℝ}
    (hfeas : IsFeasibleP1 P (D : ℝ) Γ a p eta q) :
    ∃ a', IsFeasibleP1 P (D : ℝ) Γ a' p eta q ∧
      ∀ l : Fin P.numClusters,
        (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a' l m n) = (D : ℝ) := by
  classical
  rw [isFeasibleP1_iff] at hfeas
  rcases hfeas with ⟨hmse, hmin, hpow, htraj, heta, hbin⟩
  rw [meetsMinTasks_iff] at hmin
  let activeSet (l : Fin P.numClusters) : Finset (Fin P.numSlots × Fin P.numUAVs) :=
    univ.filter fun nm ↦ a l nm.2 nm.1 = 1
  have hcard : ∀ l, D ≤ (activeSet l).card := by
    intro l
    have hsum : ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n =
        ((activeSet l).card : ℝ) := by
      have hbin' := (isBinarySchedule_iff P).mp hbin
      rw [← Fintype.sum_prod_type', card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun nm _ ↦ ?_
      rcases hbin'.2.2 l nm.2 nm.1 with h | h <;> simp [h]
    exact Nat.cast_le.mp (hsum ▸ hmin l)
  choose T hTsub hTcard using fun l ↦ exists_subset_card_eq (hcard l)
  let a' : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ :=
    fun l m n ↦ if (n, m) ∈ T l then 1 else 0
  have ha'_le : ∀ l m n, a' l m n ≤ a l m n := by
    intro l m n; dsimp [a']; split_ifs with hmem
    · rw [(mem_filter.mp (hTsub l hmem)).2]
    · rcases ((isBinarySchedule_iff P).mp hbin).2.2 l m n with h | h <;> linarith
  have ha'_eq : ∀ l, (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a' l m n) = (D : ℝ) := by
    intro l
    have hsum : ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a' l m n =
        ∑ nm ∈ univ, if nm ∈ T l then (1 : ℝ) else 0 := by rw [← Fintype.sum_prod_type']
    rw [hsum, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one,
      hTcard l]
  refine ⟨a', (isFeasibleP1_iff P).mpr ⟨?_, ?_, hpow, htraj, heta, ?_⟩, ha'_eq⟩
  · intro l n
    have hp : ∀ l k n, 0 ≤ p l k n := ((withinPowerBudget_iff P).mp hpow).1
    have hle : clusterSlotMse P a' p eta q l n ≤ clusterSlotMse P a p eta q l n := by
      rw [clusterSlotMse_def, clusterSlotMse_def]
      exact sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_right (ha'_le l m n) (alignedSlotMse_nonneg P hp eta q l m n)
    exact hle.trans (hmse l n)
  · exact (meetsMinTasks_iff P).mpr fun l ↦ (ha'_eq l).ge
  · rw [isBinarySchedule_iff] at hbin ⊢
    refine ⟨fun l n ↦ (sum_le_sum fun m _ ↦ ha'_le l m n).trans (hbin.1 l n),
      fun m n ↦ (sum_le_sum fun l _ ↦ ha'_le l m n).trans (hbin.2.1 m n), fun l m n ↦ ?_⟩
    dsimp [a']; split_ifs <;> simp

/-- Corollary of Remark 2 (`Remark:original problem`): any optimal solution achieving
`\Gamma^{\star}(D)` (`D : ℕ`) admits a pruned schedule `a'` achieving `\Gamma^{\star}(D)` with
exact equality `∑_{n,m} a'_{l,m}[n] = D` for all `l`. -/
theorem exists_optimalP1_eq_taskCount {D : ℕ} {Γ : ℝ}
    (hopt : IsOptimalP1 P (D : ℝ) Γ a p eta q) :
    ∃ a', IsOptimalP1 P (D : ℝ) Γ a' p eta q ∧
      ∀ l : Fin P.numClusters,
        (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a' l m n) = (D : ℝ) := by
  rw [isOptimalP1_iff_eq_gammaOpt] at hopt
  obtain ⟨a', hfeas', heq⟩ := exists_feasibleP1_eq_taskCount P hopt.1
  exact ⟨a', (isOptimalP1_iff_eq_gammaOpt P).mpr ⟨hfeas', hopt.2⟩, heq⟩

private lemma clusterTaskSum_le_uavSlots {D : ℝ}
    (hbin : IsBinarySchedule P a) (hmin : MeetsMinTasks P a D) :
    (P.numClusters : ℝ) * D ≤ (P.numUAVs : ℝ) * P.numSlots := by
  rw [isBinarySchedule_iff] at hbin; rw [meetsMinTasks_iff] at hmin
  calc (P.numClusters : ℝ) * D
      = ∑ _l : Fin P.numClusters, D := by simp [nsmul_eq_mul]
    _ ≤ ∑ l : Fin P.numClusters, ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n :=
        sum_le_sum fun l _ ↦ hmin l
    _ = ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, ∑ l : Fin P.numClusters, a l m n := by
        rw [sum_comm]; exact sum_congr rfl fun n _ ↦ sum_comm
    _ ≤ ∑ _n : Fin P.numSlots, ∑ _m : Fin P.numUAVs, (1 : ℝ) :=
        sum_le_sum fun n _ ↦ sum_le_sum fun m _ ↦ hbin.2.1 m n
    _ = (P.numUAVs : ℝ) * P.numSlots := by simp [nsmul_eq_mul, mul_comm]

/-- Upper bound `\eqref{Eq:upper Bound}` on the minimum cluster task count `D : ℕ`. -/
theorem minTasks_le_div_clusters {D : ℕ} (hbin : IsBinarySchedule P a)
    (hmin : MeetsMinTasks P a (D : ℝ)) : D ≤ (P.numUAVs * P.numSlots) / P.numClusters := by
  have hmul : P.numClusters * D ≤ P.numUAVs * P.numSlots := by
    exact_mod_cast clusterTaskSum_le_uavSlots P hbin hmin
  exact (Nat.le_div_iff_mul_le P.numClusters_pos).mpr (by linarith)

/-- Continuous-parameter form of `\eqref{Eq:upper Bound}` (`D ≤ ⌊ M T / (δ L) ⌋`) for `D : ℤ`. -/
theorem minTasks_le_floor_upperBound {D : ℤ} (hbin : IsBinarySchedule P a)
    (hmin : MeetsMinTasks P a (D : ℝ)) :
    D ≤ Int.floor ((P.numUAVs : ℝ) * P.missionDuration / (P.slotDuration * P.numClusters)) := by
  rw [Int.le_floor]
  have hL : (0 : ℝ) < P.numClusters := Nat.cast_pos.mpr P.numClusters_pos
  have hdiv : (D : ℝ) ≤ ((P.numUAVs : ℝ) * P.numSlots) / P.numClusters :=
    (le_div_iff₀' hL).mpr (clusterTaskSum_le_uavSlots P hbin hmin)
  have heq : ((P.numUAVs : ℝ) * P.numSlots) / P.numClusters =
      (P.numUAVs : ℝ) * P.missionDuration / (P.slotDuration * P.numClusters) := by
    rw [AirCompNetwork.slotDuration_def]
    have hT : P.missionDuration ≠ 0 := P.missionDuration_pos.ne'
    have hN : (P.numSlots : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.numSlots_pos).ne'
    have hL' : (P.numClusters : ℝ) ≠ 0 := hL.ne'
    field_simp
  exact heq ▸ hdiv

/-- Per-cluster slot bound `D ≤ N` via `\eqref{Cons:A UAV}`. -/
theorem minTasks_le_numSlots {D : ℕ} (hbin : IsBinarySchedule P a)
    (hmin : MeetsMinTasks P a (D : ℝ)) : D ≤ P.numSlots := by
  rw [isBinarySchedule_iff] at hbin; rw [meetsMinTasks_iff] at hmin
  let l₀ : Fin P.numClusters := ⟨0, P.numClusters_pos⟩
  have hle : (D : ℝ) ≤ (P.numSlots : ℝ) := by
    calc (D : ℝ) ≤ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l₀ m n := hmin l₀
      _ ≤ ∑ _n : Fin P.numSlots, (1 : ℝ) := sum_le_sum fun n _ ↦ hbin.1 l₀ n
      _ = (P.numSlots : ℝ) := by simp
  exact Nat.cast_le.mp hle

lemma minClusterTasksNat_le_div_clusters (hbin : IsBinarySchedule P a) :
    minClusterTasksNat P a ≤ (P.numUAVs * P.numSlots) / P.numClusters :=
  minTasks_le_div_clusters P hbin ((natCast_le_minClusterTasks_iff P hbin _).mp le_rfl)

lemma minClusterTasksNat_le_numSlots (hbin : IsBinarySchedule P a) :
    minClusterTasksNat P a ≤ P.numSlots :=
  minTasks_le_numSlots P hbin ((natCast_le_minClusterTasks_iff P hbin _).mp le_rfl)

end ReformulationProperties

section TrivialityThreshold

variable (P : AirCompNetwork)

/-- Hovering trajectory placing UAV `m` at fixed horizontal position `(m * step, 0)`. -/
noncomputable def spacedHoverTrajectory (step : ℝ) :
    Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2) :=
  fun m _ ↦ !₂[(m.1 : ℝ) * step, 0]

lemma spacedHoverTrajectory_def (step : ℝ) :
    spacedHoverTrajectory P step = fun m _ ↦ !₂[(m.1 : ℝ) * step, 0] := by rfl

@[simp]
lemma spacedHoverTrajectory_apply (step : ℝ) (m : Fin P.numUAVs) (t : Fin (P.numSlots + 1)) :
    spacedHoverTrajectory P step m t = !₂[(m.1 : ℝ) * step, 0] := by rfl

private lemma norm_euclideanTwo_x0 (c : ℝ) :
    ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

lemma spacedHoverTrajectory_isFeasible {step : ℝ} (hstep : P.minSep ≤ step) :
    IsFeasibleTrajectory P (spacedHoverTrajectory P step) := by
  rw [isFeasibleTrajectory_iff]
  refine ⟨fun _ ↦ rfl, fun m n ↦ ?_, fun m i hne n ↦ ?_⟩
  · simp only [spacedHoverTrajectory_apply, sub_self, norm_zero]
    exact mul_nonneg P.maxSpeed_nonneg P.slotDuration_pos.le
  · simp only [spacedHoverTrajectory_apply]
    have hdiff : !₂[(m.1 : ℝ) * step, 0] - !₂[(i.1 : ℝ) * step, 0] =
        !₂[((m.1 : ℝ) - (i.1 : ℝ)) * step, 0] := by
      ext j; fin_cases j <;> simp [sub_mul]
    have hstep0 : 0 ≤ step := P.minSep_nonneg.trans hstep
    rw [hdiff, norm_euclideanTwo_x0, abs_mul, abs_of_nonneg hstep0]
    have hge1 : (1 : ℝ) ≤ |(m.1 : ℝ) - (i.1 : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
      · have hle : (m.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (i.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
    exact hstep.trans (le_mul_of_one_le_left hstep0 hge1)

lemma exists_feasibleTrajectory : ∃ q, IsFeasibleTrajectory P q :=
  ⟨spacedHoverTrajectory P P.minSep, spacedHoverTrajectory_isFeasible P le_rfl⟩

lemma alignedSlotMse_zero_zero
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    alignedSlotMse P 0 0 q l m n = 1 / (P.clusterSize l : ℝ) := by
  rw [alignedSlotMse_def]
  simp only [Pi.zero_apply, zero_mul, zero_sub, even_two, Even.neg_pow, one_pow, sum_const,
    card_fin, nsmul_eq_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  have hK : (P.clusterSize l : ℝ) ≠ 0 := (Nat.cast_pos.mpr (P.clusterSize_pos l)).ne'
  field_simp

/-- Exact threshold characterization of the zero-power trivial solution (`p = 0, η = 0`):
feasibility holds for all binary schedules and feasible trajectories iff `1 / K_l ≤ ε_l` for all
clusters `l`. -/
theorem trivial_zero_power_feasible_iff :
    (∀ l : Fin P.numClusters, 1 / (P.clusterSize l : ℝ) ≤ P.mseThreshold l) ↔
      ∀ a q, IsBinarySchedule P a → IsFeasibleTrajectory P q → IsFeasibleP P a 0 0 q := by
  constructor
  · intro hthresh a q hbin htraj
    rw [isFeasibleP_iff]
    refine ⟨fun l n ↦ ?_, ?_, htraj, (isNonnegNormFactor_iff P).mpr fun _ _ _ ↦ le_rfl, hbin⟩
    · rw [clusterSlotMse_def]; simp_rw [alignedSlotMse_zero_zero]; rw [← sum_mul]
      have hK0 : 0 ≤ 1 / (P.clusterSize l : ℝ) := by positivity
      calc (∑ m : Fin P.numUAVs, a l m n) * (1 / (P.clusterSize l : ℝ))
          ≤ 1 * (1 / (P.clusterSize l : ℝ)) :=
            mul_le_mul_of_nonneg_right (((isBinarySchedule_iff P).mp hbin).1 l n) hK0
        _ = 1 / (P.clusterSize l : ℝ) := one_mul _
        _ ≤ P.mseThreshold l := hthresh l
    · rw [withinPowerBudget_iff]
      exact ⟨fun _ _ _ ↦ le_rfl, fun l k ↦ by simpa using P.powerBudget_nonneg l k⟩
  · intro hall l; classical
    let m₀ : Fin P.numUAVs := ⟨0, P.numUAVs_pos⟩; let n₀ : Fin P.numSlots := ⟨0, P.numSlots_pos⟩
    let a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ :=
      fun l' m n ↦ if l' = l ∧ m = m₀ ∧ n = n₀ then 1 else 0
    have hbin : IsBinarySchedule P a := by
      rw [isBinarySchedule_iff]
      refine ⟨fun l' n ↦ ?_, fun m n ↦ ?_, fun l' m n ↦ by dsimp [a]; split_ifs <;> simp⟩
      · by_cases hln : l' = l ∧ n = n₀
        · have hs : ∑ m : Fin P.numUAVs, a l' m n =
              ∑ m : Fin P.numUAVs, if m = m₀ then (1 : ℝ) else 0 :=
            sum_congr rfl fun m _ ↦ by dsimp [a]; simp [hln.1, hln.2]
          simp [hs]
        · have hs : ∑ m : Fin P.numUAVs, a l' m n = 0 := sum_eq_zero fun m _ ↦ by
            dsimp [a]; exact ite_eq_right_iff.mpr fun h ↦ (hln ⟨h.1, h.2.2⟩).elim
          simp [hs]
      · by_cases hmn : m = m₀ ∧ n = n₀
        · have hs : ∑ l' : Fin P.numClusters, a l' m n =
              ∑ l' : Fin P.numClusters, if l' = l then (1 : ℝ) else 0 :=
            sum_congr rfl fun l' _ ↦ by dsimp [a]; simp [hmn.1, hmn.2]
          simp [hs]
        · have hs : ∑ l' : Fin P.numClusters, a l' m n = 0 := sum_eq_zero fun l' _ ↦ by
            dsimp [a]; exact ite_eq_right_iff.mpr fun h ↦ (hmn h.2).elim
          simp [hs]
    have hmse := ((isFeasibleP_iff P).mp (hall a (spacedHoverTrajectory P P.minSep) hbin
      (spacedHoverTrajectory_isFeasible P le_rfl))).1 l n₀
    rw [clusterSlotMse_def] at hmse; simp_rw [alignedSlotMse_zero_zero] at hmse
    have hsum1 : ∑ m : Fin P.numUAVs, a l m n₀ = 1 := by
      have hs : ∑ m : Fin P.numUAVs, a l m n₀ =
          ∑ m : Fin P.numUAVs, if m = m₀ then (1 : ℝ) else 0 :=
        sum_congr rfl fun m _ ↦ by dsimp [a]; simp
      simp [hs]
    rwa [← sum_mul, hsum1, one_mul] at hmse

/-- Paper triviality remark (`multiUAV_draft.tex:349-350`): if `1 ≤ ε_l` for all `l`, then
`p = 0, η = 0` is feasible for `\mathscr{P}` under every binary schedule and trajectory. -/
theorem all_ge_one_implies_trivial (hge : ∀ l : Fin P.numClusters, 1 ≤ P.mseThreshold l) :
    ∀ a q, IsBinarySchedule P a → IsFeasibleTrajectory P q → IsFeasibleP P a 0 0 q := by
  refine (trivial_zero_power_feasible_iff P).mp fun l ↦ ?_
  have hK : (1 : ℝ) ≤ P.clusterSize l := by exact_mod_cast P.clusterSize_pos l
  exact (div_le_one (by positivity)).mpr hK |>.trans (hge l)

end TrivialityThreshold

section NonVacuity

private lemma zero_isBinary (P : AirCompNetwork) : IsBinarySchedule P 0 := by
  rw [isBinarySchedule_iff]; exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ Or.inl rfl⟩

/-- Concrete zero-schedule (`a = 0`) feasibility witness for `\mathscr{P}` on
`concreteAirCompNetwork`. -/
theorem concrete_zero_feasibleP :
    IsFeasibleP concreteAirCompNetwork 0 0 0
      (spacedHoverTrajectory concreteAirCompNetwork concreteAirCompNetwork.minSep) := by
  rw [isFeasibleP_iff]
  refine ⟨fun l n ↦ ?_, ?_, spacedHoverTrajectory_isFeasible _ le_rfl,
    (isNonnegNormFactor_iff _).mpr fun _ _ _ ↦ le_rfl, zero_isBinary _⟩
  · rw [clusterSlotMse_def]; simp only [Pi.zero_apply, zero_mul, sum_const_zero]
    exact (concreteAirCompNetwork.mseThreshold_pos l).le
  · rw [withinPowerBudget_iff]
    exact ⟨fun _ _ _ ↦ le_rfl,
      fun l k ↦ by simpa using concreteAirCompNetwork.powerBudget_nonneg l k⟩

/-- Concrete zero-schedule (`a = 0, D = 0`) feasibility witness for `\mathscr{P}_1(0)` on
`concreteAirCompNetwork`. -/
theorem concrete_zero_feasibleP1 :
    IsFeasibleP1 concreteAirCompNetwork 0 0 0 0 0
      (spacedHoverTrajectory concreteAirCompNetwork concreteAirCompNetwork.minSep) := by
  rw [isFeasibleP1_iff]
  refine ⟨fun l n ↦ ?_, (meetsMinTasks_iff _).mpr fun _ ↦ by simp, ?_,
    spacedHoverTrajectory_isFeasible _ le_rfl,
    (isNonnegNormFactor_iff _).mpr fun _ _ _ ↦ le_rfl, zero_isBinary _⟩
  · rw [clusterSlotMse_def]; simp
  · rw [withinPowerBudget_iff]
    exact ⟨fun _ _ _ ↦ le_rfl,
      fun l k ↦ by simpa using concreteAirCompNetwork.powerBudget_nonneg l k⟩

/-- Active diagonal schedule pairing cluster `l` with UAV `l` in every slot. -/
def activeDiagonalSchedule (P : AirCompNetwork) :
    Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ :=
  fun l m _ ↦ if l.1 = m.1 then 1 else 0

lemma activeDiagonalSchedule_def (P : AirCompNetwork) :
    activeDiagonalSchedule P = fun l m _ ↦ if l.1 = m.1 then 1 else 0 := by rfl

@[simp]
lemma activeDiagonalSchedule_apply (P : AirCompNetwork) (l : Fin P.numClusters)
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    activeDiagonalSchedule P l m n = if l.1 = m.1 then 1 else 0 := by rfl

lemma activeDiagonalSchedule_ne_zero (P : AirCompNetwork) : activeDiagonalSchedule P ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun (congrFun h ⟨0, P.numClusters_pos⟩) ⟨0, P.numUAVs_pos⟩)
    ⟨0, P.numSlots_pos⟩
  simp at h0

private lemma activeDiagonalSchedule_isBinary (P : AirCompNetwork) :
    IsBinarySchedule P (activeDiagonalSchedule P) := by
  rw [isBinarySchedule_iff]
  refine ⟨fun l n ↦ ?_, fun m n ↦ ?_, fun l m n ↦ ?_⟩
  · by_cases hlt : l.1 < P.numUAVs
    · have hs : ∑ m : Fin P.numUAVs, activeDiagonalSchedule P l m n =
          ∑ m : Fin P.numUAVs, if m = ⟨l.1, hlt⟩ then (1 : ℝ) else 0 :=
        sum_congr rfl fun m _ ↦ by simp [Fin.ext_iff, eq_comm]
      rw [hs]; simp
    · have hs : ∑ m : Fin P.numUAVs, activeDiagonalSchedule P l m n = 0 := sum_eq_zero fun m _ ↦ by
        simp only [activeDiagonalSchedule_apply]
        exact ite_eq_right_iff.mpr fun h ↦ (hlt (h ▸ m.2)).elim
      rw [hs]; exact zero_le_one
  · by_cases hlt : m.1 < P.numClusters
    · have hs : ∑ l : Fin P.numClusters, activeDiagonalSchedule P l m n =
          ∑ l : Fin P.numClusters, if l = ⟨m.1, hlt⟩ then (1 : ℝ) else 0 :=
        sum_congr rfl fun l _ ↦ by simp [Fin.ext_iff]
      rw [hs]; simp
    · have hs : ∑ l : Fin P.numClusters, activeDiagonalSchedule P l m n = 0 :=
        sum_eq_zero fun l _ ↦ by
          simp only [activeDiagonalSchedule_apply]
          exact ite_eq_right_iff.mpr fun h ↦ (hlt (h.symm ▸ l.2)).elim
      rw [hs]; exact zero_le_one
  · simp only [activeDiagonalSchedule_apply]; split_ifs <;> simp

/-- Uniform budget-saturating power allocation `p_{l,k}[n] = P_{l,k} / N`. -/
noncomputable def uniformBudgetPower (P : AirCompNetwork) :
    (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ :=
  fun l k _ ↦ P.powerBudget l k / P.numSlots

lemma uniformBudgetPower_def (P : AirCompNetwork) :
    uniformBudgetPower P = fun l k _ ↦ P.powerBudget l k / P.numSlots := by rfl

@[simp]
lemma uniformBudgetPower_apply (P : AirCompNetwork) (l : Fin P.numClusters)
    (k : Fin (P.clusterSize l)) (n : Fin P.numSlots) :
    uniformBudgetPower P l k n = P.powerBudget l k / P.numSlots := by rfl

private lemma uniformBudgetPower_withinBudget (P : AirCompNetwork) :
    WithinPowerBudget P (uniformBudgetPower P) := by
  rw [withinPowerBudget_iff]
  refine ⟨fun l k _ ↦ div_nonneg (P.powerBudget_nonneg l k) (Nat.cast_nonneg _), fun l k ↦ ?_⟩
  have hN : (P.numSlots : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.numSlots_pos).ne'
  simp only [uniformBudgetPower, sum_const, card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN]

/-- Concrete active-schedule (`a ≠ 0`) feasibility witness for `\mathscr{P}_1(0)` on
`concreteAirCompNetwork` using budget-saturating transmit power and `η = 1`. -/
theorem concrete_active_feasibleP1 :
    let q := spacedHoverTrajectory concreteAirCompNetwork concreteAirCompNetwork.minSep
    let a := activeDiagonalSchedule concreteAirCompNetwork
    let p := uniformBudgetPower concreteAirCompNetwork
    let eta : Fin concreteAirCompNetwork.numClusters →
      Fin concreteAirCompNetwork.numUAVs → Fin concreteAirCompNetwork.numSlots → ℝ := fun _ _ _ ↦ 1
    let Γ := (univ ×ˢ univ).sup'
      (⟨(⟨0, concreteAirCompNetwork.numClusters_pos⟩, ⟨0, concreteAirCompNetwork.numSlots_pos⟩),
        mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩)
      fun ln ↦ clusterSlotMse concreteAirCompNetwork a p eta q ln.1 ln.2 /
        concreteAirCompNetwork.mseThreshold ln.1
    IsFeasibleP1 concreteAirCompNetwork 0 Γ a p eta q := by
  intro q a p eta Γ
  rw [isFeasibleP1_iff]
  refine ⟨fun l n ↦ ?_, (meetsMinTasks_iff _).mpr fun l ↦ ?_, uniformBudgetPower_withinBudget _,
    spacedHoverTrajectory_isFeasible _ le_rfl,
    (isNonnegNormFactor_iff _).mpr fun _ _ _ ↦ by dsimp [eta]; exact zero_le_one,
    activeDiagonalSchedule_isBinary _⟩
  · rw [← clusterSlotMse_div_le_iff]; dsimp [Γ]
    exact le_sup' (f := fun ln : Fin concreteAirCompNetwork.numClusters ×
        Fin concreteAirCompNetwork.numSlots ↦
      clusterSlotMse concreteAirCompNetwork a p eta q ln.1 ln.2 /
        concreteAirCompNetwork.mseThreshold ln.1) (b := (l, n))
      (mem_product.mpr ⟨mem_univ l, mem_univ n⟩)
  · exact sum_nonneg fun n _ ↦ sum_nonneg fun m _ ↦ by
      dsimp [a, activeDiagonalSchedule]; split_ifs <;> norm_num

/-- Non-degenerate 2-UAV, 2-cluster, 2-slot network instance (`σ² = 10⁻³`, `ε_l = 1/4 < 1/2`). -/
noncomputable def sampleAirCompNetwork : AirCompNetwork where
  numUAVs := 2
  numClusters := 2
  numSlots := 2
  clusterSize := fun _ ↦ 2
  numUAVs_pos := by norm_num
  numClusters_pos := by norm_num
  numSlots_pos := by norm_num
  clusterSize_pos := fun _ ↦ by norm_num
  altitude := 10
  altitude_pos := by norm_num
  pathLossExp := 2
  pathLossExp_ge_two := le_rfl
  refChannelGain := 1
  refChannelGain_pos := by norm_num
  noiseVar := (1 : ℝ) / 1000
  noiseVar_pos := by norm_num
  missionDuration := 10
  missionDuration_pos := by norm_num
  mseThreshold := fun _ ↦ (1 : ℝ) / 4
  mseThreshold_pos := fun _ ↦ by norm_num
  powerBudget := fun _ _ ↦ 2
  powerBudget_nonneg := fun _ _ ↦ by norm_num
  maxSpeed := 30
  maxSpeed_nonneg := by norm_num
  minSep := 100
  minSep_nonneg := by norm_num
  devicePos := fun l k ↦ !₂[(l : ℝ) * 200 + (k : ℝ), 0]
  phaseShift := fun _ _ _ _ ↦ 0

lemma sampleAirCompNetwork_threshold_lt_inv_size (l : Fin sampleAirCompNetwork.numClusters) :
    sampleAirCompNetwork.mseThreshold l < 1 / (sampleAirCompNetwork.clusterSize l : ℝ) := by
  dsimp [sampleAirCompNetwork]; norm_num

/-- Concrete non-trivial active-schedule (`a ≠ 0`, `D = 2`) feasibility witness for `\mathscr{P}`
on `sampleAirCompNetwork` with `ε_l < 1 / K_l`, positive power `p = 1`, and `η = 10`. -/
theorem sample_active_feasibleP :
    let a := activeDiagonalSchedule sampleAirCompNetwork
    let p := uniformBudgetPower sampleAirCompNetwork
    let eta : Fin sampleAirCompNetwork.numClusters →
      Fin sampleAirCompNetwork.numUAVs → Fin sampleAirCompNetwork.numSlots → ℝ := fun _ _ _ ↦ 10
    let q := spacedHoverTrajectory sampleAirCompNetwork 200
    IsFeasibleP sampleAirCompNetwork a p eta q ∧ MeetsMinTasks sampleAirCompNetwork a 2 := by
  intro a p eta q
  have htraj : IsFeasibleTrajectory sampleAirCompNetwork q :=
    spacedHoverTrajectory_isFeasible _ (by dsimp [sampleAirCompNetwork]; norm_num)
  have hmin : MeetsMinTasks sampleAirCompNetwork a 2 := by
    rw [meetsMinTasks_iff]; intro l
    have hlt : l.1 < sampleAirCompNetwork.numUAVs := l.2
    have hslot : ∀ n : Fin sampleAirCompNetwork.numSlots,
        ∑ m : Fin sampleAirCompNetwork.numUAVs, a l m n = 1 := fun n ↦ by
      have hs : ∑ m : Fin sampleAirCompNetwork.numUAVs, a l m n =
          ∑ m : Fin sampleAirCompNetwork.numUAVs, if m = ⟨l.1, hlt⟩ then (1 : ℝ) else 0 :=
        sum_congr rfl fun m _ ↦ by dsimp [a, activeDiagonalSchedule]; simp [Fin.ext_iff, eq_comm]
      simp [hs]
    have hN2 : (sampleAirCompNetwork.numSlots : ℝ) = 2 := rfl
    simp [hslot, hN2]
  refine ⟨(isFeasibleP_iff _).mpr ⟨fun l n ↦ ?_, uniformBudgetPower_withinBudget _, htraj,
    (isNonnegNormFactor_iff _).mpr fun _ _ _ ↦ by dsimp [eta]; norm_num,
    activeDiagonalSchedule_isBinary _⟩, hmin⟩
  have hgain_eq : ∀ l' k m, channelGain sampleAirCompNetwork q l' k m n =
      (100 + uavDistSq sampleAirCompNetwork q l' k m n)⁻¹ := by
    intro l' k m; rw [channelGain_eq_rpow_sq]; dsimp [sampleAirCompNetwork]
    norm_num [Real.rpow_neg_one]
  have hp_val : ∀ l' k', p l' k' n = 1 := fun l' k' ↦ by
    simp [p, uniformBudgetPower, sampleAirCompNetwork]
  have hmse_same : ∀ m : Fin sampleAirCompNetwork.numUAVs, l.1 = m.1 →
      alignedSlotMse sampleAirCompNetwork p eta q l m n ≤ 1 / 4 := by
    intro m hlm; rw [alignedSlotMse_def]
    have halign : ∀ k : Fin (sampleAirCompNetwork.clusterSize l),
        (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff sampleAirCompNetwork q l k m n‖ - 1) ^ 2 ≤
          1 / 100 := by
      intro k
      have hdist_hi : uavDistSq sampleAirCompNetwork q l k m n ≤ 1 := by
        rw [uavDistSq_def]; dsimp [q, spacedHoverTrajectory, sampleAirCompNetwork] at hlm ⊢
        have hdiff : !₂[(m.1 : ℝ) * 200, 0] - !₂[(l.1 : ℝ) * 200 + (k.1 : ℝ), 0] =
            !₂[-(k.1 : ℝ), 0] := by ext j; fin_cases j <;> simp [hlm]
        rw [hdiff, norm_euclideanTwo_x0, sq_abs]
        have hk : (k.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.2
        have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
        nlinarith
      have hdist_lo : (100 : ℝ) ≤ 100 + uavDistSq sampleAirCompNetwork q l k m n :=
        le_add_of_nonneg_right (uavDistSq_nonneg _ _ _ _ _ _)
      have hg_lo : (1 : ℝ) / 11 ^ 2 ≤ channelGain sampleAirCompNetwork q l k m n := by
        rw [hgain_eq]; simpa using inv_anti₀ (by positivity) (by linarith : _ ≤ (11 : ℝ) ^ 2)
      have hg_hi : channelGain sampleAirCompNetwork q l k m n ≤ 1 / 10 ^ 2 := by
        rw [hgain_eq]; exact (inv_anti₀ (by norm_num) hdist_lo).trans_eq (by norm_num)
      have hc_lo : (1 : ℝ) / 11 ≤ ‖channelCoeff sampleAirCompNetwork q l k m n‖ := by
        rw [norm_channelCoeff]; exact Real.le_sqrt_of_sq_le (by linarith)
      have hc_hi : ‖channelCoeff sampleAirCompNetwork q l k m n‖ ≤ 1 / 10 := by
        rw [norm_channelCoeff]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      rw [hp_val, Real.sqrt_one, mul_one]; dsimp [eta]; nlinarith
    have hint : interferencePower sampleAirCompNetwork p q l m n ≤ 2 * (10000 : ℝ)⁻¹ := by
      rw [interferencePower_def]
      have hsum_i : ∀ j ∈ univ.erase l,
          ∑ i : Fin (sampleAirCompNetwork.clusterSize j),
            p j i n * channelGain sampleAirCompNetwork q j i m n ≤ 2 * (10000 : ℝ)⁻¹ := by
        intro j hj
        have hterm : ∀ i : Fin (sampleAirCompNetwork.clusterSize j),
            p j i n * channelGain sampleAirCompNetwork q j i m n ≤ (10000 : ℝ)⁻¹ := by
          intro i
          have hne : j.1 ≠ m.1 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext (h.trans hlm.symm))
          have hother : 10000 ≤ uavDistSq sampleAirCompNetwork q j i m n := by
            rw [uavDistSq_def]; dsimp [q, spacedHoverTrajectory, sampleAirCompNetwork]
            have hdiff : !₂[(m.1 : ℝ) * 200, 0] - !₂[(j.1 : ℝ) * 200 + (i.1 : ℝ), 0] =
                !₂[(m.1 : ℝ) * 200 - ((j.1 : ℝ) * 200 + (i.1 : ℝ)), 0] := by
              ext r; fin_cases r <;> simp
            rw [hdiff, norm_euclideanTwo_x0, sq_abs]
            have hi : (i.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp i.2
            have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
            have hL2 : sampleAirCompNetwork.numClusters = 2 := rfl
            have hM2 : sampleAirCompNetwork.numUAVs = 2 := rfl
            have hj2 : j.1 < 2 := hL2 ▸ j.2
            have hm2 : m.1 < 2 := hM2 ▸ m.2
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · have hj0 : j.1 = 0 := by omega
              have hm1 : m.1 = 1 := by omega
              rw [hj0, hm1]; push_cast; nlinarith
            · have hm0 : m.1 = 0 := by omega
              have hj1 : j.1 = 1 := by omega
              rw [hm0, hj1]; push_cast; nlinarith
          have hg : channelGain sampleAirCompNetwork q j i m n ≤ (10000 : ℝ)⁻¹ := by
            rw [hgain_eq]; exact inv_anti₀ (by norm_num) (by linarith)
          rw [hp_val, one_mul]; exact hg
        calc _ ≤ ∑ _i : Fin (sampleAirCompNetwork.clusterSize j), (10000 : ℝ)⁻¹ :=
              sum_le_sum fun i _ ↦ hterm i
          _ = 2 * (10000 : ℝ)⁻¹ := by
              have hKj : sampleAirCompNetwork.clusterSize j = 2 := rfl; simp [hKj]
      have her : (univ.erase l : Finset (Fin sampleAirCompNetwork.numClusters)).card = 1 := by
        rw [card_erase_of_mem (mem_univ l), card_fin]; rfl
      calc _ ≤ ∑ _j ∈ univ.erase l, 2 * (10000 : ℝ)⁻¹ := sum_le_sum hsum_i
        _ = 2 * (10000 : ℝ)⁻¹ := by simp [her]
    have hsum2 : ∑ k : Fin (sampleAirCompNetwork.clusterSize l),
        (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff sampleAirCompNetwork q l k m n‖ - 1) ^ 2 ≤
          2 * (1 / 100) := by
      have hKl : sampleAirCompNetwork.clusterSize l = 2 := rfl
      calc _ ≤ ∑ _k : Fin (sampleAirCompNetwork.clusterSize l), (1 / 100 : ℝ) :=
            sum_le_sum fun k _ ↦ halign k
        _ = 2 * (1 / 100) := by simp [hKl]
    have hKl_r : (sampleAirCompNetwork.clusterSize l : ℝ) = 2 := rfl
    have hnoise : sampleAirCompNetwork.noiseVar = 1 / 1000 := rfl
    have heta_eq : eta l m n = 10 := rfl
    rw [hKl_r, hnoise, heta_eq]; linarith
  have hthr : sampleAirCompNetwork.mseThreshold l = 1 / 4 := rfl
  rw [hthr, clusterSlotMse_def]
  let m₀ : Fin sampleAirCompNetwork.numUAVs := ⟨l.1, l.2⟩
  have hsum : ∑ m : Fin sampleAirCompNetwork.numUAVs,
      a l m n * alignedSlotMse sampleAirCompNetwork p eta q l m n =
      alignedSlotMse sampleAirCompNetwork p eta q l m₀ n := by
    have hs : ∑ m : Fin sampleAirCompNetwork.numUAVs,
        a l m n * alignedSlotMse sampleAirCompNetwork p eta q l m n =
        ∑ m : Fin sampleAirCompNetwork.numUAVs,
          if m = m₀ then alignedSlotMse sampleAirCompNetwork p eta q l m₀ n else 0 := by
      refine sum_congr rfl fun m _ ↦ ?_
      dsimp [a, activeDiagonalSchedule]
      by_cases hm : m = m₀
      · subst hm; simp [m₀]
      · have hne : l.1 ≠ m.1 := fun h ↦ hm (Fin.ext h.symm)
        simp [hm, hne]
    simp [hs]
  rw [hsum]
  exact hmse_same m₀ rfl

end NonVacuity

end Papers.arxiv_2210_10963
