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
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster Scheduling and UAV Association Duality

Formalization of Section III.A (`Subproblem:A original` through Algorithm 1) of
`arXiv:2210.10963v1`.

## Main declarations

- `IsFeasibleSubA`, `IsFeasibleSubARelaxed`: Binary and LP-relaxed scheduling subproblem.
- `partialLagrangian`, `dualDomA`, `dualFunA`: Partial Lagrangian and Lagrange dual function.
- `bddBelow_partialLagrangian_iff_sum_lambda_eq_one`, `dualFunA_le_sInf_subARelaxed`:
  Dual boundedness (Lemma 1) and weak duality.
- `dualAssocCost`, `optGammaFromAssoc`, `sort_indicator_minimizes_box_card`,
  `optClusterAssoc`, `optClusterAssoc_achieves_dualFunA`: Cluster decomposition and Theorem 1.
- `dualSubgradientBeta`, `dualSubgradientNu`, `dualSubgradientLambda`, `dualUpdateStep`,
  `initDualLambda`, `partialLagrangian_supergradient_ineq`: Projected dual ascent and
  supergradient inequality.

## Source correspondence (`arXiv:2210.10963v1`, Section III.A)

- `\eqref{Subproblem:A original}`, `\eqref{Cons:target MSE-A}`: `IsFeasibleSubA`,
  `IsFeasibleSubARelaxed`.
- `\eqref{Subproblem:A dual function}`, Lemma 1:
  `partialLagrangian`, `dualDomA`, `dualFunA`, `bddBelow_partialLagrangian_iff_sum_lambda_eq_one`.
- `\eqref{Subproblem:A dual function-A}`, Theorem 1,
  `\eqref{Eq:A-solution}`, `\eqref{Eq:Gamma-solution}`: `dualAssocCost`,
  `sort_indicator_minimizes_box_card`, `optClusterAssoc`, `optClusterAssoc_achieves_dualFunA`,
  `optGammaFromAssoc`.
- `\eqref{Eq:beta}`, `\eqref{Eq:lambda}`, Algorithm 1:
  `dualSubgradientBeta`, `dualSubgradientNu`, `dualSubgradientLambda`, `dualUpdateStep`,
  `initDualLambda`, `partialLagrangian_supergradient_ineq`.

## Formalization Notes

- `\eqref{Subproblem:A dual function}` writes `\mathcal{L}(\eta, ...)` instead of `\Gamma`.
- `\eqref{Eq:beta}` writes `\sum_{L=1}^L a_{l,m}[n]` instead of `\sum_{l=1}^L a_{l,m}[n]`.
- `\eqref{Eq:lambda}` has an unmatched `(`; `dualSubgradientLambda` uses the true partial
  derivative `(∑ m, a l m n * mseRatios l m n) - Γ`.
- Algorithm 1 step 2 writes `\lambda_{l,n} = 1/(KN)` instead of `1/(LN)`.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset

section SubproblemAndDual

variable (P : AirCompNetwork)
  (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)

/-- Binary cluster scheduling and association feasibility (`\eqref{Subproblem:A original}`). -/
def IsFeasibleSubA (D : ℕ) (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  IsBinarySchedule P a ∧ MeetsMinTasks P a D ∧
    ∀ l n, (∑ m : Fin P.numUAVs, a l m n * mseRatios l m n) ≤ Γ

lemma isFeasibleSubA_def (D : ℕ) (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsFeasibleSubA P mseRatios D Γ a = (IsBinarySchedule P a ∧ MeetsMinTasks P a D ∧
      ∀ l n, (∑ m : Fin P.numUAVs, a l m n * mseRatios l m n) ≤ Γ) := by rfl

lemma isFeasibleSubA_iff {mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {D : ℕ} {Γ : ℝ} {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsFeasibleSubA P mseRatios D Γ a ↔ IsBinarySchedule P a ∧ MeetsMinTasks P a D ∧
      ∀ l n, (∑ m : Fin P.numUAVs, a l m n * mseRatios l m n) ≤ Γ := by rw [isFeasibleSubA_def]

/-- LP-relaxed cluster scheduling and association feasibility. -/
def IsFeasibleSubARelaxed (D : ℕ) (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  IsRelaxedSchedule P a ∧ MeetsMinTasks P a D ∧
    ∀ l n, (∑ m : Fin P.numUAVs, a l m n * mseRatios l m n) ≤ Γ

lemma isFeasibleSubARelaxed_def (D : ℕ) (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsFeasibleSubARelaxed P mseRatios D Γ a = (IsRelaxedSchedule P a ∧ MeetsMinTasks P a D ∧
      ∀ l n, (∑ m : Fin P.numUAVs, a l m n * mseRatios l m n) ≤ Γ) := by rfl

lemma isFeasibleSubARelaxed_iff
    {mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {D : ℕ} {Γ : ℝ} {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsFeasibleSubARelaxed P mseRatios D Γ a ↔ IsRelaxedSchedule P a ∧ MeetsMinTasks P a D ∧
      ∀ l n, (∑ m : Fin P.numUAVs, a l m n * mseRatios l m n) ≤ Γ := by
  rw [isFeasibleSubARelaxed_def]

lemma IsFeasibleSubA.toRelaxed
    {mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {D : ℕ} {Γ : ℝ} {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsFeasibleSubA P mseRatios D Γ a) : IsFeasibleSubARelaxed P mseRatios D Γ a := by
  rw [isFeasibleSubA_iff] at ha; rw [isFeasibleSubARelaxed_iff]
  exact ⟨ha.1.toRelaxed, ha.2.1, ha.2.2⟩

/-- Partial Lagrangian of the relaxed scheduling subproblem. -/
noncomputable def partialLagrangian (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) : ℝ :=
  (1 - ∑ l, ∑ n, lam l n) * Γ +
    (∑ l, ∑ n, ∑ m, a l m n * (lam l n * mseRatios l m n + beta l n + nu m n)) -
    (∑ l, ∑ n, beta l n) - (∑ m, ∑ n, nu m n)

lemma partialLagrangian_def (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    partialLagrangian P mseRatios Γ a lam beta nu = (1 - ∑ l, ∑ n, lam l n) * Γ +
      (∑ l, ∑ n, ∑ m, a l m n * (lam l n * mseRatios l m n + beta l n + nu m n)) -
      (∑ l, ∑ n, beta l n) - (∑ m, ∑ n, nu m n) := by rfl

/-- Feasible association domain for the Lagrange dual (`\eqref{Subproblem:A dual function}`). -/
def dualDomA (D : ℕ) : Set (Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :=
  {a | (∀ l m n, 0 ≤ a l m n ∧ a l m n ≤ 1) ∧ MeetsMinTasks P a D}

lemma dualDomA_def (D : ℕ) :
    dualDomA P D = {a | (∀ l m n, 0 ≤ a l m n ∧ a l m n ≤ 1) ∧ MeetsMinTasks P a D} := by rfl

@[simp]
lemma mem_dualDomA_iff {D : ℕ} {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    a ∈ dualDomA P D ↔ (∀ l m n, 0 ≤ a l m n ∧ a l m n ≤ 1) ∧
      ∀ l, (D : ℝ) ≤ ∑ n, ∑ m, a l m n := by
  rw [dualDomA_def, Set.mem_ofPred_eq, meetsMinTasks_iff]

lemma IsFeasibleSubARelaxed.mem_dualDomA
    {mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {D : ℕ} {Γ : ℝ} {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsFeasibleSubARelaxed P mseRatios D Γ a) : a ∈ dualDomA P D := by
  rw [isFeasibleSubARelaxed_iff] at ha; rw [mem_dualDomA_iff]
  exact ⟨((isRelaxedSchedule_iff P).mp ha.1).2.2, (meetsMinTasks_iff P).mp ha.2.1⟩

lemma dualDomA_nonempty_iff {D : ℕ} :
    (dualDomA P D).Nonempty ↔ D ≤ P.numUAVs * P.numSlots := by
  constructor
  · rintro ⟨a, ha⟩; rw [mem_dualDomA_iff] at ha
    have hle : (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a ⟨0, P.numClusters_pos⟩ m n) ≤
        ((P.numUAVs * P.numSlots : ℕ) : ℝ) :=
      (sum_le_sum fun n _ ↦ sum_le_sum fun m _ ↦ (ha.1 _ m n).2).trans_eq
        (by simp [Nat.cast_mul, mul_comm])
    exact Nat.cast_le.mp ((ha.2 ⟨0, P.numClusters_pos⟩).trans hle)
  · intro hD
    refine ⟨fun _ _ _ ↦ 1, (mem_dualDomA_iff P).mpr ⟨fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    intro _; simpa [Nat.cast_mul, mul_comm] using (Nat.cast_le.mpr hD :
      (D : ℝ) ≤ (P.numUAVs * P.numSlots : ℕ))

/-- Lagrange dual function `g(λ, β, ν)` (`\eqref{Subproblem:A dual function}`). -/
noncomputable def dualFunA (D : ℕ) (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) : ℝ :=
  sInf {v | ∃ Γ, ∃ a ∈ dualDomA P D, v = partialLagrangian P mseRatios Γ a lam beta nu}

lemma dualFunA_def (D : ℕ) (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    dualFunA P mseRatios D lam beta nu =
      sInf {v | ∃ Γ, ∃ a ∈ dualDomA P D,
        v = partialLagrangian P mseRatios Γ a lam beta nu} := by rfl

lemma partialLagrangian_image_eq (D : ℕ) (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    (fun p : ℝ × (Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) ↦
        partialLagrangian P mseRatios p.1 p.2 lam beta nu) '' (Set.univ ×ˢ dualDomA P D) =
      {v | ∃ Γ, ∃ a ∈ dualDomA P D, v = partialLagrangian P mseRatios Γ a lam beta nu} := by
  ext v; simp [eq_comm]

private lemma bddBelow_partialLagrangian_of_sum_lambda_eq_one (D : ℕ)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) (hsum : 1 - ∑ l, ∑ n, lam l n = 0) :
    BddBelow ((fun p : ℝ × (Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) ↦
      partialLagrangian P mseRatios p.1 p.2 lam beta nu) '' (Set.univ ×ˢ dualDomA P D)) := by
  refine ⟨-(∑ l, ∑ n, ∑ m, |lam l n * mseRatios l m n + beta l n + nu m n|) -
      (∑ l, ∑ n, beta l n) - (∑ m, ∑ n, nu m n), ?_⟩
  rintro _ ⟨⟨Γ, a⟩, ⟨_, ha⟩, rfl⟩
  rw [mem_dualDomA_iff] at ha; dsimp only; rw [partialLagrangian_def, hsum, zero_mul, zero_add]
  have hterm : ∀ l m n, -|lam l n * mseRatios l m n + beta l n + nu m n| ≤
      a l m n * (lam l n * mseRatios l m n + beta l n + nu m n) := fun l m n ↦ by
    set c := lam l n * mseRatios l m n + beta l n + nu m n
    have h0 := (ha.1 l m n).1; have h1 := (ha.1 l m n).2
    rcases le_total c 0 with hc | hc
    · have : c ≤ a l m n * c := by nlinarith
      linarith [neg_abs_le c]
    · have : 0 ≤ a l m n * c := mul_nonneg h0 hc
      linarith [abs_nonneg c]
  have hsum_le : -(∑ l, ∑ n, ∑ m, |lam l n * mseRatios l m n + beta l n + nu m n|) ≤
      ∑ l, ∑ n, ∑ m, a l m n * (lam l n * mseRatios l m n + beta l n + nu m n) := by
    simpa [sum_neg_distrib] using sum_le_sum fun l _ ↦ sum_le_sum fun n _ ↦
      sum_le_sum fun m _ ↦ hterm l m n
  linarith

/-- Lemma 1: boundedness of the dual minimization problem holds
if and only if `1 - ∑_{l,n} λ_{l,n} = 0`. -/
theorem bddBelow_partialLagrangian_iff_sum_lambda_eq_one {D : ℕ} (hD : D ≤ P.numUAVs * P.numSlots)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    BddBelow ((fun p : ℝ × (Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) ↦
      partialLagrangian P mseRatios p.1 p.2 lam beta nu) '' (Set.univ ×ˢ dualDomA P D)) ↔
      (1 - ∑ l, ∑ n, lam l n = 0) := by
  refine ⟨fun hbdd ↦ ?_, bddBelow_partialLagrangian_of_sum_lambda_eq_one P mseRatios D lam beta nu⟩
  rcases hbdd with ⟨B, hB⟩
  obtain ⟨a₀, ha₀⟩ := (dualDomA_nonempty_iff P).mpr hD
  set c := 1 - ∑ l, ∑ n, lam l n
  set C₀ := (∑ l, ∑ n, ∑ m, a₀ l m n * (lam l n * mseRatios l m n + beta l n + nu m n)) -
      (∑ l, ∑ n, beta l n) - (∑ m, ∑ n, nu m n)
  by_contra hc
  have hval : B ≤ c * ((B - C₀ - 1) / c) + C₀ := by
    refine hB ⟨((B - C₀ - 1) / c, a₀), ⟨Set.mem_univ _, ha₀⟩, ?_⟩
    dsimp only; rw [partialLagrangian_def]; ring
  have hsimp : c * ((B - C₀ - 1) / c) + C₀ = B - 1 := by field_simp [hc]; ring
  linarith

private lemma partialLagrangian_sub_eq (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    partialLagrangian P mseRatios Γ a lam beta nu - Γ =
      (∑ l, ∑ n, lam l n * ((∑ m, a l m n * mseRatios l m n) - Γ)) +
      (∑ l, ∑ n, beta l n * ((∑ m, a l m n) - 1)) +
      (∑ m, ∑ n, nu m n * ((∑ l, a l m n) - 1)) := by
  rw [partialLagrangian_def]
  have h1 : (∑ l, ∑ n, lam l n * ((∑ m, a l m n * mseRatios l m n) - Γ)) =
      (∑ l, ∑ n, ∑ m, a l m n * (lam l n * mseRatios l m n)) - (∑ l, ∑ n, lam l n) * Γ := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_sum]; congr 1
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ by ring
  have h2 : (∑ l, ∑ n, beta l n * ((∑ m, a l m n) - 1)) =
      (∑ l, ∑ n, ∑ m, a l m n * beta l n) - (∑ l, ∑ n, beta l n) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sum]; congr 1
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ by ring
  have h3 : (∑ m, ∑ n, nu m n * ((∑ l, a l m n) - 1)) =
      (∑ l, ∑ n, ∑ m, a l m n * nu m n) - (∑ m, ∑ n, nu m n) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sum]; congr 1
    rw [sum_comm]; conv_lhs => arg 2; ext n; rw [sum_comm]
    rw [sum_comm]; exact sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦
      sum_congr rfl fun m _ ↦ by ring
  have hsplit : (∑ l, ∑ n, ∑ m, a l m n * (lam l n * mseRatios l m n + beta l n + nu m n)) =
      (∑ l, ∑ n, ∑ m, a l m n * (lam l n * mseRatios l m n)) +
      (∑ l, ∑ n, ∑ m, a l m n * beta l n) + (∑ l, ∑ n, ∑ m, a l m n * nu m n) := by
    simp_rw [mul_add, sum_add_distrib]
  linarith

lemma partialLagrangian_le_of_isFeasibleSubARelaxed {D : ℕ} {Γ : ℝ}
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {lam beta : Fin P.numClusters → Fin P.numSlots → ℝ}
    {nu : Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hlam : ∀ l n, 0 ≤ lam l n) (hbeta : ∀ l n, 0 ≤ beta l n) (hnu : ∀ m n, 0 ≤ nu m n)
    (ha : IsFeasibleSubARelaxed P mseRatios D Γ a) :
    partialLagrangian P mseRatios Γ a lam beta nu ≤ Γ := by
  rw [isFeasibleSubARelaxed_iff, isRelaxedSchedule_iff] at ha
  have hdiff := partialLagrangian_sub_eq P mseRatios Γ a lam beta nu
  have s1 : (∑ l, ∑ n, lam l n * ((∑ m, a l m n * mseRatios l m n) - Γ)) ≤ 0 :=
    sum_nonpos fun l _ ↦ sum_nonpos fun n _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam l n) (sub_nonpos.mpr (ha.2.2 l n))
  have s2 : (∑ l, ∑ n, beta l n * ((∑ m, a l m n) - 1)) ≤ 0 :=
    sum_nonpos fun l _ ↦ sum_nonpos fun n _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hbeta l n) (sub_nonpos.mpr (ha.1.1 l n))
  have s3 : (∑ m, ∑ n, nu m n * ((∑ l, a l m n) - 1)) ≤ 0 :=
    sum_nonpos fun m _ ↦ sum_nonpos fun n _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hnu m n) (sub_nonpos.mpr (ha.1.2.1 m n))
  linarith

lemma bddBelow_feasibleSubARelaxed (D : ℕ) :
    BddBelow {Γ | ∃ a, IsFeasibleSubARelaxed P mseRatios D Γ a} := by
  let l₀ : Fin P.numClusters := ⟨0, P.numClusters_pos⟩
  let n₀ : Fin P.numSlots := ⟨0, P.numSlots_pos⟩
  refine ⟨-(∑ m, |mseRatios l₀ m n₀|), fun Γ ⟨a, ha⟩ ↦ ?_⟩
  rw [isFeasibleSubARelaxed_iff, isRelaxedSchedule_iff] at ha
  have h1 : -(∑ m, |mseRatios l₀ m n₀|) ≤ ∑ m, a l₀ m n₀ * mseRatios l₀ m n₀ := by
    rw [← sum_neg_distrib]; refine sum_le_sum fun m _ ↦ ?_
    have h0 := (ha.1.2.2 l₀ m n₀).1; have h1' := (ha.1.2.2 l₀ m n₀).2
    rcases le_total (mseRatios l₀ m n₀) 0 with hm | hm
    · have : mseRatios l₀ m n₀ ≤ a l₀ m n₀ * mseRatios l₀ m n₀ := by nlinarith
      linarith [neg_abs_le (mseRatios l₀ m n₀)]
    · have : 0 ≤ a l₀ m n₀ * mseRatios l₀ m n₀ := mul_nonneg h0 hm
      linarith [abs_nonneg (mseRatios l₀ m n₀)]
  exact h1.trans (ha.2.2 l₀ n₀)

/-- Weak duality for the relaxed scheduling subproblem when `∑_{l,n} λ_{l,n} = 1`. -/
theorem dualFunA_le_sInf_subARelaxed {D : ℕ}
    {lam beta : Fin P.numClusters → Fin P.numSlots → ℝ}
    {nu : Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hlam : ∀ l n, 0 ≤ lam l n) (hbeta : ∀ l n, 0 ≤ beta l n) (hnu : ∀ m n, 0 ≤ nu m n)
    (hsum : (∑ l, ∑ n, lam l n) = 1) (hfeas : ∃ Γ a, IsFeasibleSubARelaxed P mseRatios D Γ a) :
    dualFunA P mseRatios D lam beta nu ≤
      sInf {Γ | ∃ a, IsFeasibleSubARelaxed P mseRatios D Γ a} := by
  obtain ⟨Γ₀, a₀, ha₀⟩ := hfeas
  have hbdd : BddBelow
      {v | ∃ Γ, ∃ a ∈ dualDomA P D, v = partialLagrangian P mseRatios Γ a lam beta nu} := by
    rw [← partialLagrangian_image_eq]
    exact bddBelow_partialLagrangian_of_sum_lambda_eq_one P mseRatios D lam beta nu
      (sub_eq_zero.mpr hsum.symm)
  refine le_csInf ⟨Γ₀, a₀, ha₀⟩ fun Γ ⟨a, ha⟩ ↦ ?_
  rw [dualFunA_def]
  exact (csInf_le hbdd ⟨Γ, a, ha.mem_dualDomA, rfl⟩).trans
    (partialLagrangian_le_of_isFeasibleSubARelaxed P mseRatios hlam hbeta hnu ha)

/-- Dual association cost `x_{l,m}[n] = λ_{l,n} (mse_{l,m,n}/ε_l) + β_{l,n} + ν_{m,n}`. -/
noncomputable def dualAssocCost (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  lam l n * mseRatios l m n + beta l n + nu m n

lemma dualAssocCost_def (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    dualAssocCost P mseRatios lam beta nu =
      fun l m n ↦ lam l n * mseRatios l m n + beta l n + nu m n := by rfl

@[simp]
lemma dualAssocCost_apply (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    dualAssocCost P mseRatios lam beta nu l m n =
      lam l n * mseRatios l m n + beta l n + nu m n := by rfl

lemma dualAssocCost_nonneg {mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {lam beta : Fin P.numClusters → Fin P.numSlots → ℝ}
    {nu : Fin P.numUAVs → Fin P.numSlots → ℝ} (hmse : ∀ l m n, 0 ≤ mseRatios l m n)
    (hlam : ∀ l n, 0 ≤ lam l n) (hbeta : ∀ l n, 0 ≤ beta l n) (hnu : ∀ m n, 0 ≤ nu m n)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ dualAssocCost P mseRatios lam beta nu l m n :=
  add_nonneg (add_nonneg (mul_nonneg (hlam l n) (hmse l m n)) (hbeta l n)) (hnu m n)

/-- When `∑_{l,n} λ_{l,n} = 1`, `partialLagrangian` separates across clusters `l`. -/
theorem partialLagrangian_eq_sum_clusterCost_of_sum_lambda_eq_one (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) (hsum : (∑ l, ∑ n, lam l n) = 1) :
    partialLagrangian P mseRatios Γ a lam beta nu =
      (∑ l, ∑ n, ∑ m, a l m n * dualAssocCost P mseRatios lam beta nu l m n) -
      (∑ l, ∑ n, beta l n) - (∑ m, ∑ n, nu m n) := by
  rw [partialLagrangian_def, sub_eq_zero.mpr hsum.symm, zero_mul, zero_add]
  simp only [dualAssocCost_apply]

/-- Optimal `Γ⋆` induced by association `A` (`\eqref{Eq:Gamma-solution}`). -/
noncomputable def optGammaFromAssoc
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, P.numClusters_pos⟩, ⟨0, P.numSlots_pos⟩), Finset.mem_univ _⟩
    (fun p : Fin P.numClusters × Fin P.numSlots ↦ ∑ m, a p.1 m p.2 * mseRatios p.1 m p.2)

lemma optGammaFromAssoc_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    optGammaFromAssoc P mseRatios a =
      Finset.univ.sup' ⟨(⟨0, P.numClusters_pos⟩, ⟨0, P.numSlots_pos⟩), Finset.mem_univ _⟩
        (fun p : Fin P.numClusters × Fin P.numSlots ↦
          ∑ m, a p.1 m p.2 * mseRatios p.1 m p.2) := by rfl

lemma sum_mseRatios_le_optGammaFromAssoc
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    (∑ m, a l m n * mseRatios l m n) ≤ optGammaFromAssoc P mseRatios a :=
  Finset.le_sup' (fun p : Fin P.numClusters × Fin P.numSlots ↦
    ∑ m, a p.1 m p.2 * mseRatios p.1 m p.2) (Finset.mem_univ (l, n))

lemma optGammaFromAssoc_le_iff
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ) :
    optGammaFromAssoc P mseRatios a ≤ Γ ↔ ∀ l n, (∑ m, a l m n * mseRatios l m n) ≤ Γ :=
  ⟨fun h l n ↦ (sum_mseRatios_le_optGammaFromAssoc P mseRatios a l n).trans h,
    fun h ↦ Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2⟩

lemma isFeasibleSubA_optGammaFromAssoc {D : ℕ}
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hbin : IsBinarySchedule P a) (hmin : MeetsMinTasks P a D) :
    IsFeasibleSubA P mseRatios D (optGammaFromAssoc P mseRatios a) a :=
  (isFeasibleSubA_iff P).mpr ⟨hbin, hmin, sum_mseRatios_le_optGammaFromAssoc P mseRatios a⟩

end SubproblemAndDual

/-! ### Theorem 1: Closed-form binary solution via `Tuple.sort` -/

/-- Binary indicator selecting the `D` smallest entries of `x : Fin K → ℝ`. -/
noncomputable def sortIndicator {K : ℕ} (x : Fin K → ℝ) (D : ℕ) (j : Fin K) : ℝ :=
  if ((Tuple.sort x).symm j : ℕ) < D then 1 else 0

lemma sortIndicator_def {K : ℕ} (x : Fin K → ℝ) (D : ℕ) :
    sortIndicator x D = fun j ↦ if ((Tuple.sort x).symm j : ℕ) < D then 1 else 0 := by rfl

@[simp]
lemma sortIndicator_apply {K : ℕ} (x : Fin K → ℝ) (D : ℕ) (j : Fin K) :
    sortIndicator x D j = if ((Tuple.sort x).symm j : ℕ) < D then 1 else 0 := by rfl

lemma sortIndicator_apply_sort {K : ℕ} (x : Fin K → ℝ) (D : ℕ) (i : Fin K) :
    sortIndicator x D (Tuple.sort x i) = if (i : ℕ) < D then 1 else 0 := by simp

lemma sortIndicator_binary {K : ℕ} (x : Fin K → ℝ) (D : ℕ) (j : Fin K) :
    sortIndicator x D j = 0 ∨ sortIndicator x D j = 1 := by
  rw [sortIndicator_apply]; split_ifs <;> simp

lemma sortIndicator_bounds {K : ℕ} (x : Fin K → ℝ) (D : ℕ) (j : Fin K) :
    0 ≤ sortIndicator x D j ∧ sortIndicator x D j ≤ 1 := by
  rcases sortIndicator_binary x D j with h | h <;> rw [h] <;> norm_num

lemma sortIndicator_sum_eq {K D : ℕ} (hDK : D ≤ K) (x : Fin K → ℝ) :
    (∑ j : Fin K, sortIndicator x D j) = D := by
  rw [← Equiv.sum_comp (Tuple.sort x)]; simp_rw [sortIndicator_apply_sort, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < D) =
      Finset.univ.image (Fin.castLE hDK) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective hDK), Finset.card_fin]

/-- Sorting indicator `sortIndicator x D` minimizes `∑ j, a j * x j` over the box-cardinality
polytope `{a | (∀ j, 0 ≤ a j ≤ 1) ∧ D ≤ ∑ j, a j}` when `0 ≤ x`. -/
theorem sort_indicator_minimizes_box_card {K D : ℕ} (hDK : D ≤ K) (x : Fin K → ℝ)
    (hx : ∀ i, 0 ≤ x i) {a : Fin K → ℝ}
    (ha_box : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (ha_sum : (D : ℝ) ≤ ∑ j : Fin K, a j) :
    ∑ j : Fin K, sortIndicator x D j * x j ≤ ∑ j : Fin K, a j * x j := by
  let π := Tuple.sort x
  let c : ℝ := if hD : 0 < D then x (π ⟨D - 1, by omega⟩) else 0
  have hc_nonneg : 0 ≤ c := by dsimp [c]; split_ifs with hD <;> [exact hx _; exact le_rfl]
  have hmono : Monotone (x ∘ π) := Tuple.monotone_sort x
  have hpoint : ∀ i : Fin K,
      (a (π i) - sortIndicator x D (π i)) * c ≤ (a (π i) - sortIndicator x D (π i)) * x (π i) := by
    intro i; rw [sortIndicator_apply_sort]
    by_cases hi : (i : ℕ) < D
    · have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
      have hxc : x (π i) ≤ c := by
        dsimp [c]; split_ifs; exact hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))
      have hcoef : a (π i) - (if (i : ℕ) < D then (1 : ℝ) else 0) ≤ 0 := by
        split_ifs; linarith [(ha_box (π i)).2]
      exact mul_le_mul_of_nonpos_left hxc hcoef
    · have hc_le : c ≤ x (π i) := by
        dsimp [c]; split_ifs with hD <;> [exact hmono (Fin.mk_le_mk.mpr (by omega)); exact hx _]
      have hcoef : 0 ≤ a (π i) - (if (i : ℕ) < D then (1 : ℝ) else 0) := by
        split_ifs; exact (ha_box (π i)).1.trans_eq (sub_zero _).symm
      exact mul_le_mul_of_nonneg_left hc_le hcoef
  have hsum_diff : 0 ≤ ∑ i : Fin K, (a (π i) - sortIndicator x D (π i)) := by
    simp_rw [sum_sub_distrib, Equiv.sum_comp π a, Equiv.sum_comp π (sortIndicator x D),
      sortIndicator_sum_eq hDK x]
    linarith
  have htot : (∑ i : Fin K, (a (π i) - sortIndicator x D (π i))) * c ≤
      ∑ i : Fin K, (a (π i) - sortIndicator x D (π i)) * x (π i) := by
    rw [sum_mul]; exact sum_le_sum fun i _ ↦ hpoint i
  have hperm : ∑ i : Fin K, (a (π i) - sortIndicator x D (π i)) * x (π i) =
      (∑ j : Fin K, a j * x j) - (∑ j : Fin K, sortIndicator x D j * x j) := by
    simp_rw [sub_mul, sum_sub_distrib]
    rw [Equiv.sum_comp π (fun j ↦ a j * x j), Equiv.sum_comp π (fun j ↦ sortIndicator x D j * x j)]
  linarith [mul_nonneg hsum_diff hc_nonneg]

section ClusterOptAndSubgradient

variable (P : AirCompNetwork)

section OptCluster
variable (x : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)

/-- Closed-form binary optimal association `A⋆` (`\eqref{Eq:A-solution}`). -/
noncomputable def optClusterAssoc (D : ℕ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  sortIndicator (fun i ↦ x l (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) D
    (finProdFinEquiv (m, n))

lemma optClusterAssoc_def (D : ℕ) :
    optClusterAssoc P x D = fun l m n ↦
      sortIndicator (fun i ↦ x l (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) D
        (finProdFinEquiv (m, n)) := by rfl

lemma optClusterAssoc_binary (D : ℕ) (l : Fin P.numClusters) (m : Fin P.numUAVs)
    (n : Fin P.numSlots) : optClusterAssoc P x D l m n = 0 ∨ optClusterAssoc P x D l m n = 1 :=
  sortIndicator_binary _ D _

lemma optClusterAssoc_bounds (D : ℕ) (l : Fin P.numClusters) (m : Fin P.numUAVs)
    (n : Fin P.numSlots) : 0 ≤ optClusterAssoc P x D l m n ∧ optClusterAssoc P x D l m n ≤ 1 :=
  sortIndicator_bounds _ D _

lemma optClusterAssoc_sum_eq {D : ℕ} (hD : D ≤ P.numUAVs * P.numSlots) (l : Fin P.numClusters) :
    (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, optClusterAssoc P x D l m n) = D := by
  rw [sum_comm, ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv _).trans (sortIndicator_sum_eq hD _)

lemma optClusterAssoc_mem_dualDomA {D : ℕ} (hD : D ≤ P.numUAVs * P.numSlots) :
    optClusterAssoc P x D ∈ dualDomA P D := by
  rw [mem_dualDomA_iff]
  exact ⟨optClusterAssoc_bounds P x D, fun l ↦ by rw [optClusterAssoc_sum_eq P x hD l]⟩

lemma optClusterAssoc_apply_sort (D : ℕ) (l : Fin P.numClusters)
    (i : Fin (P.numUAVs * P.numSlots)) :
    let π := Tuple.sort (fun j ↦ x l (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    optClusterAssoc P x D l (finProdFinEquiv.symm (π i)).1 (finProdFinEquiv.symm (π i)).2 =
      if (i : ℕ) < D then 1 else 0 := by
  intro π; rw [optClusterAssoc]; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  exact sortIndicator_apply_sort _ D i

/-- Theorem 1: `optClusterAssoc` minimizes each cluster's linear
dual subproblem `\eqref{Subproblem:A dual function-A}` when `x_{l,m}[n] ≥ 0`. -/
theorem optClusterAssoc_minimizes_clusterCost {D : ℕ} (hD : D ≤ P.numUAVs * P.numSlots)
    (l : Fin P.numClusters) (hx : ∀ m n, 0 ≤ x l m n)
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha_box : ∀ m n, 0 ≤ a l m n ∧ a l m n ≤ 1)
    (ha_sum : (D : ℝ) ≤ ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n) :
    (∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, optClusterAssoc P x D l m n * x l m n) ≤
      ∑ n : Fin P.numSlots, ∑ m : Fin P.numUAVs, a l m n * x l m n := by
  let xFlat : Fin (P.numUAVs * P.numSlots) → ℝ :=
    fun i ↦ x l (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let aFlat : Fin (P.numUAVs * P.numSlots) → ℝ :=
    fun i ↦ a l (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have haFlat_sum : (D : ℝ) ≤ ∑ i : Fin (P.numUAVs * P.numSlots), aFlat i := by
    rw [← Equiv.sum_comp finProdFinEquiv aFlat, Fintype.sum_prod_type, sum_comm]
    simpa only [aFlat, Equiv.symm_apply_apply] using ha_sum
  have hmin := sort_indicator_minimizes_box_card hD xFlat (fun _ ↦ hx _ _) (fun _ ↦ ha_box _ _)
    haFlat_sum
  have hL : (∑ n, ∑ m, optClusterAssoc P x D l m n * x l m n) =
      ∑ i, sortIndicator xFlat D i * xFlat i := by
    rw [sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
    exact sum_congr rfl fun p _ ↦ by simp only [optClusterAssoc, xFlat, Equiv.symm_apply_apply]
  have hR : (∑ n, ∑ m, a l m n * x l m n) = ∑ i, aFlat i * xFlat i := by
    rw [sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
    exact sum_congr rfl fun p _ ↦ by simp only [aFlat, xFlat, Equiv.symm_apply_apply]
  linarith

end OptCluster

/-- `optClusterAssoc` attains the dual function value `dualFunA` whenever `∑_{l,n} λ_{l,n} = 1`
and `dualAssocCost ≥ 0`. -/
theorem optClusterAssoc_achieves_dualFunA
    (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    {D : ℕ} (hD : D ≤ P.numUAVs * P.numSlots) (Γ : ℝ)
    (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) (hsum : (∑ l, ∑ n, lam l n) = 1)
    (hx : ∀ l m n, 0 ≤ dualAssocCost P mseRatios lam beta nu l m n) :
    dualFunA P mseRatios D lam beta nu = partialLagrangian P mseRatios Γ
      (optClusterAssoc P (dualAssocCost P mseRatios lam beta nu) D) lam beta nu := by
  let aStar := optClusterAssoc P (dualAssocCost P mseRatios lam beta nu) D
  have haStar : aStar ∈ dualDomA P D := optClusterAssoc_mem_dualDomA P _ hD
  have hbdd : BddBelow
      {v | ∃ Γ', ∃ a ∈ dualDomA P D, v = partialLagrangian P mseRatios Γ' a lam beta nu} := by
    rw [← partialLagrangian_image_eq]
    exact bddBelow_partialLagrangian_of_sum_lambda_eq_one P mseRatios D lam beta nu
      (sub_eq_zero.mpr hsum.symm)
  refine le_antisymm (by rw [dualFunA_def]; exact csInf_le hbdd ⟨Γ, aStar, haStar, rfl⟩) ?_
  rw [dualFunA_def]
  refine le_csInf ⟨_, Γ, aStar, haStar, rfl⟩ fun _ ⟨Γ', a, ha, hEq⟩ ↦ ?_
  subst hEq; rw [mem_dualDomA_iff] at ha
  rw [partialLagrangian_eq_sum_clusterCost_of_sum_lambda_eq_one P mseRatios Γ aStar lam beta nu
      hsum,
    partialLagrangian_eq_sum_clusterCost_of_sum_lambda_eq_one P mseRatios Γ' a lam beta nu hsum]
  have hsum_le :
      (∑ l, ∑ n, ∑ m, aStar l m n * dualAssocCost P mseRatios lam beta nu l m n) ≤
      (∑ l, ∑ n, ∑ m, a l m n * dualAssocCost P mseRatios lam beta nu l m n) :=
    sum_le_sum fun l _ ↦ optClusterAssoc_minimizes_clusterCost P _ hD l (hx l)
      (fun m n ↦ ha.1 l m n) (ha.2 l)
  linarith

/-! ### Dual subgradients, projected ascent step, and supergradient inequality -/

section Subgradients

variable (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ)
  (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
  (lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
  (nu : Fin P.numUAVs → Fin P.numSlots → ℝ) (stepSize : ℝ)

/-- Dual subgradient with respect to `β_{l,n}` (`\eqref{Eq:beta}`). -/
noncomputable def dualSubgradientBeta (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  (∑ m, a l m n) - 1

lemma dualSubgradientBeta_def :
    dualSubgradientBeta P a = fun l n ↦ (∑ m, a l m n) - 1 := by rfl

@[simp]
lemma dualSubgradientBeta_apply (l : Fin P.numClusters) (n : Fin P.numSlots) :
    dualSubgradientBeta P a l n = (∑ m, a l m n) - 1 := by rfl

/-- Dual subgradient with respect to `ν_{m,n}` (`\eqref{Eq:beta}`). -/
noncomputable def dualSubgradientNu (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  (∑ l, a l m n) - 1

lemma dualSubgradientNu_def :
    dualSubgradientNu P a = fun m n ↦ (∑ l, a l m n) - 1 := by rfl

@[simp]
lemma dualSubgradientNu_apply (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    dualSubgradientNu P a m n = (∑ l, a l m n) - 1 := by rfl

/-- Dual subgradient with respect to `λ_{l,n}` (partial derivative of `partialLagrangian` wrt
`λ_{l,n}`, correcting `\eqref{Eq:lambda}`). -/
noncomputable def dualSubgradientLambda (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  (∑ m, a l m n * mseRatios l m n) - Γ

lemma dualSubgradientLambda_def :
    dualSubgradientLambda P mseRatios Γ a =
      fun l n ↦ (∑ m, a l m n * mseRatios l m n) - Γ := by rfl

@[simp]
lemma dualSubgradientLambda_apply (l : Fin P.numClusters) (n : Fin P.numSlots) :
    dualSubgradientLambda P mseRatios Γ a l n = (∑ m, a l m n * mseRatios l m n) - Γ := by rfl

/-- Uniform initial dual multiplier `λ_{l,n} = 1 / (L N)` for Algorithm 1. -/
noncomputable def initDualLambda (_l : Fin P.numClusters) (_n : Fin P.numSlots) : ℝ :=
  1 / ((P.numClusters : ℝ) * (P.numSlots : ℝ))

lemma initDualLambda_def :
    initDualLambda P = fun _ _ ↦ 1 / ((P.numClusters : ℝ) * (P.numSlots : ℝ)) := by rfl

lemma initDualLambda_nonneg (l : Fin P.numClusters) (n : Fin P.numSlots) :
    0 ≤ initDualLambda P l n := by rw [initDualLambda_def]; positivity

lemma sum_initDualLambda_eq_one :
    (∑ l : Fin P.numClusters, ∑ n : Fin P.numSlots, initDualLambda P l n) = 1 := by
  have hL : (P.numClusters : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.numClusters_pos.ne'
  have hN : (P.numSlots : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.numSlots_pos.ne'
  simp [initDualLambda, hL, hN]

/-- Projected dual ascent update for `β` (`\eqref{Eq:beta}`). -/
noncomputable def dualUpdateBeta (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  max 0 (beta l n + stepSize * dualSubgradientBeta P a l n)

lemma dualUpdateBeta_def :
    dualUpdateBeta P a beta stepSize =
      fun l n ↦ max 0 (beta l n + stepSize * dualSubgradientBeta P a l n) := by rfl

@[simp]
lemma dualUpdateBeta_apply (l : Fin P.numClusters) (n : Fin P.numSlots) :
    dualUpdateBeta P a beta stepSize l n =
      max 0 (beta l n + stepSize * ((∑ m, a l m n) - 1)) := by
  rw [dualUpdateBeta_def]; simp

lemma dualUpdateBeta_nonneg (l : Fin P.numClusters) (n : Fin P.numSlots) :
    0 ≤ dualUpdateBeta P a beta stepSize l n := le_max_left 0 _

/-- Projected dual ascent update for `ν` (`\eqref{Eq:beta}`). -/
noncomputable def dualUpdateNu (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  max 0 (nu m n + stepSize * dualSubgradientNu P a m n)

lemma dualUpdateNu_def :
    dualUpdateNu P a nu stepSize =
      fun m n ↦ max 0 (nu m n + stepSize * dualSubgradientNu P a m n) := by rfl

@[simp]
lemma dualUpdateNu_apply (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    dualUpdateNu P a nu stepSize m n =
      max 0 (nu m n + stepSize * ((∑ l, a l m n) - 1)) := by
  rw [dualUpdateNu_def]; simp

lemma dualUpdateNu_nonneg (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ dualUpdateNu P a nu stepSize m n := le_max_left 0 _

/-- Unnormalized projected step `λ_{l,n}^{t+1/2}` (`\eqref{Eq:lambda}`). -/
noncomputable def dualUpdateLambdaRaw (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  max 0 (lam l n + stepSize * dualSubgradientLambda P mseRatios Γ a l n)

lemma dualUpdateLambdaRaw_def :
    dualUpdateLambdaRaw P mseRatios Γ a lam stepSize =
      fun l n ↦ max 0 (lam l n + stepSize * dualSubgradientLambda P mseRatios Γ a l n) := by
  rfl

@[simp]
lemma dualUpdateLambdaRaw_apply (l : Fin P.numClusters) (n : Fin P.numSlots) :
    dualUpdateLambdaRaw P mseRatios Γ a lam stepSize l n =
      max 0 (lam l n + stepSize * ((∑ m, a l m n * mseRatios l m n) - Γ)) := by
  rw [dualUpdateLambdaRaw_def]; simp

/-- Normalized projected dual ascent update for `λ` (`\eqref{Eq:lambda}`). -/
noncomputable def dualUpdateLambda (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  dualUpdateLambdaRaw P mseRatios Γ a lam stepSize l n /
    ∑ l', ∑ n', dualUpdateLambdaRaw P mseRatios Γ a lam stepSize l' n'

lemma dualUpdateLambda_def :
    dualUpdateLambda P mseRatios Γ a lam stepSize = fun l n ↦
      dualUpdateLambdaRaw P mseRatios Γ a lam stepSize l n /
        ∑ l', ∑ n', dualUpdateLambdaRaw P mseRatios Γ a lam stepSize l' n' := by rfl

lemma dualUpdateLambda_nonneg (l : Fin P.numClusters) (n : Fin P.numSlots) :
    0 ≤ dualUpdateLambda P mseRatios Γ a lam stepSize l n :=
  div_nonneg (le_max_left 0 _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_left 0 _)

lemma sum_dualUpdateLambda_eq_one
    (hpos : 0 < ∑ l', ∑ n', dualUpdateLambdaRaw P mseRatios Γ a lam stepSize l' n') :
    (∑ l, ∑ n, dualUpdateLambda P mseRatios Γ a lam stepSize l n) = 1 := by
  simp only [dualUpdateLambda, ← sum_div]; exact div_self hpos.ne'

/-- Combined projected dual ascent step `(λ^{t+1}, β^{t+1}, ν^{t+1})` (Algorithm 1, step 5). -/
noncomputable def dualUpdateStep :
    (Fin P.numClusters → Fin P.numSlots → ℝ) × (Fin P.numClusters → Fin P.numSlots → ℝ) ×
    (Fin P.numUAVs → Fin P.numSlots → ℝ) :=
  (dualUpdateLambda P mseRatios Γ a lam stepSize,
   dualUpdateBeta P a beta stepSize, dualUpdateNu P a nu stepSize)

lemma dualUpdateStep_def :
    dualUpdateStep P mseRatios Γ a lam beta nu stepSize =
      (dualUpdateLambda P mseRatios Γ a lam stepSize,
       dualUpdateBeta P a beta stepSize, dualUpdateNu P a nu stepSize) := by rfl

end Subgradients

lemma partialLagrangian_diff_eq_inner
    (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ₀ : ℝ)
    (a₀ : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (lam₀ beta₀ lam beta : Fin P.numClusters → Fin P.numSlots → ℝ)
    (nu₀ nu : Fin P.numUAVs → Fin P.numSlots → ℝ) :
    partialLagrangian P mseRatios Γ₀ a₀ lam beta nu -
        partialLagrangian P mseRatios Γ₀ a₀ lam₀ beta₀ nu₀ =
      (∑ l, ∑ n, (lam l n - lam₀ l n) * dualSubgradientLambda P mseRatios Γ₀ a₀ l n) +
      (∑ l, ∑ n, (beta l n - beta₀ l n) * dualSubgradientBeta P a₀ l n) +
      (∑ m, ∑ n, (nu m n - nu₀ m n) * dualSubgradientNu P a₀ m n) := by
  have hL := partialLagrangian_sub_eq P mseRatios Γ₀ a₀ lam beta nu
  have hL₀ := partialLagrangian_sub_eq P mseRatios Γ₀ a₀ lam₀ beta₀ nu₀
  simp only [dualSubgradientLambda_apply, dualSubgradientBeta_apply, dualSubgradientNu_apply]
  simp_rw [sub_mul, sum_sub_distrib]; linarith

/-- Supergradient inequality for `dualFunA` at any minimizer `(Γ₀, a₀)` of `partialLagrangian`
at `(λ₀, β₀, ν₀)` when `∑_{l,n} λ_{l,n} = 1`. -/
theorem partialLagrangian_supergradient_ineq
    (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) {D : ℕ} (Γ₀ : ℝ)
    {a₀ : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha₀ : a₀ ∈ dualDomA P D)
    {lam₀ beta₀ lam beta : Fin P.numClusters → Fin P.numSlots → ℝ}
    {nu₀ nu : Fin P.numUAVs → Fin P.numSlots → ℝ}
    (hmin : ∀ Γ a, a ∈ dualDomA P D →
      partialLagrangian P mseRatios Γ₀ a₀ lam₀ beta₀ nu₀ ≤
        partialLagrangian P mseRatios Γ a lam₀ beta₀ nu₀)
    (hsum : (∑ l, ∑ n, lam l n) = 1) :
    dualFunA P mseRatios D lam beta nu ≤ dualFunA P mseRatios D lam₀ beta₀ nu₀ +
      ((∑ l, ∑ n, (lam l n - lam₀ l n) * dualSubgradientLambda P mseRatios Γ₀ a₀ l n) +
       (∑ l, ∑ n, (beta l n - beta₀ l n) * dualSubgradientBeta P a₀ l n) +
       (∑ m, ∑ n, (nu m n - nu₀ m n) * dualSubgradientNu P a₀ m n)) := by
  have hbdd : BddBelow
      {v | ∃ Γ, ∃ a ∈ dualDomA P D, v = partialLagrangian P mseRatios Γ a lam beta nu} := by
    rw [← partialLagrangian_image_eq]
    exact bddBelow_partialLagrangian_of_sum_lambda_eq_one P mseRatios D lam beta nu
      (sub_eq_zero.mpr hsum.symm)
  have hle : dualFunA P mseRatios D lam beta nu ≤
      partialLagrangian P mseRatios Γ₀ a₀ lam beta nu := by
    rw [dualFunA_def]; exact csInf_le hbdd ⟨Γ₀, a₀, ha₀, rfl⟩
  have hbdd₀ : BddBelow
      {v | ∃ Γ, ∃ a ∈ dualDomA P D, v = partialLagrangian P mseRatios Γ a lam₀ beta₀ nu₀} :=
    ⟨_, by rintro _ ⟨Γ, a, ha, rfl⟩; exact hmin Γ a ha⟩
  have heq₀ : dualFunA P mseRatios D lam₀ beta₀ nu₀ =
      partialLagrangian P mseRatios Γ₀ a₀ lam₀ beta₀ nu₀ := by
    rw [dualFunA_def]
    refine le_antisymm (csInf_le hbdd₀ ⟨Γ₀, a₀, ha₀, rfl⟩) (le_csInf ⟨_, Γ₀, a₀, ha₀, rfl⟩ ?_)
    rintro _ ⟨Γ, a, ha, rfl⟩; exact hmin Γ a ha
  linarith [partialLagrangian_diff_eq_inner P mseRatios Γ₀ a₀ lam₀ beta₀ lam beta nu₀ nu]

end ClusterOptAndSubgradient

/-! ### Non-vacuity witnesses -/

lemma isFeasibleSubA_of_numClusters_le_numUAVs (P : AirCompNetwork)
    (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (hLM : P.numClusters ≤ P.numUAVs) :
    let a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ :=
      fun l m _ ↦ if (l : ℕ) = (m : ℕ) then 1 else 0
    IsFeasibleSubA P mseRatios P.numSlots (optGammaFromAssoc P mseRatios a) a := by
  intro a
  have hrow : ∀ l n, (∑ m : Fin P.numUAVs, a l m n) = 1 := fun l n ↦ by
    have heq : (∑ m : Fin P.numUAVs, a l m n) =
        ∑ m : Fin P.numUAVs, if m = ⟨l.1, lt_of_lt_of_le l.2 hLM⟩ then (1 : ℝ) else 0 :=
      sum_congr rfl fun m _ ↦ by simp [a, Fin.ext_iff, eq_comm]
    rw [heq]; simp
  refine isFeasibleSubA_optGammaFromAssoc P mseRatios ?_ ?_
  · rw [isBinarySchedule_iff]
    refine ⟨fun l n ↦ (hrow l n).le, fun m n ↦ ?_, fun l m _ ↦ by dsimp [a]; split_ifs <;> simp⟩
    by_cases hm : (m : ℕ) < P.numClusters
    · have heq : (∑ l : Fin P.numClusters, a l m n) =
          ∑ l : Fin P.numClusters, if l = ⟨m.1, hm⟩ then (1 : ℝ) else 0 :=
        sum_congr rfl fun l _ ↦ by simp [a, Fin.ext_iff]
      rw [heq]; simp
    · have hzero : (∑ l : Fin P.numClusters, a l m n) = 0 := sum_eq_zero fun l _ ↦ by
        dsimp [a]; rw [ite_eq_right_iff]; intro h; exact absurd (h ▸ l.2) hm
      linarith
  · rw [meetsMinTasks_iff]; intro l
    simp_rw [hrow, sum_const, card_fin, nsmul_eq_mul, mul_one, le_rfl]

lemma concreteAirCompNetwork_dualDomA_nonempty :
    (dualDomA concreteAirCompNetwork 1).Nonempty :=
  (dualDomA_nonempty_iff concreteAirCompNetwork).mpr
    (Nat.mul_pos concreteAirCompNetwork.numUAVs_pos concreteAirCompNetwork.numSlots_pos)

end Papers.arxiv_2210_10963
