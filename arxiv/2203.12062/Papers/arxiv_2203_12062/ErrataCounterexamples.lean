module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.MainTheorem

/-!
# Counterexamples for Multi-Row and Multi-Step Tightening Discrepancies (`arXiv:2203.12062v3`)

Compiling Lean 4 counterexamples on genuine discrete-time linear systems, polyhedral state
constraints, and strictly positive probability distributions satisfying all standing assumptions of
`arXiv:2203.12062v3`, demonstrating why the multi-row (`r > 1`) and multi-step (`k > 1`)
repairs in `ConstraintTightening.lean` and `MainTheorem.lean` are necessary.

## Main declarations

- `Papers.arxiv_2203_12062.counterexample_lemma2_multirow`:
  explicit 2-state, 2-row (`r = 2`), 4-outcome (`J = 4`) system at horizon `k = 1` with strictly
  positive pmf `p`, `α = 1 / 12 ∈ (0, 1)`, and `ε = 5 / 12 ∈ (0, 1)` satisfying componentwise
  row-wise CVaR tightening at tail level `ε - ζ_1^* = 1 / 3` while
  violating the total-variation chance constraint.
- `Papers.arxiv_2203_12062.counterexample_remark2_multistep`:
  explicit 1-state, 1-row (`r = 1`), 2-outcome (`J = 2`) system at horizon `k = 2` with strictly
  positive pmf `p`, `α = 1 / 4 ∈ (0, 1)`, and `ε = 1 / 2 ∈ (0, 1)` satisfying the single-step
  norm tightening while violating the total-variation chance
  constraint.
- `Papers.arxiv_2203_12062.counterexample_theorem1_multirow`:
  explicit 2-state, 2-row (`r = 2`), horizon `N = 2` quadratic program instance satisfying
  componentwise CVaR constraints and epigraph cost constraints
  (–) whose control sequence is not feasible for
  Problem 1 (`IsProblem1Feasible`).

## Source correspondence

- :
  `Papers.arxiv_2203_12062.counterexample_lemma2_multirow`.
-  (Remark 2):
  `Papers.arxiv_2203_12062.counterexample_remark2_multistep`.
-  (, Theorem 1):
  `Papers.arxiv_2203_12062.counterexample_theorem1_multirow`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations and references to the
repaired statements.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### Counterexample 1: Multi-row componentwise CVaR tightening (`lem:risk_tighten`) -/

section MultiRowCounterexample

private def ce1Delta : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, -3]
  | 1 => ![-3, 1]
  | 2 => ![-3, -3]
  | 3 => ![-3, -3]

private noncomputable def ce1P : Fin 4 → ℝ := fun _ ↦ 1 / 4

private lemma ce1P_isProbDist : ProbabilityTheory.IsProbDist ce1P := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun _ ↦ by dsimp [ce1P]; norm_num, by simp [ce1P]⟩

private lemma ce1_row_cvar_le (row : Fin 2) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      nominalTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 1) row +
      cvarTailRisk (jointPmf ce1P 1) (5 / 12 - zetaStar ce1P (1 / 12) 1)
        (fun j ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (batchD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 *ᵥ
            stackedDisturbance ce1Delta 1 j)) row) ≤ (0 : Fin 2 → ℝ) row := by
  have hp := ce1P_isProbDist
  have hp1 := isProbDist_jointPmf hp 1
  have hzeta : zetaStar ce1P (1 / 12) 1 = 1 / 12 := zetaStar_eq_alpha hp (by norm_num) 1
  rw [hzeta]
  have hβ : (5 / 12 : ℝ) - 1 / 12 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hnom : nominalTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 1 = 0 := by
    rw [nominalTrajectory_succ, nominalTrajectory_zero]
    simp
  rw [hnom, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
  let C : (Fin 1 → Fin 4) → ℝ := fun j ↦
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (batchD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 *ᵥ
        stackedDisturbance ce1Delta 1 j)) row
  let s : (Fin 1 → Fin 4) → ℝ := fun j ↦ if j 0 = ⟨row.1, by omega⟩ then 4 else 0
  have hfeas : CVaRLPFeasible C (-3) s := by
    rw [cvarLPFeasible_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [s]
      split_ifs <;> norm_num
    · have hj : j 0 = 0 ∨ j 0 = 1 ∨ j 0 = 2 ∨ j 0 = 3 := by omega
      rcases hj with h | h | h | h <;> fin_cases row <;>
        simp [C, s, h, ce1Delta, Fintype.sum_prod_type, Matrix.one_apply,
          Matrix.mulVec, dotProduct] <;> norm_num
  have hobj : cvarLPObj (jointPmf ce1P 1) (1 - (5 / 12 - 1 / 12)) (-3) s ≤ 0 := by
    rw [cvarLPObj_apply]
    have hsum_univ : ∀ f : (Fin 1 → Fin 4) → ℝ,
        (∑ j : Fin 1 → Fin 4, f j) =
          f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) + f (fun _ ↦ 3) := by
      intro f
      let e : Fin 4 ≃ (Fin 1 → Fin 4) :=
        { toFun := fun a _ ↦ a
          invFun := fun j ↦ j 0
          left_inv := fun _ ↦ rfl
          right_inv := fun j ↦ by ext i; fin_cases i; rfl }
      rw [← Equiv.sum_comp e, Fin.sum_univ_four]
      rfl
    rw [hsum_univ]
    fin_cases row <;> simp [jointPmf_apply, ce1P, s] <;> norm_num
  exact (isLeast_cvarTailRiskLPObj hp1 hβ C).2 ⟨-3, s, hfeas, rfl⟩ |>.trans hobj

private lemma ce1_not_tvRisk_le :
    ¬ ProbabilityTheory.tvRisk (jointPmf ce1P 1) (1 / 12)
        (fun j ↦ unsafeIndicator (stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
          (scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 j)) ≤ 5 / 12 := by
  intro hle
  have hp1 := isProbDist_jointPmf ce1P_isProbDist 1
  have hα : (1 / 12 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hnom := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hp1 hα
    (fun j ↦ unsafeIndicator (stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
      (scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 j))).2
    ⟨jointPmf ce1P 1, ProbabilityTheory.self_mem_tvAmbiguitySet hp1 hα.1, rfl⟩
  dsimp only at hnom
  have hsum_univ : ∀ f : (Fin 1 → Fin 4) → ℝ,
      (∑ j : Fin 1 → Fin 4, f j) =
        f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) + f (fun _ ↦ 3) := by
    intro f
    let e : Fin 4 ≃ (Fin 1 → Fin 4) :=
      { toFun := fun a _ ↦ a
        invFun := fun j ↦ j 0
        left_inv := fun _ ↦ rfl
        right_inv := fun j ↦ by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_four]
    rfl
  have h0_out : scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 (fun _ ↦ 0) ∉
      stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [mem_stateConstraintSet_iff, Pi.le_def, not_forall]
    refine ⟨0, ?_⟩
    rw [scenarioState_succ, scenarioState_zero]
    simp [ce1Delta, Matrix.mulVec, dotProduct]
  have h1_out : scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 (fun _ ↦ 1) ∉
      stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [mem_stateConstraintSet_iff, Pi.le_def, not_forall]
    refine ⟨1, ?_⟩
    rw [scenarioState_succ, scenarioState_zero]
    simp [ce1Delta, Matrix.mulVec, dotProduct]
  have h2_in : scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 (fun _ ↦ 2) ∈
      stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [mem_stateConstraintSet_iff]
    intro i
    rw [scenarioState_succ, scenarioState_zero]
    fin_cases i <;> simp [ce1Delta, Matrix.one_apply, Matrix.mulVec, dotProduct]
  have h3_in : scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 (fun _ ↦ 3) ∈
      stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    rw [mem_stateConstraintSet_iff]
    intro i
    rw [scenarioState_succ, scenarioState_zero]
    fin_cases i <;> simp [ce1Delta, Matrix.one_apply, Matrix.mulVec, dotProduct]
  rw [hsum_univ] at hnom
  rw [unsafeIndicator_apply, ite_eq_right h0_out,
    unsafeIndicator_apply, ite_eq_right h1_out,
    unsafeIndicator_apply, ite_eq_left h2_in,
    unsafeIndicator_apply, ite_eq_left h3_in] at hnom
  simp only [jointPmf_apply, ce1P] at hnom
  norm_num at hnom
  have hZ_eq : (fun j ↦ if ce1Delta (j 0) ≤ 0 then (0 : ℝ) else 1) =
      (fun j ↦ unsafeIndicator (stateConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
        (scenarioState (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ce1Delta 1 j)) := by
    ext j
    simp [unsafeIndicator_apply, mem_stateConstraintSet_iff, scenarioState_succ,
      scenarioState_zero]
  rw [hZ_eq] at hnom
  linarith

/-- Counterexample to componentwise multi-row CVaR tightening ( /
): there exists a 2-state, 2-row (`r = 2`), 4-outcome (`J = 4`) linear
system with strictly positive pmf `p`, `α ∈ (0, 1)`, and `ε ∈ (0, 1)` (`ε - ζ_1^* ∈ (0, 1)`)
such that every row `m : Fin 2` satisfies the componentwise CVaR constraint at tail level
`ε - zetaStar p α 1`, yet the total-variation chance constraint fails. -/
theorem counterexample_lemma2_multirow :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ) (F_x : Matrix (Fin 2) (Fin 2) ℝ)
      (g_x : Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (δ_vals : Fin 4 → Fin 2 → ℝ) (p : Fin 4 → ℝ) (α ε : ℝ),
      ProbabilityTheory.IsProbDist p ∧
        (∀ j, 0 < p j) ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ε ∈ Set.Ioo (0 : ℝ) 1 ∧
        ε - zetaStar p α 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ row : Fin 2,
          (F_x *ᵥ nominalTrajectory A B x₀ u 1) row +
            cvarTailRisk (jointPmf p 1) (ε - zetaStar p α 1)
              (fun j ↦ (F_x *ᵥ (batchD A D 1 *ᵥ stackedDisturbance δ_vals 1 j)) row) ≤
            g_x row) ∧
        ¬ ProbabilityTheory.tvRisk (jointPmf p 1) α
            (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
              (scenarioState A B D x₀ u δ_vals 1 j)) ≤ ε := by
  refine ⟨1, 0, 1, 1, 0, 0, 0, ce1Delta, ce1P, 1 / 12, 5 / 12,
    ce1P_isProbDist, fun _ ↦ by dsimp [ce1P]; norm_num,
    by constructor <;> norm_num, by constructor <;> norm_num, ?_,
    ce1_row_cvar_le, ce1_not_tvRisk_le⟩
  rw [zetaStar_eq_alpha ce1P_isProbDist (by norm_num) 1]
  constructor <;> norm_num

/-- Counterexample to unmodified multi-row Theorem 1 ( / ):
there exists a 2-state, 2-row (`r = 2`), horizon `N = 2` quadratic program instance satisfying
all componentwise CVaR constraints at `k = 0, 1` and epigraph cost constraints (`eq:cost_con1`–
`eq:cost_con3`), whose control sequence `u` is not feasible for Problem 1 (`IsProblem1Feasible`). -/
theorem counterexample_theorem1_multirow :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (F_x : Matrix (Fin 2) (Fin 2) ℝ)
      (g_x : Fin 2 → ℝ) (U : Set (Fin 1 → ℝ)) (δ_vals : Fin 4 → Fin 2 → ℝ)
      (p : Fin 4 → ℝ) (α ε : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (m z : ℝ) (s : (Fin 2 → Fin 4) → ℝ),
      Q.IsSymm ∧ R = 1 ∧ ProbabilityTheory.IsProbDist p ∧ (∀ j, 0 < p j) ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ k < 2, u k ∈ U) ∧
        (∀ k < 2, ∀ row : Fin 2,
          ((F_x *ᵥ nominalTrajectory A B x₀ u k) row +
            cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
              (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) row) ≤
            g_x row)) ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals 2 m z s ∧
        ¬ IsProblem1Feasible A B D F_x g_x U δ_vals p α ε 2 x₀ u := by
  have hp := ce1P_isProbDist
  have hQ : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := Matrix.isSymm_one
  have hα : (1 / 12 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let U : Set (Fin 1 → ℝ) := {v | -1 ≤ v 0 ∧ v 0 ≤ 1}
  obtain ⟨m, z, s, hcost, _⟩ :=
    exists_costEpigraphFeasible_eq (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) hQ (1 : Matrix (Fin 1) (Fin 1) ℝ) hp hα ce1Delta 2 0 0
  refine ⟨1, 0, 1, 1, 1, 1, 0, U, ce1Delta, ce1P, 1 / 12, 5 / 12, 0, 0, m, z, s,
    hQ, rfl, hp, fun _ ↦ by dsimp [ce1P]; norm_num, hα, by constructor <;> norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_, hcost, ?_⟩
  · intro k hk row
    interval_cases k
    · have hnom : nominalTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 0 = 0 := nominalTrajectory_zero _ _ _ _
      have hbd : (fun j : Fin 0 → Fin 4 ↦
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            (batchD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 *ᵥ
              stackedDisturbance ce1Delta 0 j)) row) = 0 := by
        ext j
        have hz : batchD (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 *ᵥ
            stackedDisturbance ce1Delta 0 j = 0 := by
          ext i; simp [Matrix.mulVec, dotProduct]
        rw [hz, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply]
      rw [hnom, Matrix.mulVec_zero, Pi.zero_apply, zero_add, hbd]
      have hzeta0 : zetaStar ce1P (1 / 12) 0 = 1 / 12 := zetaStar_eq_alpha hp (by norm_num) 0
      rw [hzeta0]
      have hβ0 : (5 / 12 : ℝ) - 1 / 12 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
      rw [(isCoherentRiskMeasure_cvarTailRisk (isProbDist_jointPmf hp 0) hβ0).map_zero]
    · exact ce1_row_cvar_le row
  · intro hfeas1
    exact ce1_not_tvRisk_le (hfeas1.2 1 (by norm_num))

end MultiRowCounterexample

/-! ### Counterexample 2: Multi-step single-step norm tightening (`eq:tighten_stcon`) -/

section MultiStepCounterexample

private def ce2A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
private def ce2D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
private def ce2Fx : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
private noncomputable def ce2X0 : Fin 1 → ℝ := fun _ ↦ -(1 / 9)
private def ce2Delta : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 else 1
private noncomputable def ce2P : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma ce2P_isProbDist : ProbabilityTheory.IsProbDist ce2P := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun _ ↦ by dsimp [ce2P]; norm_num, by simp [ce2P]⟩

private def fin2FunEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun j := (j 0, j 1)
  left_inv p := by ext <;> rfl
  right_inv j := by ext i; fin_cases i <;> rfl

/-- Counterexample to the unmodified single-step norm bound in Remark 2 at horizon `k = 2`: even
for a scalar (`r = 1, n_x = 1, n_d = 1`)
system with strictly positive pmf `p = [1 / 2, 1 / 2]`, `α = 1 / 4 ∈ (0, 1)`, and
`ε = 1 / 2 ∈ (0, 1)`, the single-step norm constraint holds at `k = 2` while the total-variation
chance constraint is violated (`3 / 4 > 1 / 2`) because `F_x A D = 3` is omitted from the
horizon-`2` disturbance sum. -/
theorem counterexample_remark2_multistep :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ) (F_x : Matrix (Fin 1) (Fin 1) ℝ)
      (g_x : Fin 1 → ℝ) (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (δ_vals : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ) (α ε : ℝ),
      ProbabilityTheory.IsProbDist p ∧
        (∀ j, 0 < p j) ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ε ∈ Set.Ioo (0 : ℝ) 1 ∧
        ε - zetaStar p α 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        (F_x *ᵥ nominalTrajectory A B x₀ u 2) 0 +
          rowL1Norm ((F_x * D) 0) *
            cvarTailRisk p (ε - zetaStar p α 2) (fun a ↦ vecLinfNorm (δ_vals a)) ≤ g_x 0 ∧
        ¬ ProbabilityTheory.tvRisk (jointPmf p 2) α
            (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
              (scenarioState A B D x₀ u δ_vals 2 j)) ≤ ε := by
  have hp := ce2P_isProbDist
  have hzeta : zetaStar ce2P (1 / 4) 2 = 1 / 4 := zetaStar_eq_alpha hp (by norm_num) 2
  refine ⟨ce2A, 0, ce2D, ce2Fx, 0, ce2X0, 0, ce2Delta, ce2P, 1 / 4, 1 / 2,
    hp, fun _ ↦ by dsimp [ce2P]; norm_num,
    by constructor <;> norm_num, by constructor <;> norm_num, ?_, ?_, ?_⟩
  · rw [hzeta]
    constructor <;> norm_num
  · rw [hzeta]
    have hβ : (1 / 2 : ℝ) - 1 / 4 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hcvar_le : cvarTailRisk ce2P (1 / 2 - 1 / 4)
        (fun a ↦ vecLinfNorm (ce2Delta a)) ≤ 1 := by
      refine (isLeast_cvarTailRiskLPObj hp hβ _).2 ⟨1, 0, ?_, ?_⟩
      · rw [cvarLPFeasible_iff]
        refine ⟨fun _ ↦ le_rfl, fun a ↦ ?_⟩
        fin_cases a <;> simp [vecLinfNorm_eq_sup', ce2Delta]
      · simp [cvarLPObj_apply, ce2P]
    have hnom : (ce2Fx *ᵥ nominalTrajectory ce2A (0 : Matrix (Fin 1) (Fin 1) ℝ) ce2X0 0 2) 0 =
        -1 := by
      rw [nominalTrajectory_succ, nominalTrajectory_succ, nominalTrajectory_zero]
      simp [ce2A, ce2Fx, ce2X0, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      norm_num
    have hnorm : rowL1Norm ((ce2Fx * ce2D) 0) = 1 := by
      simp [rowL1Norm_apply, ce2Fx, ce2D, Matrix.mul_apply]
    rw [hnom, hnorm, one_mul]
    simp only [Pi.zero_apply]
    linarith
  · intro hle
    have hp2 := isProbDist_jointPmf hp 2
    have hα : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    let q : (Fin 2 → Fin 2) → ℝ := fun j ↦ if j 0 = 0 then 1 / 8 else 3 / 8
    have hq_prob : ProbabilityTheory.IsProbDist q := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [q]; split_ifs <;> norm_num
      · rw [← Equiv.sum_comp fin2FunEquiv, Fintype.sum_prod_type]
        simp [q, fin2FunEquiv]
        norm_num
    have hq_tv : ProbabilityTheory.finTvDist q (jointPmf ce2P 2) ≤ 1 / 4 := by
      rw [ProbabilityTheory.finTvDist_eq_sum_max_sub hq_prob hp2, ← Equiv.sum_comp fin2FunEquiv,
        Fintype.sum_prod_type]
      simp [q, fin2FunEquiv, jointPmf_apply, ce2P]
      norm_num
    have hwc := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hp2 hα
      (fun j ↦ unsafeIndicator (stateConstraintSet ce2Fx 0)
        (scenarioState ce2A (0 : Matrix (Fin 1) (Fin 1) ℝ) ce2D ce2X0 0 ce2Delta 2 j))).2
      ⟨q, ⟨hq_prob, hq_tv⟩, rfl⟩
    have h_out : ∀ j : Fin 2 → Fin 2, j 0 = 1 →
        scenarioState ce2A (0 : Matrix (Fin 1) (Fin 1) ℝ) ce2D ce2X0 0 ce2Delta 2 j ∉
          stateConstraintSet ce2Fx 0 := by
      intro j hj0
      rw [mem_stateConstraintSet_iff, Pi.le_def, not_forall]
      refine ⟨0, ?_⟩
      rw [scenarioState_succ, scenarioState_succ, scenarioState_zero]
      have hj1 : j 1 = 0 ∨ j 1 = 1 := Fin.exists_fin_two.mp ⟨j 1, rfl⟩
      rcases hj1 with h1 | h1 <;>
        simp [ce2A, ce2D, ce2Fx, ce2X0, ce2Delta, hj0, h1, Matrix.mulVec, dotProduct] <;>
        norm_num
    have h_in : ∀ j : Fin 2 → Fin 2, j 0 = 0 →
        scenarioState ce2A (0 : Matrix (Fin 1) (Fin 1) ℝ) ce2D ce2X0 0 ce2Delta 2 j ∈
          stateConstraintSet ce2Fx 0 := by
      intro j hj0
      rw [mem_stateConstraintSet_iff]
      intro i
      fin_cases i
      rw [scenarioState_succ, scenarioState_succ, scenarioState_zero]
      have hj1 : j 1 = 0 ∨ j 1 = 1 := Fin.exists_fin_two.mp ⟨j 1, rfl⟩
      rcases hj1 with h1 | h1 <;>
        simp [ce2A, ce2D, ce2Fx, ce2X0, ce2Delta, hj0, h1, Matrix.mulVec, dotProduct] <;>
        norm_num
    have hsum_q : (∑ j : Fin 2 → Fin 2,
        q j * unsafeIndicator (stateConstraintSet ce2Fx 0)
          (scenarioState ce2A (0 : Matrix (Fin 1) (Fin 1) ℝ) ce2D ce2X0 0 ce2Delta 2 j)) =
        3 / 4 := by
      have hpt : ∀ j : Fin 2 → Fin 2,
          q j * unsafeIndicator (stateConstraintSet ce2Fx 0)
            (scenarioState ce2A (0 : Matrix (Fin 1) (Fin 1) ℝ) ce2D ce2X0 0 ce2Delta 2 j) =
          if j 0 = 0 then 0 else 3 / 8 := by
        intro j
        split_ifs with hj0
        · rw [unsafeIndicator_apply, ite_eq_left (h_in j hj0), mul_zero]
        · have hj1 : j 0 = 1 := by omega
          rw [unsafeIndicator_apply, ite_eq_right (h_out j hj1), mul_one]
          simp [q, hj1]
      simp_rw [hpt]
      rw [← Equiv.sum_comp fin2FunEquiv, Fintype.sum_prod_type]
      simp [fin2FunEquiv]
      norm_num
    linarith

end MultiStepCounterexample

end Papers.arxiv_2203_12062
