module

/- Source paper attribution (adapted work):
   Adapted from: Shaofeng Lu, Minling Feng, and Kunpeng Wu, "On the Exactness of an
   Energy-efficient Train Control model based on Convex Optimization", arXiv:2202.06303 (v1),
   https://arxiv.org/abs/2202.06303. Copyright (c) 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2202_06303.ExactnessTheorem

/-!
# Counterexamples to Unconditional Relaxation Exactness

Standing-assumption-compliant counterexamples demonstrating the necessity of the terminal
quadratic bound (`v_N^2 ≤ β_N`) and the interior braking-to-traction transition slack/efficiency
conditions in the relaxation exactness analysis of Shaofeng Lu, Minling Feng, and Kunpeng Wu,
*On the Exactness of an Energy-efficient Train Control model based on Convex Optimization*
(`arXiv:2202.06303v1`, Sections 2.2 and 3.2):

1. **Literal terminal quadratic-constraint omission (`Counterexample A`)**: on
   `Papers.arxiv_2202_06303.literalTerminalGapParams`, omitting `v_N^2 ≤ β_N` as literally written
   in Equation (11) (line 201) forces `β_2 = 0 < v_2^2` at every literal relaxed optimum and
   yields a strictly lower objective than every nonconvex feasible trajectory
   (`Papers.arxiv_2202_06303.literalTerminalGapCounterexample`).
2. **Interior regenerative-to-traction transition gap (`Counterexample B`)**: on
   `Papers.arxiv_2202_06303.part2CounterParams`, even when `v_N^2 ≤ β_N` is enforced for all `N`
   segments, all physical conditions hold, `M g ΔH_1 = 0`, and strict force and power slack hold on
   every segment, a steep downhill regenerative segment followed by a steep uphill traction segment
   with low braking efficiency (`η_b = 1 / 4`) forces `v_2^2 < β_2 = 4` at every full-horizon
   relaxed optimum and yields a strictly lower objective than every nonconvex feasible trajectory
   (`Papers.arxiv_2202_06303.part2RegenTransitionCounterexample`).

## Main declarations

* **Counterexample A (terminal quadratic-constraint omission)**:
  `Papers.arxiv_2202_06303.literalTerminalGapParams`,
  `Papers.arxiv_2202_06303.literalTerminalGapParams_def`,
  `Papers.arxiv_2202_06303.literalTerminalGapParams_isPhysical`,
  `Papers.arxiv_2202_06303.literalTerminalGapParams_flatStart`,
  `Papers.arxiv_2202_06303.literalTerminalGapCounterexample`,
  `Papers.arxiv_2202_06303.not_theorem1_literal`.
* **Counterexample B (interior regenerative-to-traction transition gap)**:
  `Papers.arxiv_2202_06303.part2CounterParams`,
  `Papers.arxiv_2202_06303.part2CounterParams_def`,
  `Papers.arxiv_2202_06303.part2CounterParams_isPhysical`,
  `Papers.arxiv_2202_06303.part2CounterParams_flatStart`,
  `Papers.arxiv_2202_06303.part2Counter_strict_slack`,
  `Papers.arxiv_2202_06303.part2RegenTransitionCounterexample`,
  `Papers.arxiv_2202_06303.not_theorem1_fullHorizon_unconditional`,
  `Papers.arxiv_2202_06303.not_assumption2_at_fullRelaxedOptimal`.

## Source correspondence

* `arXiv:2202.06303v1`, Section 2.2 (Equation (11), line 201) vs. Section 3
  (Assumption 2, line 335): `Papers.arxiv_2202_06303.literalTerminalGapCounterexample`,
  `Papers.arxiv_2202_06303.not_theorem1_literal`,
  `Papers.arxiv_2202_06303.not_assumption2_at_fullRelaxedOptimal`.
* `arXiv:2202.06303v1`, Subsection 3.2 (lines 485–562):
  `Papers.arxiv_2202_06303.part2RegenTransitionCounterexample`,
  `Papers.arxiv_2202_06303.not_theorem1_fullHorizon_unconditional`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 3) for the exact statement discrepancies
illustrated by these counterexamples.
-/

public section

namespace Papers.arxiv_2202_06303

private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (k : Fin 2) : P k := by
  fin_cases k
  · exact h0
  · exact h1

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (k : Fin 3) :
    P k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private theorem ofVars_objective_lt_of_single_work_lt {N : ℕ} {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    {u α β : Fin N → ℝ} {i : Fin N}
    (hEi : S.E i = P.minSegmentEnergy (S.F i * P.segLen))
    (hWi : P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i < S.F i * P.segLen)
    (hWne : ∀ k : Fin N, k ≠ i →
      P.relaxedSegmentWork (u k) (Fin.cases 0 β k.castSucc) (β k) k = S.F k * P.segLen) :
    (RelaxedTraj.ofVars P u α β).objective < S.objective := by
  have hSE := (isRelaxedFeasible_iff P S |>.mp hS).2.2.2.2.2.2.2.2.2.2.2.2
  rw [RelaxedTraj.objective_def, RelaxedTraj.objective_def]
  have hEi_lt : (RelaxedTraj.ofVars P u α β).E i < S.E i := by
    rw [RelaxedTraj.ofVars_E, hEi]
    exact P.strictMono_minSegmentEnergy hP.tractEff_pos hP.brakeEff_pos hWi
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, hEi_lt⟩
  by_cases hk : k = i
  · exact hk ▸ hEi_lt.le
  · rw [RelaxedTraj.ofVars_E, hWne k hk, TrainParams.minSegmentEnergy_def]
    exact max_le (hSE k).1 (hSE k).2

/-! ### 1. Counterexample A: Literal Terminal Quadratic-Constraint Omission -/

/-- Flat two-segment physical EETC instance illustrating that omitting `v_N^2 ≤ β_N` in the
literal relaxed formulation forces `β_2 = 0 < v_2^2` at every literal relaxed optimum. -/
def literalTerminalGapParams : TrainParams 2 :=
  ⟨1, 2, 2, 10, ![0, 0], 1, 1, 1, 100, 100, 100, 1, 1, ![2, 2]⟩

/-- Definitional equation for `Papers.arxiv_2202_06303.literalTerminalGapParams`. -/
theorem literalTerminalGapParams_def :
    literalTerminalGapParams =
      ⟨1, 2, 2, 10, ![0, 0], 1, 1, 1, 100, 100, 100, 1, 1, ![2, 2]⟩ := by rfl

/-- `literalTerminalGapParams` satisfies all physical positivity and efficiency conditions. -/
theorem literalTerminalGapParams_isPhysical : literalTerminalGapParams.IsPhysical := by
  rw [literalTerminalGapParams_def, TrainParams.isPhysical_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    forall_fin2 (by norm_num) (by norm_num)⟩ <;> norm_num

/-- `literalTerminalGapParams` satisfies the flat-start condition `M g ΔH_1 = 0`. -/
theorem literalTerminalGapParams_flatStart :
    literalTerminalGapParams.mass * literalTerminalGapParams.gravity *
      literalTerminalGapParams.altDiff 0 = 0 := by
  rw [literalTerminalGapParams_def]; norm_num

private theorem literalTerminal_nonconvex_feasible :
    IsNonconvexFeasible literalTerminalGapParams
      (NonconvexTraj.ofSpeeds literalTerminalGapParams ![1, 1]) := by
  rw [isNonconvexFeasible_ofSpeeds_iff literalTerminalGapParams_isPhysical.segLen_pos]
  have hc1 : Fin.cases (motive := fun _ ↦ ℝ) 0 (![1, 1] : Fin 2 → ℝ) (1 : Fin 2).castSucc = 1 := rfl
  refine ⟨forall_fin2 (by norm_num [literalTerminalGapParams_def])
      (by norm_num [literalTerminalGapParams_def]),
    by simp only [Fin.sum_univ_two, literalTerminalGapParams_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num,
    forall_fin2 (by norm_num [literalTerminalGapParams_def, TrainParams.segmentWork_def,
      TrainParams.davisDrag_def]) (by rw [hc1]; norm_num [literalTerminalGapParams_def,
        TrainParams.segmentWork_def, TrainParams.davisDrag_def]),
    forall_fin2 (by norm_num [literalTerminalGapParams_def, TrainParams.segmentWork_def,
      TrainParams.davisDrag_def]) (by rw [hc1]; norm_num [literalTerminalGapParams_def,
        TrainParams.segmentWork_def, TrainParams.davisDrag_def])⟩

/-- Standing-assumption-compliant counterexample for the literal Section 2.2 terminal constraint:
on `literalTerminalGapParams`, both formulations attain global optima, and every literal relaxed
optimum `S₂` satisfies `S₂.β 2 = 0` and `S₂.β 2 < S₂.v 2 ^ 2` while achieving a strictly lower
objective than every nonconvex feasible trajectory. -/
theorem literalTerminalGapCounterexample :
    (∃ S₁ : NonconvexTraj 2, IsNonconvexOptimal literalTerminalGapParams S₁) ∧
      (∃ S₂ : RelaxedTraj 2, IsRelaxedOptimal literalTerminalGapParams S₂) ∧
      (∀ S₂ : RelaxedTraj 2, IsRelaxedOptimal literalTerminalGapParams S₂ →
        S₂.β 2 = 0 ∧ S₂.β 2 < S₂.v 2 ^ 2 ∧
        ∀ S₁ : NonconvexTraj 2, IsNonconvexFeasible literalTerminalGapParams S₁ →
          S₂.objective < S₁.objective) := by
  have hβ2_eq_zero : ∀ S₂ : RelaxedTraj 2,
      IsRelaxedOptimal literalTerminalGapParams S₂ → S₂.β 2 = 0 := fun S₂ hopt₂ ↦ by
    have hS₂ := hopt₂.1; have hS₂_copy := hS₂; rw [isRelaxedFeasible_iff] at hS₂_copy
    rcases hS₂_copy with ⟨_, hβ0, hvpos, hβnn, hSα, hSsq, hSβlim, hStime, hfd, hwork, hSF, hSP, _⟩
    by_contra hne; have hβ2_pos : 0 < S₂.β 2 := lt_of_le_of_ne (hβnn 1) (Ne.symm hne)
    let T : RelaxedTraj 2 := RelaxedTraj.ofVars literalTerminalGapParams
      (fun k ↦ S₂.v k.succ) S₂.α ![S₂.β 1, 0]
    have hF0_eq : S₂.F 0 = 2 * S₂.β 1 + S₂.v 1 + 1 := by
      have hw := hwork 0; have hfd0 := hfd 0
      simp only [literalTerminalGapParams_def, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, TrainParams.relaxedDavisDrag_def] at hw hfd0; linarith [hβ0]
    have hF1_eq : S₂.F 1 = 2 * S₂.β 2 - S₂.β 1 + S₂.v 2 + 1 := by
      have hw := hwork 1; have hfd1 := hfd 1
      rw [show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl] at hw
      rw [show (1 : Fin 2).succ = 2 from rfl] at hfd1
      simp only [literalTerminalGapParams_def, Matrix.cons_val_one, Matrix.cons_val_zero,
        TrainParams.relaxedDavisDrag_def] at hw hfd1; linarith
    have hβ1_le : S₂.β 1 ≤ 4 := by
      have h := hSβlim 0
      simp only [literalTerminalGapParams_def, Fin.succ_zero_eq_one, Matrix.cons_val_zero] at h
      norm_num at h; exact h
    have hW0_T : literalTerminalGapParams.relaxedSegmentWork (S₂.v (0 : Fin 2).succ)
        (Fin.cases 0 ![S₂.β 1, 0] (0 : Fin 2).castSucc) (![S₂.β 1, 0] 0) 0 = S₂.F 0 := by
      simp only [literalTerminalGapParams_def, TrainParams.relaxedSegmentWork_def,
        TrainParams.relaxedDavisDrag_def, Fin.castSucc_zero, Fin.cases_zero, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero]; linarith [hF0_eq]
    have hW1_T : literalTerminalGapParams.relaxedSegmentWork (S₂.v (1 : Fin 2).succ)
        (Fin.cases 0 ![S₂.β 1, 0] (1 : Fin 2).castSucc) (![S₂.β 1, 0] 1) 1 =
        S₂.F 1 - 2 * S₂.β 2 := by
      rw [show Fin.cases (motive := fun _ ↦ ℝ) 0 ![S₂.β 1, 0] (1 : Fin 2).castSucc =
          S₂.β 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
      simp only [literalTerminalGapParams_def, TrainParams.relaxedSegmentWork_def,
        TrainParams.relaxedDavisDrag_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [hF1_eq]
    have hv2 : 0 < S₂.v 2 := hvpos 1
    have hT_feas : IsRelaxedFeasible literalTerminalGapParams T := by
      rw [isRelaxedFeasible_ofVars_iff literalTerminalGapParams_isPhysical.segLen_pos]
      refine ⟨hvpos, forall_fin2 (hβnn 0) (by norm_num), hSα,
        forall_fin2 (fun _ ↦ hSsq 0 (by decide)) (fun hi ↦ absurd hi (by decide)),
        forall_fin2 (hSβlim 0) (by norm_num [literalTerminalGapParams_def]), hStime,
        forall_fin2
          (by rw [hW0_T]; have h := hSF 0; simp only [literalTerminalGapParams_def] at h ⊢
              exact ⟨by linarith, by linarith⟩)
          (by rw [hW1_T]; have h := hSF 1; simp only [literalTerminalGapParams_def] at h ⊢
              exact ⟨by linarith, by linarith⟩),
        forall_fin2
          (by rw [hW0_T]; have h := hSP 0; simp only [literalTerminalGapParams_def] at h ⊢
              exact ⟨by linarith, by linarith⟩)
          (by rw [hW1_T]; have h := hSP 1; simp only [literalTerminalGapParams_def] at h ⊢
              have hαv2 : 1 ≤ S₂.α 1 * S₂.v 2 := hS₂.one_le_alpha_mul_vel 1
              exact ⟨by nlinarith [sq_nonneg (S₂.v 2 - 3 / 2), hS₂.alpha_pos 1], by linarith⟩)⟩
    have hlt_obj := ofVars_objective_lt_of_single_work_lt literalTerminalGapParams_isPhysical hS₂
      (u := fun k ↦ S₂.v k.succ) (α := S₂.α) (β := ![S₂.β 1, 0])
      (E_eq_minSegmentEnergy_of_isRelaxedOptimal literalTerminalGapParams_isPhysical.segLen_pos
        hopt₂ 1) (by rw [hW1_T]; simp only [literalTerminalGapParams_def]; linarith)
      (forall_fin2 (fun _ ↦ by rw [hW0_T]; simp [literalTerminalGapParams_def])
        fun h ↦ absurd rfl h)
    exact (hlt_obj.trans_le (hopt₂.2 T hT_feas)).false
  refine ⟨exists_isNonconvexOptimal_of_feasible literalTerminalGapParams_isPhysical
      ⟨_, literalTerminal_nonconvex_feasible⟩,
    exists_isRelaxedOptimal_of_feasible literalTerminalGapParams_isPhysical
      ⟨_, literalTerminal_nonconvex_feasible.isRelaxedFeasible_toRelaxedTraj⟩, fun S₂ hopt₂ ↦ ?_⟩
  have hβ2 : S₂.β 2 = 0 := hβ2_eq_zero S₂ hopt₂
  have hv2_pos : 0 < S₂.v 2 := (isRelaxedFeasible_iff _ _ |>.mp hopt₂.1).2.2.1 1
  refine ⟨hβ2, hβ2 ▸ sq_pos_of_pos hv2_pos, fun S₁ hS₁ ↦
    lt_of_le_of_ne (relaxedOptimal_objective_le_nonconvex hopt₂ hS₁) fun heq ↦ ?_⟩
  have h0 := hβ2_eq_zero S₁.toRelaxedTraj (isRelaxedOptimal_iff _ _ |>.mpr
    ⟨hS₁.isRelaxedFeasible_toRelaxedTraj, fun T hT ↦ by
      rw [NonconvexTraj.toRelaxedTraj_objective, ← heq]; exact hopt₂.2 T hT⟩)
  rw [NonconvexTraj.toRelaxedTraj_beta] at h0
  have hv2_S₁ : 0 < S₁.v 2 := ((isNonconvexFeasible_iff _ _ |>.mp hS₁).2.1 1).1
  linarith [sq_pos_of_pos hv2_S₁]

/-! ### 2. Counterexample B: Interior Regenerative-to-Traction Transition Gap -/

/-- Three-segment physical EETC route with flat start, steep downhill regenerative braking on
segment `1` (`0`-indexed, `brakeEff = 1 / 4`), steep uphill traction on segment `2`
(`tractEff = 1`), and generous force/power limits (`1000`) ensuring strict force and power slack
on every segment of every full-horizon relaxed feasible trajectory. -/
noncomputable def part2CounterParams : TrainParams 3 :=
  ⟨1, 10, 4, 10, ![0, -10, 10], 1, 1, 1, 1000, 1000, 1000, 1, 1 / 4, ![2, 2, 2]⟩

/-- Definitional equation for `Papers.arxiv_2202_06303.part2CounterParams`. -/
theorem part2CounterParams_def :
    part2CounterParams =
      ⟨1, 10, 4, 10, ![0, -10, 10], 1, 1, 1, 1000, 1000, 1000, 1, 1 / 4, ![2, 2, 2]⟩ := by rfl

/-- `part2CounterParams` satisfies all physical positivity and efficiency conditions. -/
theorem part2CounterParams_isPhysical : part2CounterParams.IsPhysical := by
  rw [part2CounterParams_def, TrainParams.isPhysical_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    forall_fin3 (by norm_num) (by norm_num) (by norm_num)⟩ <;> norm_num

/-- `part2CounterParams` satisfies the flat-start condition `M g ΔH_1 = 0`. -/
theorem part2CounterParams_flatStart :
    part2CounterParams.mass * part2CounterParams.gravity *
      part2CounterParams.altDiff 0 = 0 := by
  rw [part2CounterParams_def]; norm_num

private theorem part2Counter_nonconvex_feasible :
    IsNonconvexFeasible part2CounterParams
      (NonconvexTraj.ofSpeeds part2CounterParams ![1 / 4, 1, 1 / 5]) := by
  rw [isNonconvexFeasible_ofSpeeds_iff part2CounterParams_isPhysical.segLen_pos]
  have hc1 : Fin.cases (motive := fun _ ↦ ℝ) 0 (![1 / 4, 1, 1 / 5] : Fin 3 → ℝ)
      (1 : Fin 3).castSucc = 1 / 4 := rfl
  have hc2 : Fin.cases (motive := fun _ ↦ ℝ) 0 (![1 / 4, 1, 1 / 5] : Fin 3 → ℝ)
      (2 : Fin 3).castSucc = 1 := rfl
  refine ⟨forall_fin3 (by norm_num [part2CounterParams_def])
      (by norm_num [part2CounterParams_def]) (by norm_num [part2CounterParams_def]),
    by simp only [Fin.sum_univ_three, part2CounterParams_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num,
    forall_fin3 (by norm_num [part2CounterParams_def, TrainParams.segmentWork_def,
      TrainParams.davisDrag_def])
      (by rw [hc1]; norm_num [part2CounterParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])
      (by rw [hc2]; norm_num [part2CounterParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def]),
    forall_fin3 (by norm_num [part2CounterParams_def, TrainParams.segmentWork_def,
      TrainParams.davisDrag_def])
      (by rw [hc1]; norm_num [part2CounterParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])
      (by rw [hc2]; norm_num [part2CounterParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])⟩

private theorem part2Counter_forces_eq {S : RelaxedTraj 3}
    (hS : IsRelaxedFeasible part2CounterParams S) :
    S.F 0 = 3 * S.β 1 + S.v 1 + 1 ∧ S.F 1 = 3 * S.β 2 - 2 * S.β 1 + S.v 2 - 399 ∧
      S.F 2 = 3 * S.β 3 - 2 * S.β 2 + S.v 3 + 401 := by
  rw [isRelaxedFeasible_iff] at hS
  rcases hS with ⟨_, hβ0, _, _, _, _, _, _, hfd, hwork, _, _, _⟩
  have hw0 := hwork 0; have hfd0 := hfd 0; have hw1 := hwork 1; have hfd1 := hfd 1
  have hw2 := hwork 2; have hfd2 := hfd 2
  rw [show (1 : Fin 3).castSucc = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl] at hw1
  rw [show (1 : Fin 3).succ = 2 from rfl] at hfd1
  rw [show (2 : Fin 3).castSucc = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl] at hw2
  rw [show (2 : Fin 3).succ = 3 from rfl] at hfd2
  simp only [part2CounterParams_def, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue,
    TrainParams.relaxedDavisDrag_def] at hw0 hfd0 hw1 hfd1 hw2 hfd2
  rw [show (![0, -10, 10] : Fin 3 → ℝ) 2 = 10 from rfl] at hw2
  exact ⟨by linarith [hβ0], by linarith, by linarith⟩

private theorem part2Counter_beta_le_four {S : RelaxedTraj 3}
    (hS : IsRelaxedFeasible part2CounterParams S) (k : Fin 3) : S.β k.succ ≤ 4 := by
  have h := (isRelaxedFeasible_iff _ _ |>.mp hS).2.2.2.2.2.2.1 k
  fin_cases k <;> (simp only [part2CounterParams_def] at h; norm_num at h; exact h)

/-- Every full-horizon relaxed feasible trajectory `S` for `part2CounterParams` satisfies strict
force-boundary slack and strict power-boundary slack on all three segments. -/
theorem part2Counter_strict_slack {S : RelaxedTraj 3}
    (hS : IsFullRelaxedFeasible part2CounterParams S) (k : Fin 3) :
    (-part2CounterParams.maxForce < S.F k ∧ S.F k < part2CounterParams.maxForce) ∧
      (-part2CounterParams.maxBrakePower * S.α k < S.F k ∧
        S.F k < part2CounterParams.maxTractPower * S.α k) := by
  have hv_le : ∀ i : Fin 3, S.v i.succ ≤ 2 := fun i ↦ by
    have h := hS.vel_le_speedLimit (fun j ↦ (part2CounterParams_isPhysical.speedLimit_pos j).le) i
    fin_cases i <;> simpa [part2CounterParams_def] using h
  have hvpos := (isRelaxedFeasible_iff _ _ |>.mp hS.1).2.2.1
  have hβnn := (isRelaxedFeasible_iff _ _ |>.mp hS.1).2.2.2.1
  have hα_ge : ∀ i : Fin 3, 1 / 2 ≤ S.α i := fun i ↦ by
    nlinarith [hS.1.one_le_alpha_mul_vel i, hv_le i, hS.1.alpha_pos i]
  obtain ⟨hF0, hF1, hF2⟩ := part2Counter_forces_eq hS.1
  have hv1 : 0 < S.v 1 := hvpos 0; have hv2 : 0 < S.v 2 := hvpos 1; have hv3 : 0 < S.v 3 := hvpos 2
  have hv1_le : S.v 1 ≤ 2 := hv_le 0; have hv2_le : S.v 2 ≤ 2 := hv_le 1
  have hv3_le : S.v 3 ≤ 2 := hv_le 2; have hβ1_nn : 0 ≤ S.β 1 := hβnn 0
  have hβ2_nn : 0 ≤ S.β 2 := hβnn 1; have hβ3_nn : 0 ≤ S.β 3 := hβnn 2
  have hβ1_le : S.β 1 ≤ 4 := part2Counter_beta_le_four hS.1 0
  have hβ2_le : S.β 2 ≤ 4 := part2Counter_beta_le_four hS.1 1
  have hβ3_le : S.β 3 ≤ 4 := part2Counter_beta_le_four hS.1 2
  have hα0 := hα_ge 0; have hα1 := hα_ge 1; have hα2 := hα_ge 2
  revert k; simp only [part2CounterParams_def]
  exact forall_fin3 ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem part2Counter_ofVars_spec {u α β : Fin 3 → ℝ}
    (hu : ∀ k : Fin 3, 0 < u k) (hα : ∀ k : Fin 3, 1 / u k ≤ α k)
    (hsq : ∀ k : Fin 3, u k ^ 2 ≤ β k) (hβ4 : ∀ k : Fin 3, β k ≤ 4)
    (htime : α 0 + α 1 + α 2 = 10) :
    IsFullRelaxedFeasible part2CounterParams (RelaxedTraj.ofVars part2CounterParams u α β) ∧
      (RelaxedTraj.ofVars part2CounterParams u α β).objective =
        (5 / 2) * β 0 - (5 / 4) * β 1 + 3 * β 2 + u 0 + (1 / 4) * u 1 + u 2 + 1209 / 4 := by
  have hu_le : ∀ k : Fin 3, u k ≤ 2 := fun k ↦
    le_of_sq_le_sq ((hsq k).trans (by norm_num [hβ4 k] : β k ≤ 2 ^ 2)) (by norm_num)
  have hβ_nn : ∀ k : Fin 3, 0 ≤ β k := fun k ↦ (sq_nonneg _).trans (hsq k)
  have hα_ge : ∀ k : Fin 3, 1 / 2 ≤ α k := fun k ↦ by
    nlinarith [(div_le_iff₀ (hu k)).mp (hα k), hu_le k,
      lt_of_lt_of_le (one_div_pos.mpr (hu k)) (hα k)]
  have hW0 : part2CounterParams.relaxedSegmentWork (u 0)
      (Fin.cases 0 β (0 : Fin 3).castSucc) (β 0) 0 = 3 * β 0 + u 0 + 1 := by
    simp only [part2CounterParams_def, TrainParams.relaxedSegmentWork_def,
      TrainParams.relaxedDavisDrag_def, Fin.castSucc_zero, Fin.cases_zero, Matrix.cons_val_zero]
    ring
  have hW1 : part2CounterParams.relaxedSegmentWork (u 1)
      (Fin.cases 0 β (1 : Fin 3).castSucc) (β 1) 1 = 3 * β 1 - 2 * β 0 + u 1 - 399 := by
    rw [show Fin.cases (motive := fun _ ↦ ℝ) 0 β (1 : Fin 3).castSucc = β 0 from rfl]
    simp only [part2CounterParams_def, TrainParams.relaxedSegmentWork_def,
      TrainParams.relaxedDavisDrag_def, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hW2 : part2CounterParams.relaxedSegmentWork (u 2)
      (Fin.cases 0 β (2 : Fin 3).castSucc) (β 2) 2 = 3 * β 2 - 2 * β 1 + u 2 + 401 := by
    rw [show Fin.cases (motive := fun _ ↦ ℝ) 0 β (2 : Fin 3).castSucc = β 1 from rfl,
      TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def,
      show part2CounterParams.altDiff 2 = 10 from rfl]; simp only [part2CounterParams_def]; ring
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  have hu0_le := hu_le 0; have hu1_le := hu_le 1; have hu2_le := hu_le 2
  have hβ0_nn := hβ_nn 0; have hβ1_nn := hβ_nn 1; have hβ2_nn := hβ_nn 2
  have hβ0_4 := hβ4 0; have hβ1_4 := hβ4 1; have hβ2_4 := hβ4 2
  have hα0 := hα_ge 0; have hα1 := hα_ge 1; have hα2 := hα_ge 2
  refine ⟨?_, ?_⟩
  · rw [isFullRelaxedFeasible_ofVars_iff part2CounterParams_isPhysical.segLen_pos]
    exact ⟨hu, hα, hsq, forall_fin3 (by simp only [part2CounterParams_def]; norm_num; exact hβ0_4)
      (by simp only [part2CounterParams_def]; norm_num; exact hβ1_4)
      (by simp only [part2CounterParams_def]; norm_num; exact hβ2_4),
      by simp only [Fin.sum_univ_three, part2CounterParams_def]; linarith,
      forall_fin3
        (by rw [hW0]; simp only [part2CounterParams_def]; exact ⟨by linarith, by linarith⟩)
        (by rw [hW1]; simp only [part2CounterParams_def]; exact ⟨by linarith, by linarith⟩)
        (by rw [hW2]; simp only [part2CounterParams_def]; exact ⟨by linarith, by linarith⟩),
      forall_fin3
        (by rw [hW0]; simp only [part2CounterParams_def]; exact ⟨by linarith, by linarith⟩)
        (by rw [hW1]; simp only [part2CounterParams_def]; exact ⟨by linarith, by linarith⟩)
        (by rw [hW2]; simp only [part2CounterParams_def]; exact ⟨by linarith, by linarith⟩)⟩
  · simp only [RelaxedTraj.objective_def, Fin.sum_univ_three, RelaxedTraj.ofVars_E, hW0, hW1, hW2]
    have hp := part2CounterParams_isPhysical
    rw [part2CounterParams.minSegmentEnergy_eq_div_of_nonneg hp.tractEff_pos hp.tractEff_le_one
          hp.brakeEff_le_one (by linarith),
        part2CounterParams.minSegmentEnergy_eq_mul_of_nonpos hp.tractEff_pos hp.tractEff_le_one
          hp.brakeEff_le_one (by linarith),
        part2CounterParams.minSegmentEnergy_eq_div_of_nonneg hp.tractEff_pos hp.tractEff_le_one
          hp.brakeEff_le_one (by linarith)]
    simp only [part2CounterParams_def]; ring

private theorem part2Counter_inv_step_bound {a : ℝ} (ha : 19 / 4 ≤ a) :
    0 < 1 / (a - 1 / 2) ∧ (1 / (a - 1 / 2)) ^ 2 ≤ 4 ∧
      (5 / 2) * ((1 / (a - 1 / 2)) ^ 2 - (1 / a) ^ 2) + (1 / (a - 1 / 2) - 1 / a) < 1 / 4 ∧
      3 * ((1 / (a - 1 / 2)) ^ 2 - (1 / a) ^ 2) + (1 / (a - 1 / 2) - 1 / a) < 1 / 4 := by
  have ha_pos : 0 < a := by linarith
  have ha'_pos : 0 < a - 1 / 2 := by linarith
  have hv_le : 1 / a ≤ 1 / 4 := (div_le_div_iff₀ ha_pos (by norm_num)).mpr (by linarith)
  have hv'_le : 1 / (a - 1 / 2) ≤ 1 / 4 :=
    (div_le_div_iff₀ ha'_pos (by norm_num)).mpr (by linarith)
  have hv'_nn : 0 ≤ 1 / (a - 1 / 2) := div_nonneg (by norm_num) ha'_pos.le
  have hv_nn : 0 ≤ 1 / a := div_nonneg (by norm_num) ha_pos.le
  have hmul : (1 / (a - 1 / 2) - 1 / a) * ((a - 1 / 2) * a) = 1 / 2 := by
    calc (1 / (a - 1 / 2) - 1 / a) * ((a - 1 / 2) * a)
      _ = (1 / (a - 1 / 2) * (a - 1 / 2)) * a - (1 / a * a) * (a - 1 / 2) := by ring
      _ = 1 * a - 1 * (a - 1 / 2) := by
          rw [one_div_mul_cancel ha'_pos.ne', one_div_mul_cancel ha_pos.ne']
      _ = 1 / 2 := by ring
  have hdiff_eq : 1 / (a - 1 / 2) - 1 / a = (1 / 2) / ((a - 1 / 2) * a) :=
    (eq_div_iff (mul_ne_zero ha'_pos.ne' ha_pos.ne')).mpr hmul
  have hdiff_nn : 0 ≤ 1 / (a - 1 / 2) - 1 / a :=
    hdiff_eq ▸ div_nonneg (by norm_num) (mul_pos ha'_pos ha_pos).le
  have hdiff_le : 1 / (a - 1 / 2) - 1 / a ≤ 1 / 32 := by
    rw [hdiff_eq, div_le_div_iff₀ (mul_pos ha'_pos ha_pos) (by norm_num)]; nlinarith
  have hfac : (1 / (a - 1 / 2)) ^ 2 - (1 / a) ^ 2 =
      (1 / (a - 1 / 2) - 1 / a) * (1 / (a - 1 / 2) + 1 / a) := by ring
  exact ⟨div_pos (by norm_num) ha'_pos, by nlinarith, by nlinarith, by nlinarith⟩

/-- Counterexample to unconditional interior quadratic exactness on `part2CounterParams`:
both formulations attain global optima; every full-horizon relaxed feasible trajectory has strict
force and power slack on all segments; and every full-horizon relaxed optimum `S₂` satisfies the
closed-form energy objective identity, attains `S₂.β 2 = 4`, strictly satisfies
`S₂.v 2 ^ 2 < S₂.β 2` (violating `β_2 = v_2^2`) at transition `i = 1`, and strictly undercuts
every nonconvex feasible trajectory. -/
theorem part2RegenTransitionCounterexample :
    (∃ S₁ : NonconvexTraj 3, IsNonconvexOptimal part2CounterParams S₁) ∧
      (∃ S₂ : RelaxedTraj 3, IsFullRelaxedOptimal part2CounterParams S₂) ∧
      (∀ S : RelaxedTraj 3, IsFullRelaxedFeasible part2CounterParams S → ∀ k : Fin 3,
        (-part2CounterParams.maxForce < S.F k ∧ S.F k < part2CounterParams.maxForce) ∧
          (-part2CounterParams.maxBrakePower * S.α k < S.F k ∧
            S.F k < part2CounterParams.maxTractPower * S.α k)) ∧
      (∀ S₂ : RelaxedTraj 3, IsFullRelaxedOptimal part2CounterParams S₂ →
        S₂.objective = (5 / 2) * S₂.β 1 - (5 / 4) * S₂.β 2 + 3 * S₂.β 3 +
            S₂.v 1 + (1 / 4) * S₂.v 2 + S₂.v 3 + 1209 / 4 ∧
          S₂.β 2 = 4 ∧ S₂.v 2 ^ 2 < S₂.β 2 ∧
          ∀ S₁ : NonconvexTraj 3, IsNonconvexFeasible part2CounterParams S₁ →
            S₂.objective < S₁.objective) := by
  have hobj_formula : ∀ S₂ : RelaxedTraj 3, IsFullRelaxedOptimal part2CounterParams S₂ →
      S₂.objective = (5 / 2) * S₂.β 1 - (5 / 4) * S₂.β 2 + 3 * S₂.β 3 +
        S₂.v 1 + (1 / 4) * S₂.v 2 + S₂.v 3 + 1209 / 4 := fun S₂ hopt₂ ↦ by
    have hS_copy := hopt₂.1.1; rw [isRelaxedFeasible_iff] at hS_copy
    rcases hS_copy with ⟨_, _, hvpos, _, hSα, _, _, hStime, _, _, _, _, _⟩
    obtain ⟨hT₀_feas, hT₀_obj⟩ := part2Counter_ofVars_spec
      hvpos hSα hopt₂.1.2 (part2Counter_beta_le_four hopt₂.1.1)
      (by simpa [Fin.sum_univ_three, part2CounterParams_def] using hStime)
    exact (le_antisymm (hopt₂.2 _ hT₀_feas) (ofVars_objective_le hopt₂.1.1)).trans hT₀_obj
  have hβ2_eq_four : ∀ S₂ : RelaxedTraj 3,
      IsFullRelaxedOptimal part2CounterParams S₂ → S₂.β 2 = 4 := fun S₂ hopt₂ ↦ by
    have hS_copy := hopt₂.1.1; rw [isRelaxedFeasible_iff] at hS_copy
    rcases hS_copy with ⟨_, _, hvpos, _, hSα, _, _, hStime, _, _, _, _, _⟩
    have hβ_le := part2Counter_beta_le_four hopt₂.1.1; by_contra hne
    have hβ2_lt : S₂.β 2 < 4 := lt_of_le_of_ne (hβ_le 1) hne
    obtain ⟨hT_feas, hT_obj⟩ := part2Counter_ofVars_spec
      (u := fun k ↦ S₂.v k.succ) (α := S₂.α) (β := ![S₂.β 1, 4, S₂.β 3]) hvpos hSα
      (forall_fin3 (hopt₂.1.2 0) ((hopt₂.1.2 1).trans hβ2_lt.le) (hopt₂.1.2 2))
      (forall_fin3 (hβ_le 0) (by norm_num) (hβ_le 2))
      (by simpa [Fin.sum_univ_three, part2CounterParams_def] using hStime)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hT_obj
    rw [show (![S₂.β 1, 4, S₂.β 3] : Fin 3 → ℝ) 2 = S₂.β 3 from rfl,
      show S₂.v (0 : Fin 3).succ = S₂.v 1 from rfl, show S₂.v (1 : Fin 3).succ = S₂.v 2 from rfl,
      show S₂.v (2 : Fin 3).succ = S₂.v 3 from rfl] at hT_obj
    linarith [hobj_formula S₂ hopt₂, hopt₂.2 _ hT_feas]
  have hv2_sq_lt : ∀ S₂ : RelaxedTraj 3,
      IsFullRelaxedOptimal part2CounterParams S₂ → S₂.v 2 ^ 2 < S₂.β 2 := fun S₂ hopt₂ ↦ by
    have hβ2 : S₂.β 2 = 4 := hβ2_eq_four S₂ hopt₂
    have hS_copy := hopt₂.1.1; rw [isRelaxedFeasible_iff] at hS_copy
    rcases hS_copy with ⟨_, _, hvpos, _, hSα, _, _, hStime, _, _, _, _, _⟩
    have hβ_le := part2Counter_beta_le_four hopt₂.1.1
    have htime' : S₂.α 0 + S₂.α 1 + S₂.α 2 = 10 := by
      simpa [Fin.sum_univ_three, part2CounterParams_def] using hStime
    have hα_eq := alpha_eq_inv_vel_of_brakePower_slack_full part2CounterParams_isPhysical hopt₂
      (fun _ ↦ part2CounterParams_flatStart) (fun i _ ↦ (part2Counter_strict_slack hopt₂.1 i).2.1)
    by_contra hnot_lt
    have hv2_sq_eq : S₂.v 2 ^ 2 = 4 := le_antisymm (hβ2 ▸ hopt₂.1.2 1) (hβ2 ▸ not_lt.mp hnot_lt)
    have hv2_pos : 0 < S₂.v 2 := hvpos 1; have hv2_eq : S₂.v 2 = 2 := by nlinarith
    have hα1_eq : S₂.α 1 = 1 / 2 := by rw [hα_eq 1]; change 1 / S₂.v 2 = 1 / 2; rw [hv2_eq]
    have hS₂_obj := hobj_formula S₂ hopt₂; rw [hβ2, hv2_eq] at hS₂_obj
    by_cases hα0_ge : 19 / 4 ≤ S₂.α 0
    · obtain ⟨hv1'_pos, hv1'_sq4, hstep0, _⟩ := part2Counter_inv_step_bound hα0_ge
      have hv1_eq : S₂.v 1 = 1 / S₂.α 0 := by
        rw [hα_eq 0]; change S₂.v 1 = 1 / (1 / S₂.v 1); rw [one_div_one_div]
      obtain ⟨hT_feas, hT_obj⟩ := part2Counter_ofVars_spec
        (u := ![1 / (S₂.α 0 - 1 / 2), 1, S₂.v 3]) (α := ![S₂.α 0 - 1 / 2, 1, S₂.α 2])
        (β := ![(1 / (S₂.α 0 - 1 / 2)) ^ 2, 4, S₂.β 3])
        (forall_fin3 hv1'_pos (by norm_num) (hvpos 2)) (forall_fin3 (by simp) (by norm_num) (hSα 2))
        (forall_fin3 le_rfl (by norm_num) (hopt₂.1.2 2))
        (forall_fin3 hv1'_sq4 (by norm_num) (hβ_le 2))
        (by rw [show (![S₂.α 0 - 1 / 2, 1, S₂.α 2] : Fin 3 → ℝ) 2 = S₂.α 2 from rfl]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hT_obj
      rw [show (![(1 / (S₂.α 0 - 1 / 2)) ^ 2, 4, S₂.β 3] : Fin 3 → ℝ) 2 = S₂.β 3 from rfl,
        show (![1 / (S₂.α 0 - 1 / 2), 1, S₂.v 3] : Fin 3 → ℝ) 2 = S₂.v 3 from rfl] at hT_obj
      have hsq0 : (1 / S₂.α 0) ^ 2 ≤ S₂.β 1 := hv1_eq ▸ hopt₂.1.2 0
      rw [hv1_eq] at hS₂_obj; linarith [hopt₂.2 _ hT_feas]
    · obtain ⟨hv3'_pos, hv3'_sq4, _, hstep2⟩ := part2Counter_inv_step_bound
        (show 19 / 4 ≤ S₂.α 2 by linarith)
      have hv3_eq : S₂.v 3 = 1 / S₂.α 2 := by
        rw [hα_eq 2]; change S₂.v 3 = 1 / (1 / S₂.v 3); rw [one_div_one_div]
      let v3' : ℝ := 1 / (S₂.α 2 - 1 / 2)
      obtain ⟨hT_feas, hT_obj⟩ := part2Counter_ofVars_spec
        (u := ![S₂.v 1, 1, v3']) (α := ![S₂.α 0, 1, S₂.α 2 - 1 / 2]) (β := ![S₂.β 1, 4, v3' ^ 2])
        (forall_fin3 (hvpos 0) (by norm_num) hv3'_pos)
        (forall_fin3 (hSα 0) (by norm_num) (by
          rw [show (![S₂.v 1, 1, v3'] : Fin 3 → ℝ) 2 = v3' from rfl,
            show (![S₂.α 0, 1, S₂.α 2 - 1 / 2] : Fin 3 → ℝ) 2 = S₂.α 2 - 1 / 2 from rfl]
          simp [v3']))
        (forall_fin3 (hopt₂.1.2 0) (by norm_num) le_rfl)
        (forall_fin3 (hβ_le 0) (by norm_num) hv3'_sq4)
        (by rw [show (![S₂.α 0, 1, S₂.α 2 - 1 / 2] : Fin 3 → ℝ) 2 = S₂.α 2 - 1 / 2 from rfl]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hT_obj
      rw [show (![S₂.β 1, 4, v3' ^ 2] : Fin 3 → ℝ) 2 = v3' ^ 2 from rfl,
        show (![S₂.v 1, 1, v3'] : Fin 3 → ℝ) 2 = v3' from rfl] at hT_obj
      have hsq2 : (1 / S₂.α 2) ^ 2 ≤ S₂.β 3 := hv3_eq ▸ hopt₂.1.2 2
      have hle := hopt₂.2 _ hT_feas; dsimp [v3'] at hT_obj hle; rw [hv3_eq] at hS₂_obj; linarith
  refine ⟨exists_isNonconvexOptimal_of_feasible part2CounterParams_isPhysical
      ⟨_, part2Counter_nonconvex_feasible⟩,
    exists_isFullRelaxedOptimal_of_feasible part2CounterParams_isPhysical
      ⟨_, part2Counter_nonconvex_feasible.isFullRelaxedFeasible_toRelaxedTraj⟩,
    fun _ hS k ↦ part2Counter_strict_slack hS k, fun S₂ hopt₂ ↦
    ⟨hobj_formula S₂ hopt₂, hβ2_eq_four S₂ hopt₂, hv2_sq_lt S₂ hopt₂, fun S₁ hS₁ ↦
      lt_of_le_of_ne (fullRelaxedOptimal_objective_le_nonconvex hopt₂ hS₁) fun heq ↦ ?_⟩⟩
  have hlt := hv2_sq_lt S₁.toRelaxedTraj (isFullRelaxedOptimal_iff _ _ |>.mpr
    ⟨hS₁.isFullRelaxedFeasible_toRelaxedTraj, fun T hT ↦ by
      rw [NonconvexTraj.toRelaxedTraj_objective, ← heq]; exact hopt₂.2 T hT⟩)
  rw [NonconvexTraj.toRelaxedTraj_v, NonconvexTraj.toRelaxedTraj_beta] at hlt
  exact lt_irrefl _ hlt

/-! ### 3. Explicit Disproofs of Unconditional Literal Statements -/

/-- Direct refutation of the literal Theorem 1 claim (`arXiv:2202.06303v1`, Theorem 1,
lines 309–312) under `IsRelaxedOptimal` (`v_i^2 ≤ β_i` for `i = 1, ..., N - 1`): even under
physical parameters and flat start (`M g ΔH_1 = 0`), a literal relaxed optimum need not attain
`β_N = v_N^2` nor project to a nonconvex optimum, and a nonconvex optimum need not lift to a
literal relaxed optimum. -/
theorem not_theorem1_literal :
    ¬ (∀ (N : ℕ) (hN : 0 < N) (P : TrainParams N),
        P.IsPhysical →
        P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0 →
        (∀ S₂ : RelaxedTraj N, IsRelaxedOptimal P S₂ →
          (∀ i : Fin N, S₂.α i = 1 / S₂.v i.succ) ∧
          (∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2) ∧
          IsNonconvexOptimal P S₂.toNonconvexTraj) ∧
        (∀ S₁ : NonconvexTraj N, IsNonconvexOptimal P S₁ →
          IsRelaxedOptimal P S₁.toRelaxedTraj)) := by
  intro h
  obtain ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, hgap⟩ := literalTerminalGapCounterexample
  have hspec := h 2 (by decide) literalTerminalGapParams literalTerminalGapParams_isPhysical
    literalTerminalGapParams_flatStart
  have hβ : S₂.β 2 = S₂.v 2 ^ 2 := (hspec.1 S₂ hS₂).2.1 1
  have hlt := (hgap S₂ hS₂).2.1
  rw [hβ] at hlt
  exact lt_irrefl _ hlt

/-- Direct refutation of unconditional exactness even after extending `v_i^2 ≤ β_i` to all
`i = 1, ..., N` (`IsFullRelaxedOptimal`): under `P.IsPhysical`, flat start, and strict force and
power slack on every segment, exactness still fails in general (`part2CounterParams`). -/
theorem not_theorem1_fullHorizon_unconditional :
    ¬ (∀ (N : ℕ) (hN : 0 < N) (P : TrainParams N),
        P.IsPhysical →
        P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0 →
        (∀ S : RelaxedTraj N, IsFullRelaxedFeasible P S → ∀ k : Fin N,
          (-P.maxForce < S.F k ∧ S.F k < P.maxForce) ∧
          (-P.maxBrakePower * S.α k < S.F k ∧ S.F k < P.maxTractPower * S.α k)) →
        ∀ S₂ : RelaxedTraj N, IsFullRelaxedOptimal P S₂ →
          (∀ i : Fin N, S₂.α i = 1 / S₂.v i.succ) ∧
          (∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2)) := by
  intro h
  obtain ⟨_, ⟨S₂, hS₂⟩, hslack, hgap⟩ := part2RegenTransitionCounterexample
  have hβ : S₂.β 2 = S₂.v 2 ^ 2 := (h 3 (by decide) part2CounterParams part2CounterParams_isPhysical
    part2CounterParams_flatStart hslack S₂ hS₂).2 1
  have hlt := (hgap S₂ hS₂).2.2.1
  rw [hβ] at hlt
  exact lt_irrefl _ hlt

/-- Inconsistency of Assumption 2 (`v_N^2 < β_N`, `arXiv:2202.06303v1`, line 335) with
full-horizon optimality under physical parameters, flat start, and terminal braking-power slack:
because `β_N = v_N^2` holds at every such optimum (`beta_last_eq_sq_of_brakePower_slack`), the
strict inequality `v_N^2 < β_N` is impossible. -/
theorem not_assumption2_at_fullRelaxedOptimal {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hPlo : 1 < N → -P.maxBrakePower * S.α ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ <
      S.F ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) :
    ¬ (S.v (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ ^ 2 <
      S.β (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ) := by
  rw [beta_last_eq_sq_of_brakePower_slack hN hP hopt hH0 hPlo]
  exact lt_irrefl _

end Papers.arxiv_2202_06303
