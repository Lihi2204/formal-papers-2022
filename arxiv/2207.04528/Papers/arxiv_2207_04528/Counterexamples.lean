module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir and Mads Almassalkhi,
   "Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks",
   arXiv:2207.04528 (v1, 2022-07-10), https://arxiv.org/abs/2207.04528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04528.MarketMechanism

/-!
# Shortcomings of LinDist/SOCP and Source Discrepancy Counterexamples

Formalization of:
1. Section II-B1 (*Shortcomings of LinDist*, Figure 3, `bare_conf.tex:641–652`) and Section II-B2
   (*Shortcomings of convex relaxations*, Figure 4, `bare_conf.tex:654–677`) on a concrete
   two-node radial feeder (`twoNodeFeeder`), proving strictly that *LinDist* overestimates the
   admissible active-power injection lower limit relative to exact *DistFlow*
   (`linDist_overestimates_lower_injection_limit`) and that the SOCP relaxation admits strictly
   infeasible active-power injections that have no limit-respecting exact *DistFlow* solution
   (`socp_overestimates_hosting_capacity`).
2. Concrete compiling counterexamples on genuine carriers for the three compiled-TeX discrepancies
   documented in `README.md` (`## Formalization Notes`):
   - `erratum_l_upper_counterexample` (`bare_conf.tex:745–747`): `(eq:l_upper)` fails to bound
     `(eq:l_upper_1)` and exact `l(P, Q, v)` at a valid positive-voltage operating box where
     `Jᵀ δ < 0`.
   - `erratum_p2_negative_cross_subsidy` (`bare_conf.tex:801–813, 949–961`): on `twoNodeFeeder`
     with non-degenerate voltage limits `[9/10, 11/10]`, omitting `0 ≤ p_{m,i}` in `(P2)` lets
     `alloc = ![2, -2]` cancel net nodal injection while achieving objective `20 > 10` strictly
     exceeding every nonnegative `(P2)`-feasible objective (`≤ 10`).
   - `erratum_p1_unexpanded_voltage_counterexample` (`bare_conf.tex:778, 942`): on `twoNodeFeeder`
     with non-degenerate voltage limits `[9/10, 11/10]`, interpreting `(eq:P1_V)` literally with an
     unconstrained voltage vector `v ∈ [9/10, 11/10]` accepts zero slack `s = 0` at `pBid = 1`
     even though `ciaUpperV = 6/5 > 11/10` and both repaired `IsP1Feasible` and exact
     `IsNLPFeasible` are infeasible at `s = 0`.
3. Sharpness counterexample `branchCurrentFn_exceeds_soundUpper_of_lt_v0` showing that the
   overvoltage guard `v⁰ ≤ v` in `branchCurrentFn_le_soundUpper_of_v0_le` and
   `branchCurrent_in_interval` cannot be dropped.

## Main declarations

- `Papers.arxiv_2207_04528.twoNodeFeeder`: Concrete 2-node radial feeder (`N = 1`, `v0 = 1`,
  `r = 1/10`, `x = 1/10`), together with public evaluation lemmas `twoNodeFeeder_ciaUpperV_zero`,
  `twoNodeFeeder_ciaLowerV_zero`, `flatNominalPoint`, `twoNodeFeeder_ciaLowerCurrentRHS_zero`, and
  `twoNodeFeeder_ciaSound_const_zero`.
- `Papers.arxiv_2207_04528.linDist_overestimates_lower_injection_limit`: Exact proof of
  *LinDist* lower-injection overestimation on `twoNodeFeeder`.
- `Papers.arxiv_2207_04528.socp_overestimates_hosting_capacity`: Exact proof of SOCP
  hosting-capacity overestimation on `twoNodeFeeder`.
- `Papers.arxiv_2207_04528.erratum_l_upper_counterexample`,
  `Papers.arxiv_2207_04528.erratum_p2_negative_cross_subsidy`,
  `Papers.arxiv_2207_04528.erratum_p1_unexpanded_voltage_counterexample`: Compiling
  counterexamples for the three source discrepancies documented in `README.md`.
- `Papers.arxiv_2207_04528.branchCurrentFn_exceeds_soundUpper_of_lt_v0`: Sharpness witness for the
  overvoltage guard `v⁰ ≤ v`.

## Formalization notes

All three counterexample theorems in this module correspond directly to the three items in
`README.md` (`## Formalization Notes`, `arXiv:2207.04528v1`).
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

/-! ### Two-Node Radial Feeder and CIA Evaluation Helpers -/

/-- Two-node radial feeder (substation `0` connected to single load node `1`, indexed by
`0 : Fin 1`), with `v₀ = 1`, resistance `r = 1/10`, and reactance `x = 1/10`. -/
noncomputable def twoNodeFeeder : RadialNetwork 1 where
  parent _ := none
  parent_lt _ _ h := by cases h
  v0 := 1
  v0_pos := by norm_num
  r _ := (1 : ℝ) / 10
  x _ := (1 : ℝ) / 10
  r_nonneg _ := by norm_num

@[simp]
theorem twoNodeFeeder_parent (j : Fin 1) : twoNodeFeeder.parent j = none := by rfl

@[simp]
theorem twoNodeFeeder_v0 : twoNodeFeeder.v0 = 1 := by rfl

@[simp]
theorem twoNodeFeeder_r (j : Fin 1) : twoNodeFeeder.r j = (1 : ℝ) / 10 := by rfl

@[simp]
theorem twoNodeFeeder_x (j : Fin 1) : twoNodeFeeder.x j = (1 : ℝ) / 10 := by rfl

/-- Flat-voltage zero-flow nominal branch point `(P⁰ = 0, Q⁰ = 0, v⁰ = 1)`. -/
noncomputable def flatNominalPoint : NominalBranchPoint := ⟨0, 0, 1, by norm_num⟩

theorem flatNominalPoint_def : flatNominalPoint = ⟨0, 0, 1, by norm_num⟩ := by rfl

@[simp]
theorem flatNominalPoint_P0 : flatNominalPoint.P0 = 0 := by rfl

@[simp]
theorem flatNominalPoint_Q0 : flatNominalPoint.Q0 = 0 := by rfl

@[simp]
theorem flatNominalPoint_v0 : flatNominalPoint.v0 = 1 := by rfl

private theorem twoNodeFeeder_children_empty : twoNodeFeeder.children 0 = ∅ := by
  ext h
  simp [RadialNetwork.mem_children]

private theorem twoNodeFeeder_impedanceNormSq :
    twoNodeFeeder.impedanceNormSq 0 = (1 : ℝ) / 50 := by
  rw [RadialNetwork.impedanceNormSq_def]
  simp only [twoNodeFeeder_r, twoNodeFeeder_x]
  norm_num

private theorem twoNodeFeeder_adjMatrix : twoNodeFeeder.adjMatrix = 0 := by
  ext j h; fin_cases j; fin_cases h; simp [RadialNetwork.adjMatrix_apply]

private theorem twoNodeFeeder_matrixC : twoNodeFeeder.matrixC = 1 := by
  have hmul := twoNodeFeeder.one_sub_adjMatrix_mul_matrixC
  simpa [twoNodeFeeder_adjMatrix] using hmul

private theorem twoNodeFeeder_matrixDR : twoNodeFeeder.matrixDR = 0 := by
  rw [RadialNetwork.matrixDR_def, twoNodeFeeder_adjMatrix, Matrix.mul_zero, Matrix.zero_mul]

private theorem twoNodeFeeder_matrixDX : twoNodeFeeder.matrixDX = 0 := by
  rw [RadialNetwork.matrixDX_def, twoNodeFeeder_adjMatrix, Matrix.mul_zero, Matrix.zero_mul]

private theorem twoNodeFeeder_matrixH_apply : twoNodeFeeder.matrixH 0 0 = (1 : ℝ) / 50 := by
  rw [RadialNetwork.matrixH_def, twoNodeFeeder_matrixC, Matrix.transpose_one, Matrix.one_mul,
    twoNodeFeeder_matrixDR, twoNodeFeeder_matrixDX, RadialNetwork.matrixZ2_def]
  simp only [Matrix.mul_zero, add_zero, smul_zero, zero_add,
    Matrix.diagonal_apply_eq, twoNodeFeeder_impedanceNormSq]

private theorem twoNodeFeeder_matrixMp_apply : twoNodeFeeder.matrixMp 0 0 = (1 : ℝ) / 5 := by
  rw [RadialNetwork.matrixMp_def, twoNodeFeeder_matrixC, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, RadialNetwork.matrixR_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, twoNodeFeeder_r]
  norm_num

private theorem twoNodeFeeder_ciaUpperP_zero (p lLb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaUpperP p lLb 0 = p 0 := by
  rw [RadialNetwork.ciaUpperP_def, twoNodeFeeder_matrixC, twoNodeFeeder_matrixDR,
    Matrix.one_mulVec, Matrix.zero_mulVec, sub_zero]

private theorem twoNodeFeeder_ciaLowerP_zero (p lUb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaLowerP p lUb 0 = p 0 := by
  rw [RadialNetwork.ciaLowerP_def, twoNodeFeeder_matrixC, twoNodeFeeder_matrixDR,
    Matrix.one_mulVec, Matrix.zero_mulVec, sub_zero]

private theorem twoNodeFeeder_ciaUpperQ_zero (lLb lUb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaUpperQ 0 lLb lUb 0 = 0 := by
  rw [RadialNetwork.ciaUpperQ_def, Matrix.mulVec_zero, twoNodeFeeder_matrixDX]
  simp [Matrix.mulVec, dotProduct]

private theorem twoNodeFeeder_ciaLowerQ_zero (lLb lUb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaLowerQ 0 lLb lUb 0 = 0 := by
  rw [RadialNetwork.ciaLowerQ_def, Matrix.mulVec_zero, twoNodeFeeder_matrixDX]
  simp [Matrix.mulVec, dotProduct]

/-- Closed-form CIA upper squared voltage bound `V⁺` at node `0` on `twoNodeFeeder` for `q = 0`. -/
theorem twoNodeFeeder_ciaUpperV_zero (p lLb lUb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaUpperV p 0 lLb lUb 0 =
      1 + ((1 : ℝ) / 5) * p 0 - ((1 : ℝ) / 50) * lLb 0 := by
  rw [RadialNetwork.ciaUpperV_def, Matrix.mulVec_zero]
  simp only [Pi.sub_apply, Pi.add_apply, add_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, posPartMatrix_apply, negPartMatrix_apply, twoNodeFeeder_matrixMp_apply,
    twoNodeFeeder_matrixH_apply, twoNodeFeeder_v0]
  norm_num

/-- Closed-form CIA lower squared voltage bound `V⁻` at node `0` on `twoNodeFeeder` for `q = 0`. -/
theorem twoNodeFeeder_ciaLowerV_zero (p lLb lUb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaLowerV p 0 lLb lUb 0 =
      1 + ((1 : ℝ) / 5) * p 0 - ((1 : ℝ) / 50) * lUb 0 := by
  rw [RadialNetwork.ciaLowerV_def, Matrix.mulVec_zero]
  simp only [Pi.sub_apply, Pi.add_apply, add_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, posPartMatrix_apply, negPartMatrix_apply, twoNodeFeeder_matrixMp_apply,
    twoNodeFeeder_matrixH_apply, twoNodeFeeder_v0]
  norm_num

private theorem flatNominalPoint_jacobian : flatNominalPoint.jacobian = 0 := by
  ext k; fin_cases k <;> simp

private theorem flatNominalPoint_l0 : flatNominalPoint.l0 = 0 := by
  rw [NominalBranchPoint.l0_def]; simp

/-- At the flat nominal point `(0, 0, 1)`, the CIA lower current RHS vanishes on `twoNodeFeeder`. -/
theorem twoNodeFeeder_ciaLowerCurrentRHS_zero (p q lLb lUb : Fin 1 → ℝ) :
    twoNodeFeeder.ciaLowerCurrentRHS (fun _ ↦ flatNominalPoint) p q lLb lUb 0 = 0 := by
  rw [RadialNetwork.ciaLowerCurrentRHS_def, flatNominalPoint_l0, flatNominalPoint_jacobian]
  have hpos : posPartVec (0 : Fin 3 → ℝ) = 0 := by ext k; simp
  have hneg : negPartVec (0 : Fin 3 → ℝ) = 0 := by ext k; simp
  rw [hpos, hneg]
  simp

/-- Constant active injection `c` with `q = 0`, `lLb = 0`, and `2 c² ≤ lUbVal` is
`IsCIASoundFeasible` on `twoNodeFeeder` around `flatNominalPoint`. -/
theorem twoNodeFeeder_ciaSound_const_zero {c lUbVal : ℝ}
    (hc : 2 * c ^ 2 ≤ lUbVal) (hlUb0 : 0 ≤ lUbVal) :
    twoNodeFeeder.IsCIASoundFeasible (fun _ ↦ flatNominalPoint)
      (fun _ ↦ c) 0 0 (fun _ ↦ lUbVal) := by
  rw [RadialNetwork.isCIASoundFeasible_iff]
  intro j; fin_cases j
  refine ⟨?_, (twoNodeFeeder_ciaLowerCurrentRHS_zero _ 0 0 _).symm⟩
  rw [RadialNetwork.ciaSoundUpperCurrentRHS_def, flatNominalPoint_l0, flatNominalPoint_jacobian]
  have hpos : posPartVec (0 : Fin 3 → ℝ) = 0 := by ext k; simp
  have hneg : negPartVec (0 : Fin 3 → ℝ) = 0 := by ext k; simp
  rw [hpos, hneg]
  simp only [zero_dotProduct, add_zero, abs_zero, max_self, mul_zero, zero_add]
  refine max_le hlUb0 ?_
  rw [NominalBranchPoint.psi_def, Finset.sup'_le_iff]
  intro b _
  rw [flatNominalPoint.quadForm_eq_sum_sq]
  simp only [Fin.zero_eta, NominalBranchPoint.cornerDelta_apply, RadialNetwork.ciaDeltaLo_def,
    RadialNetwork.ciaDeltaHi_def, NominalBranchPoint.delta_zero,
    NominalBranchPoint.delta_one, NominalBranchPoint.delta_two,
    twoNodeFeeder_ciaUpperP_zero, twoNodeFeeder_ciaLowerP_zero,
    twoNodeFeeder_ciaUpperQ_zero, twoNodeFeeder_ciaLowerQ_zero,
    twoNodeFeeder_ciaUpperV_zero, twoNodeFeeder_ciaLowerV_zero,
    flatNominalPoint_P0, flatNominalPoint_Q0, flatNominalPoint_v0]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> simp <;> linarith

/-! ### Section II-B Two-Node Proofs of LinDist and SOCP Overestimation -/

/-- **Shortcoming of *LinDist*** (`bare_conf.tex:641–652`, Figure 3): On `twoNodeFeeder` with
`q = 0` and voltage lower limit `v̲ = 9/10`, the active power injection `p = -1/2` is
*LinDist*-feasible with `v_LinDist = 9/10 ≥ 9/10`, yet every exact *DistFlow* solution
`(v, P, Q, l)` at `p = -1/2, q = 0` strictly violates the voltage lower limit (`v 0 < 9/10`). -/
theorem linDist_overestimates_lower_injection_limit :
    let p : Fin 1 → ℝ := fun _ ↦ -((1 : ℝ) / 2)
    let q : Fin 1 → ℝ := 0
    (∃ v P Q, twoNodeFeeder.IsLinDistSolution p q v P Q ∧ (9 : ℝ) / 10 ≤ v 0) ∧
    (∀ v P Q l, twoNodeFeeder.IsDistFlowSolution p q v P Q l → v 0 < (9 : ℝ) / 10) := by
  intro p q
  constructor
  · refine ⟨fun _ ↦ (9 : ℝ) / 10, fun _ ↦ -((1 : ℝ) / 2), 0, ?_, le_rfl⟩
    rw [RadialNetwork.isLinDistSolution_iff, RadialNetwork.satisfiesVoltRel_iff,
      RadialNetwork.satisfiesRealPowerRel_iff, RadialNetwork.satisfiesReacPowerRel_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j
      simp only [Fin.zero_eta, Pi.zero_apply, mul_zero, sub_zero, add_zero,
        twoNodeFeeder_parent, RadialNetwork.nodeVoltage_none, twoNodeFeeder_v0, twoNodeFeeder_r]
      norm_num
    · intro j; fin_cases j
      simp [p, twoNodeFeeder_children_empty]
    · intro j; fin_cases j
      simp [q, twoNodeFeeder_children_empty]
  · intro v P Q l hsol
    rw [RadialNetwork.isDistFlowSolution_iff, RadialNetwork.satisfiesVoltRel_iff,
      RadialNetwork.satisfiesRealPowerRel_iff, RadialNetwork.satisfiesReacPowerRel_iff,
      RadialNetwork.satisfiesCurrRel_iff] at hsol
    have hP : P 0 = -((1 : ℝ) / 2) := by
      have h := hsol.2.1 0
      rw [twoNodeFeeder_children_empty, Finset.sum_empty, add_zero] at h
      exact h
    have hQ : Q 0 = 0 := by
      have h := hsol.2.2.1 0
      rw [twoNodeFeeder_children_empty, Finset.sum_empty, add_zero] at h
      exact h
    have hv := hsol.1 0
    have hcurr := hsol.2.2.2 0
    have hv_pos : 0 < v 0 := hcurr.1
    have hl : l 0 = ((1 : ℝ) / 4) / v 0 := by
      rw [hcurr.2, hP, hQ]
      norm_num
    have hl_pos : 0 < l 0 := by
      rw [hl]
      positivity
    have hv_eq : v 0 = (9 : ℝ) / 10 - ((1 : ℝ) / 50) * l 0 := by
      simp only [twoNodeFeeder_parent, RadialNetwork.nodeVoltage_none, twoNodeFeeder_v0,
        twoNodeFeeder_r, twoNodeFeeder_x, twoNodeFeeder_impedanceNormSq, hP, hQ] at hv
      linarith
    linarith

/-- **Shortcoming of SOCP Convex Relaxations** (`bare_conf.tex:654–677`, Figure 4): On
`twoNodeFeeder` with `q = 0` and voltage limits `[9/10, 11/10]`, the active power injection `p = 1`
is feasible under the SOCP convex relaxation (choosing `v = 11/10`, `l = 5`, which satisfies
`l = 5 ≥ 10/11 = P²/v`), yet no exact *DistFlow* solution `(v, P, Q, l)` at `p = 1, q = 0`
satisfies `9/10 ≤ v 0 ≤ 11/10` (because `50 v² - 60 v + 1 = 0` is strictly negative on
`[9/10, 11/10]`). Thus SOCP overestimates the feeder's admissible active-power hosting capacity. -/
theorem socp_overestimates_hosting_capacity :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let q : Fin 1 → ℝ := 0
    (∃ v P Q l, twoNodeFeeder.IsSOCPRelaxationSolution p q v P Q l ∧
      (9 : ℝ) / 10 ≤ v 0 ∧ v 0 ≤ (11 : ℝ) / 10) ∧
    (∀ v P Q l, twoNodeFeeder.IsDistFlowSolution p q v P Q l →
      ¬ ((9 : ℝ) / 10 ≤ v 0 ∧ v 0 ≤ (11 : ℝ) / 10)) := by
  intro p q
  constructor
  · refine ⟨fun _ ↦ (11 : ℝ) / 10, fun _ ↦ 1, 0, fun _ ↦ 5, ?_, by norm_num, le_rfl⟩
    rw [RadialNetwork.isSOCPRelaxationSolution_iff, RadialNetwork.satisfiesVoltRel_iff,
      RadialNetwork.satisfiesRealPowerRel_iff, RadialNetwork.satisfiesReacPowerRel_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j
      simp only [Fin.zero_eta, Pi.zero_apply, mul_zero, add_zero,
        twoNodeFeeder_parent, RadialNetwork.nodeVoltage_none, twoNodeFeeder_v0,
        twoNodeFeeder_r, twoNodeFeeder_impedanceNormSq]
      norm_num
    · intro j; fin_cases j
      simp [p, twoNodeFeeder_children_empty]
    · intro j; fin_cases j
      simp [q, twoNodeFeeder_children_empty]
    · intro j; fin_cases j
      simp only [Pi.zero_apply]
      constructor <;> norm_num
  · intro v P Q l hsol ⟨hlo, hhi⟩
    rw [RadialNetwork.isDistFlowSolution_iff, RadialNetwork.satisfiesVoltRel_iff,
      RadialNetwork.satisfiesRealPowerRel_iff, RadialNetwork.satisfiesReacPowerRel_iff,
      RadialNetwork.satisfiesCurrRel_iff] at hsol
    have hP : P 0 = 1 := by
      have h := hsol.2.1 0
      rw [twoNodeFeeder_children_empty, Finset.sum_empty, add_zero] at h
      exact h
    have hQ : Q 0 = 0 := by
      have h := hsol.2.2.1 0
      rw [twoNodeFeeder_children_empty, Finset.sum_empty, add_zero] at h
      exact h
    have hv := hsol.1 0
    have hcurr := hsol.2.2.2 0
    have hv_pos : 0 < v 0 := hcurr.1
    have hl : l 0 = 1 / v 0 := by
      rw [hcurr.2, hP, hQ]
      norm_num
    have hv_eq : v 0 = (6 : ℝ) / 5 - ((1 : ℝ) / 50) * l 0 := by
      simp only [twoNodeFeeder_parent, RadialNetwork.nodeVoltage_none, twoNodeFeeder_v0,
        twoNodeFeeder_r, twoNodeFeeder_x, twoNodeFeeder_impedanceNormSq, hP, hQ] at hv
      linarith
    have hquad : 50 * (v 0) ^ 2 - 60 * v 0 + 1 = 0 := by
      rw [hl] at hv_eq
      have hvne : v 0 ≠ 0 := ne_of_gt hv_pos
      field_simp [hvne] at hv_eq
      linarith
    nlinarith

/-! ### Compiling Counterexamples for Compiled-TeX Discrepancies (`README.md`) -/

/-- **Compiled-TeX Discrepancy 1 counterexample (`README.md` `## Formalization Notes`, Item 1,
`bare_conf.tex:745–747`)**:
At the valid nominal branch point `x⁰ = (P⁰ = 1, Q⁰ = 0, v⁰ = 1)` (where `l⁰ = 1`,
`J = [2, 0, -1]ᵀ`) and physical deviation box `δ⁻ = [-3/4, 0, -3/4]ᵀ`, `δ⁺ = [-3/8, 0, -3/4]ᵀ`
(corresponding to positive power `P ∈ [1/4, 5/8]`, `Q = 0`, and positive voltage `v = 1/4`):
1. The one-sided expression `J₊ᵀ δ⁺ + J₋ᵀ δ⁻` equals `0`, and `ψ ≤ 9/32`, so the literal
   upper-bound RHS is at most `41/32 = 1.28125`.
2. At `δ = δ⁻`, the unsplit second-order upper bound equals `5/2 = 2.5 > 41/32`.
3. At the physical state `P = 5/8, Q = 0, v = 1/4` (inside `[δ⁻, δ⁺]`), even the exact nonlinear
   branch current `l(P, Q, v) = P²/v = 25/16 = 1.5625` strictly exceeds `41/32`. -/
theorem erratum_l_upper_counterexample :
    let x0 : NominalBranchPoint := ⟨1, 0, 1, by norm_num⟩
    let δLo : Fin 3 → ℝ :=
      fun k ↦ match k with | 0 => -((3 : ℝ) / 4) | 1 => 0 | 2 => -((3 : ℝ) / 4)
    let δHi : Fin 3 → ℝ :=
      fun k ↦ match k with | 0 => -((3 : ℝ) / 8) | 1 => 0 | 2 => -((3 : ℝ) / 4)
    let P : ℝ := (5 : ℝ) / 8
    let Q : ℝ := 0
    let v : ℝ := (1 : ℝ) / 4
    let δ : Fin 3 → ℝ := x0.delta P Q v
    (0 < v) ∧
    (∀ k, δLo k ≤ δ k ∧ δ k ≤ δHi k) ∧
    (x0.l0 + max (2 * |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|)
                 (x0.psi δLo δHi) <
     x0.l0 + max (2 * |x0.jacobian ⬝ᵥ δLo|) |δLo ⬝ᵥ (x0.hessian *ᵥ δLo)|) ∧
    (x0.l0 + max (2 * |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|)
                 (x0.psi δLo δHi) <
     branchCurrentFn P Q v) := by
  intro x0 δLo δHi P Q v δ
  have hpsi : x0.psi δLo δHi ≤ (9 : ℝ) / 32 := by
    rw [NominalBranchPoint.psi_def, Finset.sup'_le_iff]
    intro c _
    rw [x0.quadForm_eq_sum_sq]
    simp only [NominalBranchPoint.cornerDelta_apply, x0, δLo, δHi]
    cases c 0 <;> cases c 1 <;> cases c 2 <;> norm_num
  have hdot_hi : posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, posPartVec_apply, negPartVec_apply,
      NominalBranchPoint.jacobian_zero, NominalBranchPoint.jacobian_one,
      NominalBranchPoint.jacobian_two, x0, δLo, δHi]
    norm_num
  have hl0 : x0.l0 = 1 := by
    rw [NominalBranchPoint.l0_def]; norm_num [x0]
  have hrhs_le :
      x0.l0 + max (2 * |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|)
                  (x0.psi δLo δHi) ≤ (41 : ℝ) / 32 := by
    rw [hl0, hdot_hi]
    have hmax : max (2 * |(0 : ℝ)|) (x0.psi δLo δHi) ≤ (9 : ℝ) / 32 :=
      max_le (by norm_num) hpsi
    linarith
  refine ⟨by norm_num [v], fun k ↦ ?_, ?_, ?_⟩
  · fin_cases k <;> simp [δ, x0, δLo, δHi, P, Q, v] <;> norm_num
  · have hdot_lo : x0.jacobian ⬝ᵥ δLo = -((3 : ℝ) / 4) := by
      simp only [dotProduct, Fin.sum_univ_three, NominalBranchPoint.jacobian_zero,
        NominalBranchPoint.jacobian_one, NominalBranchPoint.jacobian_two, x0, δLo]
      norm_num
    have hbig : (5 : ℝ) / 2 ≤
        x0.l0 + max (2 * |x0.jacobian ⬝ᵥ δLo|) |δLo ⬝ᵥ (x0.hessian *ᵥ δLo)| := by
      rw [hl0, hdot_lo]
      have : (3 : ℝ) / 2 ≤ max (2 * |-(3 : ℝ) / 4|) |δLo ⬝ᵥ (x0.hessian *ᵥ δLo)| :=
        le_trans (by norm_num) (le_max_left _ _)
      linarith
    linarith
  · have hcurr : branchCurrentFn P Q v = (25 : ℝ) / 16 := by
      rw [branchCurrentFn_def]; norm_num [P, Q, v]
    rw [hcurr]
    linarith

/-- **Compiled-TeX Discrepancy 2 counterexample (`README.md` `## Formalization Notes`, Item 2,
`bare_conf.tex:801–813, 949–961`)**:
On `twoNodeFeeder` with **non-degenerate** operational voltage limits `v̲ = 9/10 < 1 < 11/10 = v̄`,
`l̄ = 1`, and two competing aggregators having positive price bids `k₀ = 20, k₁ = 10` and capacity
bids `p^{bid} = 2`:
1. Under the repaired nonnegative-allocation constraint `0 ≤ p_{m,i}`, `V⁺ = 1 + (1/5) p₀ ≤ 11/10`
   bounds total nodal allocation by `p_{0,0} + p_{1,0} ≤ 1/2`, so every `IsP2NonnegFeasible`
   allocation has objective at most `10`.
2. Under the literal Step 2 formulation omitting `0 ≤ p_{m,i}`, setting `p_{0,0} = 2` and
   `p_{1,0} = -2` cancels net nodal injection (`p_{0,0} + p_{1,0} = 0`), satisfies
   `IsP2SoundFeasible` (and `IsP2Feasible`) at `lLb = lUb = 0`, and achieves objective `20 > 10`
   strictly exceeding every nonnegative Step 2 objective while assigning negative capacity `-2` to
   Aggregator 1. -/
theorem erratum_p2_negative_cross_subsidy :
    let lim : RadialNetwork.NetworkLimits 1 :=
      ⟨fun _ ↦ (9 : ℝ) / 10, fun _ ↦ (11 : ℝ) / 10, fun _ ↦ 0, fun _ ↦ 1,
       fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
    let mkt : AggregatorMarket 1 2 :=
      ⟨fun _ _ ↦ 2, fun _ _ ↦ by norm_num,
       fun m _ ↦ match m with | 0 => 20 | 1 => 10,
       fun _ ↦ 0, fun _ ↦ 0⟩
    let x0 : Fin 1 → NominalBranchPoint := fun _ ↦ ⟨0, 0, 1, by norm_num⟩
    let alloc : Fin 2 → Fin 1 → ℝ := fun m _ ↦ match m with | 0 => 2 | 1 => -2
    lim.vMin 0 < twoNodeFeeder.v0 ∧
    twoNodeFeeder.v0 < lim.vMax 0 ∧
    mkt.IsP2SoundFeasible twoNodeFeeder lim x0 alloc 0 0 ∧
    mkt.IsP2Feasible twoNodeFeeder lim x0 alloc 0 0 ∧
    alloc 1 0 < 0 ∧
    mkt.p2Objective alloc = 20 ∧
    (∀ alloc' lLb' lUb', mkt.IsP2NonnegFeasible twoNodeFeeder lim x0 alloc' lLb' lUb' →
      mkt.p2Objective alloc' ≤ 10) := by
  intro lim mkt x0 alloc
  have hx0 : x0 = fun _ ↦ flatNominalPoint := rfl
  have hflat := twoNodeFeeder.flat_profile_isDistFlow_and_isLinDist.1
  have hcia_sound : twoNodeFeeder.IsCIASoundFeasible x0 0 0 0 0 := by
    simpa [x0, twoNodeFeeder_v0] using twoNodeFeeder.nominal_isCIASoundFeasible hflat
  have hVlo : twoNodeFeeder.ciaLowerV 0 0 0 0 0 = 1 := by
    simp [RadialNetwork.ciaLowerV_def]
  have hVhi : twoNodeFeeder.ciaUpperV 0 0 0 0 0 = 1 := by
    simp [RadialNetwork.ciaUpperV_def]
  have hpinj : mkt.p2NetInjection alloc = 0 := by
    rw [AggregatorMarket.p2NetInjection_def]
    ext i; fin_cases i
    simp [AggregatorMarket.nodalAllocation_def, Fin.sum_univ_two, alloc, mkt]
  have hfeas_sound : mkt.IsP2SoundFeasible twoNodeFeeder lim x0 alloc 0 0 := by
    rw [AggregatorMarket.isP2SoundFeasible_iff]
    refine ⟨fun m i ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases m <;> fin_cases i <;> norm_num [alloc, mkt]
    · have hq : mkt.q = 0 := rfl
      simpa only [hpinj, hq] using hcia_sound
    · fin_cases i
      simp only [Fin.zero_eta]
      have hq : mkt.q = 0 := rfl
      rw [hpinj, hq, hVlo, hVhi]
      change (9 : ℝ) / 10 ≤ 1 ∧ (1 : ℝ) ≤ (11 : ℝ) / 10
      constructor <;> norm_num
    · change (0 : ℝ) ≤ 1
      norm_num
  have hobj : mkt.p2Objective alloc = 20 := by
    simp only [AggregatorMarket.p2Objective_def, Fin.sum_univ_two, Fin.sum_univ_one, alloc, mkt]
    norm_num
  refine ⟨by norm_num [lim], by norm_num [lim],
    hfeas_sound, hfeas_sound.toIsP2Feasible mkt, by norm_num [alloc], hobj,
    fun alloc' lLb' lUb' hnn ↦ ?_⟩
  rw [AggregatorMarket.isP2NonnegFeasible_iff, AggregatorMarket.isP2Feasible_iff,
    RadialNetwork.isCIAFeasible_iff] at hnn
  have hlb0 : lLb' 0 = 0 := by
    have h := (hnn.1.2.1 0).2
    rw [hx0, twoNodeFeeder_ciaLowerCurrentRHS_zero] at h
    exact h
  have hVhi_le : twoNodeFeeder.ciaUpperV (mkt.p2NetInjection alloc') mkt.q lLb' lUb' 0 ≤
      (11 : ℝ) / 10 := (hnn.1.2.2.1 0).2
  have hq : mkt.q = 0 := rfl
  rw [hq, twoNodeFeeder_ciaUpperV_zero, hlb0] at hVhi_le
  have hsum_eq : mkt.p2NetInjection alloc' 0 = alloc' 0 0 + alloc' 1 0 := by
    rw [AggregatorMarket.p2NetInjection_def]
    simp [AggregatorMarket.nodalAllocation_def, Fin.sum_univ_two, mkt]
  have hsum_le : alloc' 0 0 + alloc' 1 0 ≤ (1 : ℝ) / 2 := by linarith
  have ha0_nn : 0 ≤ alloc' 0 0 := hnn.2 0 0
  have ha1_nn : 0 ≤ alloc' 1 0 := hnn.2 1 0
  simp only [AggregatorMarket.p2Objective_def, Fin.sum_univ_two, Fin.sum_univ_one, mkt]
  linarith

/-- **Compiled-TeX Discrepancy 3 counterexample (`README.md` `## Formalization Notes`, Item 3,
`bare_conf.tex:778, 942`)**:
On `twoNodeFeeder` with non-degenerate operational limits `v̲ = 9/10 < 1 < 11/10 = v̄` and
`l̄ = 10`, and a single aggregator bidding `p^{bid} = 1` (`P_L = 0, q = 0`):
1. If the Step 1 voltage constraint is read literally with an unexpanded vector `v` (`v̲ ≤ v ≤ v̄`)
   disconnected from the CIA proxy voltages `V⁻, V⁺`, then zero slack `s = 0` is accepted
   (choosing `v = 1`, `lLb = 0`, `lUb = 2`, which satisfies `IsCIASoundFeasible`, `lUb ≤ lMax`,
   and `vMin ≤ v ≤ vMax`).
2. However, at `s = 0` (`p = 1`), the CIA upper voltage is `V⁺ = 6/5 > 11/10 = v̄`, so repaired
   `IsP1Feasible` (and full-bid `IsP2Feasible`) is strictly infeasible for **every** `(lLb', lUb')`,
   and exact non-convex `IsNLPFeasible` at `s = 0` is also strictly infeasible for **every** AC
   *DistFlow* state `(v', P', Q', l')`. -/
theorem erratum_p1_unexpanded_voltage_counterexample :
    let lim : RadialNetwork.NetworkLimits 1 :=
      ⟨fun _ ↦ (9 : ℝ) / 10, fun _ ↦ (11 : ℝ) / 10, fun _ ↦ 0, fun _ ↦ 10,
       fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
    let mkt : AggregatorMarket 1 1 :=
      ⟨fun _ _ ↦ 1, fun _ _ ↦ by norm_num, fun _ _ ↦ 10, fun _ ↦ 0, fun _ ↦ 0⟩
    let x0 : Fin 1 → NominalBranchPoint := fun _ ↦ ⟨0, 0, 1, by norm_num⟩
    let lUb : Fin 1 → ℝ := fun _ ↦ 2
    (∃ v : Fin 1 → ℝ,
      twoNodeFeeder.IsCIASoundFeasible x0 (mkt.p1NetInjection 0) mkt.q 0 lUb ∧
      (∀ i, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j, lUb j ≤ lim.lMax j)) ∧
    (∀ lLb' lUb', ¬ mkt.IsP1Feasible twoNodeFeeder lim x0 0 lLb' lUb') ∧
    (∀ v P Q l,
      ¬ twoNodeFeeder.IsNLPFeasible lim mkt.totalBidAtNode mkt.pLoad mkt.q 0 v P Q l) := by
  intro lim mkt x0 lUb
  have hx0 : x0 = fun _ ↦ flatNominalPoint := rfl
  have hp1_eq : mkt.p1NetInjection 0 = fun _ ↦ 1 := by
    ext i; fin_cases i
    simp [AggregatorMarket.p1NetInjection_def, AggregatorMarket.totalBidAtNode_def, mkt]
  have hq : mkt.q = 0 := rfl
  refine ⟨⟨fun _ ↦ 1, ?_, fun _ ↦ ⟨by norm_num [lim], by norm_num [lim]⟩,
    fun _ ↦ by norm_num [lUb, lim]⟩, ?_, ?_⟩
  · rw [hx0, hp1_eq, hq]
    exact twoNodeFeeder_ciaSound_const_zero (by norm_num) (by norm_num)
  · intro lLb' lUb' hp1
    rw [AggregatorMarket.isP1Feasible_iff, RadialNetwork.isCIAFeasible_iff] at hp1
    have hlb0 : lLb' 0 = 0 := by
      have h := (hp1.1 0).2
      rw [hx0, twoNodeFeeder_ciaLowerCurrentRHS_zero] at h
      exact h
    have hVhi_le : twoNodeFeeder.ciaUpperV (mkt.p1NetInjection 0) mkt.q lLb' lUb' 0 ≤
        (11 : ℝ) / 10 := (hp1.2.1 0).2
    rw [hp1_eq, hq, twoNodeFeeder_ciaUpperV_zero, hlb0] at hVhi_le
    norm_num at hVhi_le
  · intro v P Q l hnlp
    rw [RadialNetwork.isNLPFeasible_iff] at hnlp
    have hp_nlp : mkt.totalBidAtNode - mkt.pLoad - 0 = fun _ ↦ 1 := by
      ext i; fin_cases i
      simp [AggregatorMarket.totalBidAtNode_def, mkt]
    have hsol : twoNodeFeeder.IsDistFlowSolution (fun _ ↦ 1) 0 v P Q l := by
      simpa only [hp_nlp, hq] using hnlp.1
    exact socp_overestimates_hosting_capacity.2 v P Q l hsol (hnlp.2.1 0)

/-- **Sharpness of the overvoltage guard `v⁰ ≤ v`** in `branchCurrentFn_le_soundUpper_of_v0_le`
and `IsCIASoundFeasible.branchCurrent_in_interval`: at the flat nominal operating point
`x⁰ = (0, 0, 1)` (`l⁰ = 0`, `J = 0`) and box `δ ∈ [0, 1] × {0} × [-9/10, 0]`, the sound
second-order upper bound equals `2`, whereas at `P = 1, Q = 0, v = 1/10 < 1 = v⁰` the positive
cubic Taylor remainder raises the exact nonlinear branch current to `10 > 2`. -/
theorem branchCurrentFn_exceeds_soundUpper_of_lt_v0 :
    let x0 : NominalBranchPoint := ⟨0, 0, 1, by norm_num⟩
    let δLo : Fin 3 → ℝ :=
      fun k ↦ match k with | 0 => 0 | 1 => 0 | 2 => -((9 : ℝ) / 10)
    let δHi : Fin 3 → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 0 | 2 => 0
    let P : ℝ := 1
    let Q : ℝ := 0
    let v : ℝ := (1 : ℝ) / 10
    0 < v ∧
    v < x0.v0 ∧
    (∀ k, δLo k ≤ x0.delta P Q v k ∧ x0.delta P Q v k ≤ δHi k) ∧
    x0.l0 + max
      (2 * max |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
               |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|)
      (x0.psi δLo δHi) <
      branchCurrentFn P Q v := by
  intro x0 δLo δHi P Q v
  have hJ0 : x0.jacobian = 0 := by ext k; fin_cases k <;> simp [x0]
  have hpos : posPartVec x0.jacobian = 0 := by ext k; simp [posPartVec_apply, hJ0]
  have hneg : negPartVec x0.jacobian = 0 := by ext k; simp [negPartVec_apply, hJ0]
  have hpsi : x0.psi δLo δHi ≤ 2 := by
    rw [NominalBranchPoint.psi_def, Finset.sup'_le_iff]
    intro c _
    rw [x0.quadForm_eq_sum_sq]
    simp only [NominalBranchPoint.cornerDelta_apply, x0, δLo, δHi]
    cases c 0 <;> cases c 1 <;> cases c 2 <;> norm_num
  have hrhs_le :
      x0.l0 + max
        (2 * max |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
                 |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|)
        (x0.psi δLo δHi) ≤ 2 := by
    have hl0 : x0.l0 = 0 := by rw [NominalBranchPoint.l0_def]; norm_num [x0]
    rw [hl0, hpos, hneg]
    simp only [zero_dotProduct, add_zero, abs_zero, max_self, mul_zero, zero_add]
    exact max_le (by norm_num : (0 : ℝ) ≤ 2) hpsi
  refine ⟨by norm_num [v], by norm_num [v, x0], fun k ↦ ?_, ?_⟩
  · fin_cases k <;> simp [x0, δLo, δHi, P, Q, v]; norm_num
  · have hcurr : branchCurrentFn P Q v = 10 := by rw [branchCurrentFn_def]; norm_num [P, Q, v]
    linarith

end

end Papers.arxiv_2207_04528
