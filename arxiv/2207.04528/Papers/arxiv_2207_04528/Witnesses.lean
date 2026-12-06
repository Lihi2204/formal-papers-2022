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

public import Papers.arxiv_2207_04528.Counterexamples
public import Papers.arxiv_2207_04528.RobustMarket

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Concrete non-degenerate radial feeder witnesses in `Papers.arxiv_2207_04528`:
1. `fourNode_joint_nonvacuity_witness`: on the 4-bus branching radial feeder
   (`fourNodeBranchingFeeder`, with substation `0`, trunk node `0`, and two lateral children
   `1, 2`, nonzero resistances and reactances, non-degenerate voltage limits `[9/10, 11/10]`, and
   two competing aggregators `fourNodeMarket`), jointly witnesses: (a) `SimpleGraph.IsTree`,
   (b) a non-flat exact nonlinear *DistFlow* solution with strictly positive active power flows
   and strictly positive branch currents `0 < l j` on all three branches, (c) zero-slack sound
   Step 1 feasibility `IsP1SoundFeasible ... 0 0 lUb` (`s = 0`), (d) globally optimal positive
   Step 2 allocation `alloc = fourNodeMarket.pBid > 0` satisfying `IsP2SoundNonnegFeasible` with
   nonempty `activeAggregators`, strictly positive `nodalClearingPrice = 10` and
   `totalDNORevenue = 9/2`, and (e) positive-disturbance robust feasibility
   `IsRobP1SoundFeasible` and `IsRobP2SoundNonnegFeasible` at `dPlus = 1/100 > 0`.
2. `congested_p2_price_prioritization_witness`: on `twoNodeFeeder` with non-degenerate voltage
   limits `[9/10, 11/10]` and total capacity bids `3/4` exceeding hosting capacity `1/2`,
   jointly inhabits all hypotheses of `p2_optimal_prioritizes_higher_price` and
   `p2Sound_optimal_prioritizes_higher_price` under genuine network congestion (`s* > 0`),
   saturating the higher-bidding aggregator (`alloc 0 0 = 1/4 = pBid 0 0`) while partially
   allocating the lower-bidding aggregator (`0 < alloc 1 0 = 1/4 < 1/2 = pBid 1 0`).

Two-node *LinDist*/SOCP overestimation proofs and compiled-TeX discrepancy counterexamples live in
`Papers/arxiv_2207_04528/Counterexamples.lean`.

## Main declarations

- `Papers.arxiv_2207_04528.fourNodeBranchingFeeder`, `fourNodeLimits`, `fourNodeMarket`,
  `fourNode_positive_distFlow_witness`, `fourNode_joint_nonvacuity_witness`,
  `fourNode_exact_distFlow_existence_witness`: Non-degenerate 4-bus branching feeder and
  2-aggregator market jointly inhabiting all core predicates with positive flows, zero slack
  `s = 0`, positive allocations, positive clearing prices/revenue, positive disturbance
  `dPlus > 0`, and Brouwer fixed-point exact nonlinear *DistFlow* solution existence.
- `Papers.arxiv_2207_04528.congested_p2_price_prioritization_witness`: Congested 2-aggregator
  global optimum jointly witnessing `p2_optimal_prioritizes_higher_price` and
  `p2Sound_optimal_prioritizes_higher_price` with `0 < alloc 1 0 < pBid 1 0`.

## Source correspondence

- `bare_conf.tex` Sections II–V (Joint intended-domain witnesses):
  `fourNodeBranchingFeeder`, `fourNode_joint_nonvacuity_witness`,
  `fourNode_exact_distFlow_existence_witness`, `congested_p2_price_prioritization_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`, `arXiv:2207.04528v1`).
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

/-! ### Non-Degenerate 4-Bus Branching Radial Feeder and Congested Step 2 Witnesses -/

/-- A non-degenerate 4-bus (3 non-substation nodes) branching radial feeder:
substation `0` connects to trunk node `0 : Fin 3`, which branches to two downstream leaf nodes
`1 : Fin 3` and `2 : Fin 3`, with positive substation voltage `v₀ = 1` and strictly positive
branch resistances and reactances. -/
noncomputable def fourNodeBranchingFeeder : RadialNetwork 3 where
  parent
    | 0 => none
    | 1 => some 0
    | 2 => some 0
  parent_lt j i hp := by
    fin_cases j <;> cases hp <;> decide
  v0 := 1
  v0_pos := by norm_num
  r
    | 0 => (1 : ℝ) / 20
    | 1 => (1 : ℝ) / 25
    | 2 => (3 : ℝ) / 100
  x
    | 0 => (1 : ℝ) / 25
    | 1 => (1 : ℝ) / 50
    | 2 => (1 : ℝ) / 50
  r_nonneg j := by fin_cases j <;> norm_num

/-- Standard operational limits for `fourNodeBranchingFeeder`: `v_i ∈ [9/10, 11/10]`,
`l_j ∈ [0, 1]`. -/
noncomputable def fourNodeLimits : RadialNetwork.NetworkLimits 3 where
  vMin _ := (9 : ℝ) / 10
  vMax _ := (11 : ℝ) / 10
  lMin _ := 0
  lMax _ := 1
  vMin_pos _ := by norm_num
  v_le _ := by norm_num
  lMin_nonneg _ := le_rfl
  l_le _ := by norm_num

/-- A 2-aggregator market on `fourNodeBranchingFeeder` with distinct positive price bids
(`k₀ = 20 > k₁ = 10 > 0`), strictly positive capacity bids at all three non-substation nodes, and
zero background demand `P_L = 0, q = 0` at the flat nominal operating point. -/
noncomputable def fourNodeMarket : AggregatorMarket 3 2 where
  pBid m _ := match m with | 0 => (1 : ℝ) / 10 | 1 => (1 : ℝ) / 20
  pBid_nonneg m _ := by fin_cases m <;> norm_num
  priceBid m _ := match m with | 0 => 20 | 1 => 10
  pLoad _ := 0
  q _ := 0

private theorem fourNodeBranchingFeeder_parent_zero :
    fourNodeBranchingFeeder.parent 0 = none := rfl
private theorem fourNodeBranchingFeeder_parent_one :
    fourNodeBranchingFeeder.parent 1 = some 0 := rfl
private theorem fourNodeBranchingFeeder_parent_two :
    fourNodeBranchingFeeder.parent 2 = some 0 := rfl
private theorem fourNodeBranchingFeeder_v0 : fourNodeBranchingFeeder.v0 = 1 := rfl
private theorem fourNodeBranchingFeeder_r_zero :
    fourNodeBranchingFeeder.r 0 = (1 : ℝ) / 20 := rfl
private theorem fourNodeBranchingFeeder_r_one :
    fourNodeBranchingFeeder.r 1 = (1 : ℝ) / 25 := rfl
private theorem fourNodeBranchingFeeder_r_two :
    fourNodeBranchingFeeder.r 2 = (3 : ℝ) / 100 := rfl
private theorem fourNodeBranchingFeeder_x_zero :
    fourNodeBranchingFeeder.x 0 = (1 : ℝ) / 25 := rfl
private theorem fourNodeBranchingFeeder_x_one :
    fourNodeBranchingFeeder.x 1 = (1 : ℝ) / 50 := rfl
private theorem fourNodeBranchingFeeder_x_two :
    fourNodeBranchingFeeder.x 2 = (1 : ℝ) / 50 := rfl

private theorem fourNode_children_zero :
    fourNodeBranchingFeeder.children 0 = ({1, 2} : Finset (Fin 3)) := by
  ext h
  fin_cases h <;> simp [RadialNetwork.mem_children, fourNodeBranchingFeeder_parent_zero,
    fourNodeBranchingFeeder_parent_one, fourNodeBranchingFeeder_parent_two]

private theorem fourNode_children_one :
    fourNodeBranchingFeeder.children 1 = ∅ := by
  ext h
  fin_cases h <;> simp [RadialNetwork.mem_children, fourNodeBranchingFeeder_parent_zero,
    fourNodeBranchingFeeder_parent_one, fourNodeBranchingFeeder_parent_two]

private theorem fourNode_children_two :
    fourNodeBranchingFeeder.children 2 = ∅ := by
  ext h
  fin_cases h <;> simp [RadialNetwork.mem_children, fourNodeBranchingFeeder_parent_zero,
    fourNodeBranchingFeeder_parent_one, fourNodeBranchingFeeder_parent_two]

private theorem fourNode_adjMatrix_apply (j h : Fin 3) :
    fourNodeBranchingFeeder.adjMatrix j h =
      if j = 0 ∧ (h = 1 ∨ h = 2) then 1 else 0 := by
  fin_cases j <;> fin_cases h <;> simp [RadialNetwork.adjMatrix_apply,
    fourNodeBranchingFeeder_parent_zero, fourNodeBranchingFeeder_parent_one,
    fourNodeBranchingFeeder_parent_two]

private theorem fourNode_matrixC_apply (j h : Fin 3) :
    fourNodeBranchingFeeder.matrixC j h =
      if j = h ∨ (j = 0 ∧ (h = 1 ∨ h = 2)) then 1 else 0 := by
  let C0 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r c ↦ if r = c ∨ (r = 0 ∧ (c = 1 ∨ c = 2)) then 1 else 0
  have hmul : (1 - fourNodeBranchingFeeder.adjMatrix) * C0 = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, fourNode_adjMatrix_apply,
      C0, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;> norm_num
  have hC : fourNodeBranchingFeeder.matrixC = C0 := by
    calc fourNodeBranchingFeeder.matrixC
        = fourNodeBranchingFeeder.matrixC * 1 := (Matrix.mul_one _).symm
      _ = fourNodeBranchingFeeder.matrixC * ((1 - fourNodeBranchingFeeder.adjMatrix) * C0) := by
          rw [hmul]
      _ = (fourNodeBranchingFeeder.matrixC * (1 - fourNodeBranchingFeeder.adjMatrix)) * C0 :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * C0 := by rw [fourNodeBranchingFeeder.matrixC_mul_one_sub_adjMatrix]
      _ = C0 := Matrix.one_mul C0
  rw [hC]
  rfl

private theorem fourNode_matrixDR_apply (j h : Fin 3) :
    fourNodeBranchingFeeder.matrixDR j h =
      if j = 0 ∧ h = 1 then (1 : ℝ) / 25
      else if j = 0 ∧ h = 2 then (3 : ℝ) / 100
      else 0 := by
  rw [RadialNetwork.matrixDR_def, RadialNetwork.matrixR_def]
  simp only [Matrix.mul_apply, fourNode_matrixC_apply, fourNode_adjMatrix_apply,
    Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases h <;> simp [fourNodeBranchingFeeder_r_zero,
    fourNodeBranchingFeeder_r_one, fourNodeBranchingFeeder_r_two]

private theorem fourNode_matrixDX_apply (j h : Fin 3) :
    fourNodeBranchingFeeder.matrixDX j h =
      if j = 0 ∧ (h = 1 ∨ h = 2) then (1 : ℝ) / 50 else 0 := by
  rw [RadialNetwork.matrixDX_def, RadialNetwork.matrixX_def]
  simp only [Matrix.mul_apply, fourNode_matrixC_apply, fourNode_adjMatrix_apply,
    Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases h <;> simp [fourNodeBranchingFeeder_x_zero,
    fourNodeBranchingFeeder_x_one, fourNodeBranchingFeeder_x_two]

private theorem fourNode_matrixMp_apply (j h : Fin 3) :
    fourNodeBranchingFeeder.matrixMp j h =
      match j, h with
      | 0, _ => (1 : ℝ) / 10
      | 1, 0 => (1 : ℝ) / 10
      | 1, 1 => (9 : ℝ) / 50
      | 1, 2 => (1 : ℝ) / 10
      | 2, 0 => (1 : ℝ) / 10
      | 2, 1 => (1 : ℝ) / 10
      | 2, 2 => (4 : ℝ) / 25 := by
  rw [RadialNetwork.matrixMp_def, RadialNetwork.matrixR_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    fourNode_matrixC_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases h <;> simp [fourNodeBranchingFeeder_r_zero,
    fourNodeBranchingFeeder_r_one, fourNodeBranchingFeeder_r_two] <;> norm_num

private theorem fourNode_matrixH_apply (j h : Fin 3) :
    fourNodeBranchingFeeder.matrixH j h =
      match j, h with
      | 0, 0 => (41 : ℝ) / 10000
      | 0, 1 => (7 : ℝ) / 1250
      | 0, 2 => (23 : ℝ) / 5000
      | 1, 0 => (41 : ℝ) / 10000
      | 1, 1 => (19 : ℝ) / 2500
      | 1, 2 => (23 : ℝ) / 5000
      | 2, 0 => (41 : ℝ) / 10000
      | 2, 1 => (7 : ℝ) / 1250
      | 2, 2 => (59 : ℝ) / 10000 := by
  rw [RadialNetwork.matrixH_def, RadialNetwork.matrixR_def, RadialNetwork.matrixX_def,
    RadialNetwork.matrixZ2_def]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, fourNode_matrixC_apply, fourNode_matrixDR_apply,
    fourNode_matrixDX_apply, Matrix.diagonal_apply, RadialNetwork.impedanceNormSq_def,
    Fin.sum_univ_three]
  fin_cases j <;> fin_cases h <;> simp [fourNodeBranchingFeeder_r_zero,
    fourNodeBranchingFeeder_r_one, fourNodeBranchingFeeder_r_two,
    fourNodeBranchingFeeder_x_zero, fourNodeBranchingFeeder_x_one,
    fourNodeBranchingFeeder_x_two] <;> norm_num

private theorem fourNode_matrixDX_nonneg (j h : Fin 3) :
    0 ≤ fourNodeBranchingFeeder.matrixDX j h := by
  rw [fourNode_matrixDX_apply]
  split_ifs <;> norm_num

private theorem fourNode_matrixH_nonneg (j h : Fin 3) :
    0 ≤ fourNodeBranchingFeeder.matrixH j h := by
  rw [fourNode_matrixH_apply]
  fin_cases j <;> fin_cases h <;> norm_num

/-- Non-flat exact AC *DistFlow* operating point on `fourNodeBranchingFeeder` with strictly
positive branch active power flows `P j > 0` and strictly positive squared branch currents
`0 < l j` on all three branches (`j = 0, 1, 2`). -/
theorem fourNode_positive_distFlow_witness :
    ∃ p q v P Q l : Fin 3 → ℝ,
      fourNodeBranchingFeeder.IsDistFlowSolution p q v P Q l ∧
      (∀ j : Fin 3, 0 < P j ∧ 0 < l j) := by
  let v : Fin 3 → ℝ := fun _ ↦ 1
  let P : Fin 3 → ℝ := fun j ↦
    2 * fourNodeBranchingFeeder.r j / fourNodeBranchingFeeder.impedanceNormSq j
  let Q : Fin 3 → ℝ := 0
  let l : Fin 3 → ℝ := fun j ↦ (P j) ^ 2
  let p : Fin 3 → ℝ := fun j ↦
    P j - ∑ h ∈ fourNodeBranchingFeeder.children j, (P h - fourNodeBranchingFeeder.r h * l h)
  let q : Fin 3 → ℝ := fun j ↦
    -∑ h ∈ fourNodeBranchingFeeder.children j, (-fourNodeBranchingFeeder.x h * l h)
  refine ⟨p, q, v, P, Q, l, ?_, fun j ↦ ?_⟩
  · rw [RadialNetwork.isDistFlowSolution_iff, RadialNetwork.satisfiesVoltRel_iff,
      RadialNetwork.satisfiesRealPowerRel_iff, RadialNetwork.satisfiesReacPowerRel_iff,
      RadialNetwork.satisfiesCurrRel_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, v, P, Q, l, RadialNetwork.impedanceNormSq_def,
          fourNodeBranchingFeeder_parent_zero, RadialNetwork.nodeVoltage_none,
          fourNodeBranchingFeeder_v0,
          fourNodeBranchingFeeder_r_zero, fourNodeBranchingFeeder_x_zero]
        norm_num
      · simp only [Fin.mk_one, v, P, Q, l, RadialNetwork.impedanceNormSq_def,
          fourNodeBranchingFeeder_parent_one, RadialNetwork.nodeVoltage_some,
          fourNodeBranchingFeeder_r_one, fourNodeBranchingFeeder_x_one]
        norm_num
      · simp only [Fin.reduceFinMk, v, P, Q, l, RadialNetwork.impedanceNormSq_def,
          fourNodeBranchingFeeder_parent_two, RadialNetwork.nodeVoltage_some,
          fourNodeBranchingFeeder_r_two, fourNodeBranchingFeeder_x_two]
        norm_num
    · intro j
      simp [p]
    · intro j
      simp [Q, q]
    · intro j
      refine ⟨by norm_num [v], ?_⟩
      simp [v, Q, l]
  · fin_cases j
    · simp only [Fin.zero_eta, P, l, RadialNetwork.impedanceNormSq_def,
        fourNodeBranchingFeeder_r_zero, fourNodeBranchingFeeder_x_zero]
      norm_num
    · simp only [Fin.mk_one, P, l, RadialNetwork.impedanceNormSq_def,
        fourNodeBranchingFeeder_r_one, fourNodeBranchingFeeder_x_one]
      norm_num
    · simp only [Fin.reduceFinMk, P, l, RadialNetwork.impedanceNormSq_def,
        fourNodeBranchingFeeder_r_two, fourNodeBranchingFeeder_x_two]
      norm_num

/-- **Joint intended-domain non-vacuity witness on `fourNodeBranchingFeeder`**:
On the 4-bus branching radial feeder with non-degenerate operational limits `fourNodeLimits`
(`v ∈ [9/10, 11/10]`, `l ∈ [0, 1]`) and two-aggregator market `fourNodeMarket` (`pBid 0 = 1/10`,
`pBid 1 = 1/20`, `priceBid 0 = 20 > 10 = priceBid 1`) at disturbance `dPlus = 1/100 > 0` and
current upper bound `lUb = ![9/10, 1/10, 1/10] > 0`:
1. `fourNodeBranchingFeeder.toSimpleGraph.IsTree` holds and `fourNodeBranchingFeeder` admits an
   exact *DistFlow* operating point with `0 < l j` on every branch.
2. Step 1 certifies **zero slack** (`s = 0`):
   `fourNodeMarket.IsP1SoundFeasible fourNodeBranchingFeeder fourNodeLimits x0 0 0 lUb`.
3. Full-bid allocation `alloc = fourNodeMarket.pBid` (`0 < alloc m i` for all `m, i`) satisfies
   `IsP2SoundNonnegFeasible` and is **globally optimal** over all `IsP2Feasible` allocations
   (exercising `zero_slack_p1Sound_implies_full_bid_p2SoundOptimal` and
   `p2_optimal_prioritizes_higher_price` with `0 < alloc 1 i` and `priceBid 1 i < priceBid 0 i`),
   with nonempty `activeAggregators`, `nodalClearingPrice = 10 > 0`, and
   `totalDNORevenue = 9/2 > 0`.
4. Under strictly positive demand disturbance `dPlus = 1/100 > 0`, both `IsRobP1SoundFeasible` at
   `s = 0` and `IsRobP2SoundNonnegFeasible` at `alloc = fourNodeMarket.pBid > 0` hold. -/
theorem fourNode_joint_nonvacuity_witness :
    let x0 : Fin 3 → NominalBranchPoint := fun _ ↦ ⟨0, 0, 1, by norm_num⟩
    let lUb : Fin 3 → ℝ := fun j ↦ match j with | 0 => (9 : ℝ) / 10 | 1 => 1 / 10 | 2 => 1 / 10
    let dPlus : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 100
    fourNodeBranchingFeeder.toSimpleGraph.IsTree ∧
    (∃ p q v P Q l, fourNodeBranchingFeeder.IsDistFlowSolution p q v P Q l ∧
      ∀ j, 0 < P j ∧ 0 < l j) ∧
    fourNodeMarket.IsP1SoundFeasible fourNodeBranchingFeeder fourNodeLimits x0 0 0 lUb ∧
    fourNodeMarket.IsP2SoundNonnegFeasible fourNodeBranchingFeeder fourNodeLimits x0
      fourNodeMarket.pBid 0 lUb ∧
    (∀ alloc' lLb' lUb',
      fourNodeMarket.IsP2Feasible fourNodeBranchingFeeder fourNodeLimits x0 alloc' lLb' lUb' →
      fourNodeMarket.p2Objective alloc' ≤ fourNodeMarket.p2Objective fourNodeMarket.pBid) ∧
    (∀ i : Fin 3, (AggregatorMarket.activeAggregators fourNodeMarket.pBid i).Nonempty ∧
      fourNodeMarket.nodalClearingPrice fourNodeMarket.pBid i = 10) ∧
    fourNodeMarket.totalDNORevenue fourNodeMarket.pBid = (9 : ℝ) / 2 ∧
    fourNodeMarket.IsRobP1SoundFeasible fourNodeBranchingFeeder fourNodeLimits x0 dPlus 0 0 lUb ∧
    fourNodeMarket.IsRobP2SoundNonnegFeasible fourNodeBranchingFeeder fourNodeLimits x0
      dPlus fourNodeMarket.pBid 0 lUb := by
  intro x0 lUb dPlus
  have hJ0 : ∀ j : Fin 3, (x0 j).jacobian = 0 := by
    intro j; ext k; fin_cases k <;> simp [x0]
  have hl0 : ∀ j : Fin 3, (x0 j).l0 = 0 := by
    intro j; rw [NominalBranchPoint.l0_def]; simp [x0]
  have hposJ : ∀ j : Fin 3, posPartVec (x0 j).jacobian = 0 := by
    intro j; ext k; simp [posPartVec_apply, hJ0 j]
  have hnegJ : ∀ j : Fin 3, negPartVec (x0 j).jacobian = 0 := by
    intro j; ext k; simp [negPartVec_apply, hJ0 j]
  -- Helper proving sound CIA + voltage envelope for constant injection `c ∈ [0, 4/25]`.
  have hcheck_const : ∀ c : ℝ, (0 : ℝ) ≤ c → c ≤ (4 : ℝ) / 25 →
      fourNodeBranchingFeeder.IsCIASoundFeasible x0 (fun _ ↦ c) 0 0 lUb ∧
      ∀ i : Fin 3,
        fourNodeLimits.vMin i ≤ fourNodeBranchingFeeder.ciaLowerV (fun _ ↦ c) 0 0 lUb i ∧
        fourNodeBranchingFeeder.ciaUpperV (fun _ ↦ c) 0 0 lUb i ≤ fourNodeLimits.vMax i := by
    intro c hc0 hc_hi
    have hP_hi : ∀ j : Fin 3,
        fourNodeBranchingFeeder.ciaUpperP (fun _ ↦ c) 0 j =
          match j with | 0 => 3 * c | 1 => c | 2 => c := by
      intro j
      rw [RadialNetwork.ciaUpperP_def, Matrix.mulVec_zero, sub_zero]
      simp only [Matrix.mulVec, dotProduct, fourNode_matrixC_apply, Fin.sum_univ_three]
      fin_cases j <;> simp; ring
    have hP_lo : ∀ j : Fin 3,
        fourNodeBranchingFeeder.ciaLowerP (fun _ ↦ c) lUb j =
          match j with | 0 => 3 * c - (7 : ℝ) / 1000 | 1 => c | 2 => c := by
      intro j
      rw [RadialNetwork.ciaLowerP_def]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, fourNode_matrixC_apply,
        fourNode_matrixDR_apply, lUb, Fin.sum_univ_three]
      fin_cases j <;> simp; ring
    have hQ_hi : ∀ j : Fin 3, fourNodeBranchingFeeder.ciaUpperQ 0 0 lUb j = 0 := by
      intro j
      rw [RadialNetwork.ciaUpperQ_def, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_sub]
      have hnegDX : negPartMatrix fourNodeBranchingFeeder.matrixDX = 0 := by
        ext r s
        simp [negPartMatrix_apply, fourNode_matrixDX_nonneg r s]
      simp [hnegDX]
    have hQ_lo : ∀ j : Fin 3,
        fourNodeBranchingFeeder.ciaLowerQ 0 0 lUb j =
          match j with | 0 => -((1 : ℝ) / 250) | 1 => 0 | 2 => 0 := by
      intro j
      rw [RadialNetwork.ciaLowerQ_def, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero, zero_sub]
      simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, posPartMatrix_apply,
        fourNode_matrixDX_apply, lUb, Fin.sum_univ_three]
      fin_cases j <;> norm_num
    have hV_hi : ∀ j : Fin 3,
        fourNodeBranchingFeeder.ciaUpperV (fun _ ↦ c) 0 0 lUb j =
          match j with
          | 0 => 1 + ((3 : ℝ) / 10) * c
          | 1 => 1 + ((19 : ℝ) / 50) * c
          | 2 => 1 + ((9 : ℝ) / 25) * c := by
      intro j
      rw [RadialNetwork.ciaUpperV_def, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
      have hnegH : negPartMatrix fourNodeBranchingFeeder.matrixH = 0 := by
        ext r s
        simp [negPartMatrix_apply, fourNode_matrixH_nonneg r s]
      simp only [hnegH, Matrix.zero_mulVec, sub_zero, add_zero, Pi.add_apply, Matrix.mulVec,
        dotProduct, fourNode_matrixMp_apply, fourNodeBranchingFeeder_v0, Fin.sum_univ_three]
      fin_cases j <;> ring
    have hV_lo : ∀ j : Fin 3,
        fourNodeBranchingFeeder.ciaLowerV (fun _ ↦ c) 0 0 lUb j =
          match j with
          | 0 => 1 + ((3 : ℝ) / 10) * c - (471 : ℝ) / 100000
          | 1 => 1 + ((19 : ℝ) / 50) * c - (491 : ℝ) / 100000
          | 2 => 1 + ((9 : ℝ) / 25) * c - (121 : ℝ) / 25000 := by
      intro j
      rw [RadialNetwork.ciaLowerV_def, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
      simp only [add_zero, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        posPartMatrix_apply, fourNode_matrixMp_apply, fourNode_matrixH_apply, lUb,
        fourNodeBranchingFeeder_v0, Fin.sum_univ_three]
      fin_cases j <;> norm_num <;> ring
    rw [RadialNetwork.isCIASoundFeasible_iff]
    refine ⟨fun j ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [RadialNetwork.ciaSoundUpperCurrentRHS_def, hl0 j, hposJ j, hnegJ j]
      simp only [zero_dotProduct, add_zero, abs_zero, max_self, mul_zero, zero_add]
      refine max_le (by fin_cases j <;> norm_num [lUb]) ?_
      rw [NominalBranchPoint.psi_def, Finset.sup'_le_iff]
      intro b _
      rw [(x0 j).quadForm_eq_sum_sq]
      simp only [NominalBranchPoint.cornerDelta_apply, RadialNetwork.ciaDeltaLo_def,
        RadialNetwork.ciaDeltaHi_def, NominalBranchPoint.delta_zero,
        NominalBranchPoint.delta_one, NominalBranchPoint.delta_two, hP_hi j, hP_lo j,
        hQ_hi j, hQ_lo j, hV_hi j, hV_lo j, x0]
      fin_cases j <;> cases b 0 <;> cases b 1 <;> cases b 2 <;> simp [lUb] <;> nlinarith
    · rw [RadialNetwork.ciaLowerCurrentRHS_def, hl0 j, hposJ j, hnegJ j]
      simp
    · rw [hV_lo i]
      change (9 : ℝ) / 10 ≤ _
      fin_cases i <;> simp <;> linarith
    · rw [hV_hi i]
      change _ ≤ (11 : ℝ) / 10
      fin_cases i <;> simp <;> linarith
  -- Evaluate at `c = 3/20` (zero-slack `s = 0` deterministic) and `c = 4/25` (`dPlus = 1/100`).
  have hp1_inj0 : fourNodeMarket.p1NetInjection 0 = fun _ ↦ (3 : ℝ) / 20 := by
    ext i
    simp [AggregatorMarket.p1NetInjection_def, AggregatorMarket.totalBidAtNode_def,
      Fin.sum_univ_two, fourNodeMarket]
    norm_num
  have hrob_inj :
      fourNodeMarket.totalBidAtNode - fourNodeMarket.pLoad - 0 + dPlus =
        fun _ ↦ (4 : ℝ) / 25 := by
    ext i
    simp [AggregatorMarket.totalBidAtNode_def, Fin.sum_univ_two, fourNodeMarket, dPlus]
    norm_num
  have hrob_p2_inj :
      AggregatorMarket.nodalAllocation fourNodeMarket.pBid - fourNodeMarket.pLoad + dPlus =
        fun _ ↦ (4 : ℝ) / 25 := by
    ext i
    simp [AggregatorMarket.nodalAllocation_def, Fin.sum_univ_two, fourNodeMarket, dPlus]
    norm_num
  have hlUb_le : ∀ j : Fin 3, lUb j ≤ fourNodeLimits.lMax j := by
    intro j; fin_cases j <;> norm_num [lUb, fourNodeLimits]
  obtain ⟨hcia_det, hV_det⟩ := hcheck_const ((3 : ℝ) / 20) (by norm_num) (by norm_num)
  obtain ⟨hcia_rob, hV_rob⟩ := hcheck_const ((4 : ℝ) / 25) (by norm_num) (by norm_num)
  have hq0 : fourNodeMarket.q = 0 := rfl
  have hp1_sound :
      fourNodeMarket.IsP1SoundFeasible fourNodeBranchingFeeder fourNodeLimits x0 0 0 lUb := by
    rw [AggregatorMarket.isP1SoundFeasible_iff, hp1_inj0, hq0]
    exact ⟨hcia_det, hV_det, hlUb_le, fun _ ↦ le_rfl⟩
  have hk_nn : ∀ m i, 0 ≤ fourNodeMarket.priceBid m i := by
    intro m _; fin_cases m <;> norm_num [fourNodeMarket]
  have hp2_sound :
      fourNodeMarket.IsP2SoundNonnegFeasible fourNodeBranchingFeeder fourNodeLimits x0
        fourNodeMarket.pBid 0 lUb :=
    (fourNodeMarket.zero_slack_p1Sound_iff_full_bid_p2Sound
      fourNodeBranchingFeeder fourNodeLimits x0 0 lUb).mp hp1_sound
  have hp2_opt :
      ∀ alloc' lLb' lUb',
        fourNodeMarket.IsP2Feasible fourNodeBranchingFeeder fourNodeLimits x0 alloc' lLb' lUb' →
        fourNodeMarket.p2Objective alloc' ≤ fourNodeMarket.p2Objective fourNodeMarket.pBid :=
    (fourNodeMarket.zero_slack_p1_implies_full_bid_p2Optimal
      fourNodeBranchingFeeder fourNodeLimits x0 hp1_sound.toIsP1Feasible hk_nn).2
  have hclear : ∀ i : Fin 3,
      (AggregatorMarket.activeAggregators fourNodeMarket.pBid i).Nonempty ∧
      fourNodeMarket.nodalClearingPrice fourNodeMarket.pBid i = 10 := by
    intro i
    have h1 : (1 : Fin 2) ∈ AggregatorMarket.activeAggregators fourNodeMarket.pBid i := by
      rw [AggregatorMarket.mem_activeAggregators]
      norm_num [fourNodeMarket]
    have hne : (AggregatorMarket.activeAggregators fourNodeMarket.pBid i).Nonempty := ⟨1, h1⟩
    refine ⟨hne, ?_⟩
    apply le_antisymm
    · exact fourNodeMarket.nodalClearingPrice_le_of_pos fourNodeMarket.pBid (m := 1) (i := i)
        (by norm_num [fourNodeMarket])
    · rw [AggregatorMarket.nodalClearingPrice_def]
      simp only [hne, ↓reduceDIte]
      rw [Finset.le_inf'_iff]
      intro m _
      fin_cases m <;> norm_num [fourNodeMarket]
  have hrev : fourNodeMarket.totalDNORevenue fourNodeMarket.pBid = (9 : ℝ) / 2 := by
    rw [AggregatorMarket.totalDNORevenue_eq_sum_nodal, Fin.sum_univ_three,
      (hclear 0).2, (hclear 1).2, (hclear 2).2]
    simp only [AggregatorMarket.nodalAllocation_def, Fin.sum_univ_two, fourNodeMarket]
    norm_num
  have hrob_p1 :
      fourNodeMarket.IsRobP1SoundFeasible fourNodeBranchingFeeder fourNodeLimits x0
        dPlus 0 0 lUb := by
    rw [AggregatorMarket.isRobP1SoundFeasible_iff]
    dsimp only
    rw [hrob_inj, hq0]
    exact ⟨hcia_rob, hV_rob, hlUb_le, fun _ ↦ le_rfl⟩
  have hrob_p2 :
      fourNodeMarket.IsRobP2SoundNonnegFeasible fourNodeBranchingFeeder fourNodeLimits x0
        dPlus fourNodeMarket.pBid 0 lUb := by
    rw [AggregatorMarket.isRobP2SoundNonnegFeasible_iff, AggregatorMarket.isRobP2SoundFeasible_iff]
    refine ⟨⟨fun _ _ ↦ le_rfl, ?_, ?_, hlUb_le⟩, fourNodeMarket.pBid_nonneg⟩
    · simpa only [hrob_p2_inj, hq0] using hcia_rob
    · simpa only [hrob_p2_inj, hq0] using hV_rob
  exact ⟨fourNodeBranchingFeeder.isTree_toSimpleGraph, fourNode_positive_distFlow_witness,
    hp1_sound, hp2_sound, hp2_opt, hclear, hrev, hrob_p1, hrob_p2⟩

/-- **Congested Step 2 global-optimality witness for `p2_optimal_prioritizes_higher_price`**:
On `twoNodeFeeder` with non-degenerate operational voltage limits `[9/10, 11/10]`, `lMax = 10`,
and two competing aggregators submitting bids `(pBid 0 = 1/4, priceBid 0 = 20)` and
`(pBid 1 = 1/2, priceBid 1 = 10)` (total bid `3/4` strictly exceeding the feeder's CIA hosting
capacity `1/2`), the allocation `alloc 0 = 1/4` (full bid of Aggregator 0) and `alloc 1 = 1/4`
(strict partial curtailment `0 < 1/4 < 1/2` of Aggregator 1) with `lLb = 0`, `lUb = 1` jointly
satisfies:
1. `IsP2SoundNonnegFeasible` (and `IsP2NonnegFeasible`),
2. global optimality over **all** `IsP2NonnegFeasible` (and `IsP2SoundNonnegFeasible`) solutions,
3. strict price ordering `priceBid 1 0 < priceBid 0 0` and strict partial lower-tier allocation
   `0 < alloc 1 0 < pBid 1 0`, while Step 1 zero slack is infeasible (`s* > 0`). -/
theorem congested_p2_price_prioritization_witness :
    let lim : RadialNetwork.NetworkLimits 1 :=
      ⟨fun _ ↦ (9 : ℝ) / 10, fun _ ↦ (11 : ℝ) / 10, fun _ ↦ 0, fun _ ↦ 10,
       fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
    let mkt : AggregatorMarket 1 2 :=
      ⟨fun m _ ↦ match m with | 0 => (1 : ℝ) / 4 | 1 => (1 : ℝ) / 2,
       fun m _ ↦ by fin_cases m <;> norm_num,
       fun m _ ↦ match m with | 0 => 20 | 1 => 10,
       fun _ ↦ 0, fun _ ↦ 0⟩
    let x0 : Fin 1 → NominalBranchPoint := fun _ ↦ ⟨0, 0, 1, by norm_num⟩
    let alloc : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ) / 4
    let lUb : Fin 1 → ℝ := fun _ ↦ 1
    mkt.IsP2SoundNonnegFeasible twoNodeFeeder lim x0 alloc 0 lUb ∧
    (∀ alloc' lLb' lUb', mkt.IsP2NonnegFeasible twoNodeFeeder lim x0 alloc' lLb' lUb' →
      mkt.p2Objective alloc' ≤ mkt.p2Objective alloc) ∧
    mkt.priceBid 1 0 < mkt.priceBid 0 0 ∧
    0 < alloc 1 0 ∧
    alloc 1 0 < mkt.pBid 1 0 ∧
    alloc 0 0 = mkt.pBid 0 0 ∧
    (∀ lLb' lUb', ¬ mkt.IsP1Feasible twoNodeFeeder lim x0 0 lLb' lUb') := by
  intro lim mkt x0 alloc lUb
  have hx0 : x0 = fun _ ↦ flatNominalPoint := funext fun _ ↦ flatNominalPoint_def.symm
  have hpinj : mkt.p2NetInjection alloc = fun _ ↦ (1 : ℝ) / 2 := by
    ext i; fin_cases i
    simp [AggregatorMarket.p2NetInjection_def, AggregatorMarket.nodalAllocation_def, alloc, mkt]
    norm_num
  have hcia : twoNodeFeeder.IsCIASoundFeasible x0 (fun _ ↦ (1 : ℝ) / 2) 0 0 lUb := by
    rw [hx0]
    exact twoNodeFeeder_ciaSound_const_zero (by norm_num) (by norm_num)
  have hfeas : mkt.IsP2SoundNonnegFeasible twoNodeFeeder lim x0 alloc 0 lUb := by
    rw [AggregatorMarket.isP2SoundNonnegFeasible_iff, AggregatorMarket.isP2SoundFeasible_iff]
    refine ⟨⟨fun m i ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun m i ↦ ?_⟩
    · fin_cases m <;> fin_cases i <;> norm_num [alloc, mkt]
    · have hq : mkt.q = 0 := rfl
      simpa only [hpinj, hq] using hcia
    · fin_cases i
      simp only [Fin.zero_eta]
      have hq : mkt.q = 0 := rfl
      rw [hpinj, hq, twoNodeFeeder_ciaLowerV_zero, twoNodeFeeder_ciaUpperV_zero]
      change (9 : ℝ) / 10 ≤ _ ∧ _ ≤ (11 : ℝ) / 10
      constructor <;> norm_num [lUb]
    · fin_cases j; norm_num [lUb, lim]
    · fin_cases m <;> fin_cases i <;> norm_num [alloc]
  refine ⟨hfeas, ?_, by norm_num [mkt], by norm_num [alloc], by norm_num [alloc, mkt],
    by norm_num [alloc, mkt], ?_⟩
  · intro alloc' lLb' lUb' hnn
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
    have ha0_le : alloc' 0 0 ≤ (1 : ℝ) / 4 := hnn.1.1 0 0
    simp only [AggregatorMarket.p2Objective_def, Fin.sum_univ_two, Fin.sum_univ_one, alloc, mkt]
    linarith
  · intro lLb' lUb' hp1
    rw [AggregatorMarket.isP1Feasible_iff, RadialNetwork.isCIAFeasible_iff] at hp1
    have hlb0 : lLb' 0 = 0 := by
      have h := (hp1.1 0).2
      rw [hx0, twoNodeFeeder_ciaLowerCurrentRHS_zero] at h
      exact h
    have hVhi_le : twoNodeFeeder.ciaUpperV (mkt.p1NetInjection 0) mkt.q lLb' lUb' 0 ≤
        (11 : ℝ) / 10 := (hp1.2.1 0).2
    have hq : mkt.q = 0 := rfl
    have hp1_val : mkt.p1NetInjection 0 0 = (3 : ℝ) / 4 := by
      simp [AggregatorMarket.p1NetInjection_def, AggregatorMarket.totalBidAtNode_def,
        Fin.sum_univ_two, mkt]
      norm_num
    rw [hq, twoNodeFeeder_ciaUpperV_zero, hlb0, hp1_val] at hVhi_le
    norm_num at hVhi_le

/-- **Non-vacuity witness for Brouwer fixed-point exact nonlinear *DistFlow* existence**:
on `fourNodeBranchingFeeder` with `fourNodeLimits`, `fourNodeMarket`, and `dPlus = 1/100 > 0`,
the CIA lower voltage envelope strictly exceeds `v⁰ = 1`, yielding unconditional existence of
exact nonlinear AC *DistFlow* solutions for `(NLP)` at `s = 0`, deterministic `(P2)`, and
robust `(ROB-P2)` under `dPlus`. -/
theorem fourNode_exact_distFlow_existence_witness :
    let dPlus : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 100
    (∃ v P Q l, fourNodeBranchingFeeder.IsNLPFeasible fourNodeLimits
      fourNodeMarket.totalBidAtNode fourNodeMarket.pLoad fourNodeMarket.q 0 v P Q l) ∧
    (∃ v P Q l, fourNodeBranchingFeeder.IsDistFlowSolution
        (fourNodeMarket.p2NetInjection fourNodeMarket.pBid) fourNodeMarket.q v P Q l ∧
      (∀ i, fourNodeLimits.vMin i ≤ v i ∧ v i ≤ fourNodeLimits.vMax i) ∧
      (∀ j, fourNodeLimits.lMin j ≤ l j ∧ l j ≤ fourNodeLimits.lMax j)) ∧
    (∃ v P Q l, fourNodeBranchingFeeder.IsDistFlowSolution
        (AggregatorMarket.nodalAllocation fourNodeMarket.pBid -
          fourNodeMarket.pLoad + dPlus) fourNodeMarket.q v P Q l ∧
      (∀ i, fourNodeLimits.vMin i ≤ v i ∧ v i ≤ fourNodeLimits.vMax i) ∧
      (∀ j, fourNodeLimits.lMin j ≤ l j ∧ l j ≤ fourNodeLimits.lMax j)) := by
  intro dPlus
  obtain ⟨_, _, hp1, hp2, _, _, _, _, hrob_p2⟩ := fourNode_joint_nonvacuity_witness
  have hVlo_const : ∀ (c : ℝ) (lUb' : Fin 3 → ℝ), (3 : ℝ) / 20 ≤ c →
      lUb' 0 = 9 / 10 → lUb' 1 = 1 / 10 → lUb' 2 = 1 / 10 → ∀ j : Fin 3,
      (1 : ℝ) ≤ fourNodeBranchingFeeder.ciaLowerV (fun _ ↦ c) 0 0 lUb' j := by
    intro c lUb' hc h0 h1 h2 j
    rw [RadialNetwork.ciaLowerV_def, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    simp only [add_zero, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      posPartMatrix_apply, fourNode_matrixMp_apply, fourNode_matrixH_apply,
      fourNodeBranchingFeeder_v0, Fin.sum_univ_three, h0, h1, h2]
    fin_cases j <;> norm_num <;> linarith
  have hlMin : ∀ j : Fin 3, fourNodeLimits.lMin j = 0 := fun _ ↦ rfl
  have hp1_inj : fourNodeMarket.p1NetInjection 0 = fun _ ↦ (3 : ℝ) / 20 := by
    ext i; simp [AggregatorMarket.p1NetInjection_def, AggregatorMarket.totalBidAtNode_def,
      Fin.sum_univ_two, fourNodeMarket]; norm_num
  have hp2_inj : fourNodeMarket.p2NetInjection fourNodeMarket.pBid = fun _ ↦ (3 : ℝ) / 20 := by
    ext i; simp [AggregatorMarket.p2NetInjection_def, AggregatorMarket.nodalAllocation_def,
      Fin.sum_univ_two, fourNodeMarket]; norm_num
  have hrob_inj : AggregatorMarket.nodalAllocation fourNodeMarket.pBid -
      fourNodeMarket.pLoad + dPlus = fun _ ↦ (4 : ℝ) / 25 := by
    ext i; simp [AggregatorMarket.nodalAllocation_def, Fin.sum_univ_two, fourNodeMarket, dPlus]
    norm_num
  have hq0 : fourNodeMarket.q = 0 := rfl
  rw [AggregatorMarket.isP2SoundNonnegFeasible_iff] at hp2
  rw [AggregatorMarket.isRobP2SoundNonnegFeasible_iff] at hrob_p2
  refine ⟨hp1.exists_isNLPFeasible fourNodeMarket hlMin ?_,
    hp2.1.exists_distFlow_admissible fourNodeMarket hlMin ?_,
    hrob_p2.1.exists_distFlow_admissible fourNodeMarket hlMin ?_⟩
  · simpa only [hp1_inj, hq0] using hVlo_const ((3 : ℝ) / 20) _ le_rfl rfl rfl rfl
  · simpa only [hp2_inj, hq0] using hVlo_const ((3 : ℝ) / 20) _ le_rfl rfl rfl rfl
  · simpa only [dPlus, hrob_inj, hq0] using hVlo_const ((4 : ℝ) / 25) _ (by norm_num) rfl rfl rfl

end

end Papers.arxiv_2207_04528
