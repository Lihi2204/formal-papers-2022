module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Koegel, Mohamed Ibrahim, Christian
   Kallies, Rolf Findeisen, "Safe Hierarchical Model Predictive Control and Planning for
   Autonomous Systems", arXiv:2203.14269 (v1), https://arxiv.org/abs/2203.14269v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14269.LowerTubeMPC
public import Papers.arxiv_2203_14269.QuadcopterDynamics
public import PaperLib.Optimization.Control.StabilizabilityHautus

import Papers.arxiv_2203_14269.QuadcopterZOH
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

/-!
# Multi-Mode Conservatism Reduction and 3D Quadcopter Closed-Loop Witness

This module formalizes Section 4 of `arXiv:2203.14269v1` and provides a
concrete, non-degenerate, jointly inhabited two-mode 10-state 3D quadcopter instance certifying
all standing assumptions of the hierarchical MPC and planning architecture using the actual
multi-rate zero-order hold (ZOH) discretization of the linearized 3D quadcopter dynamics:

1. **Multi-mode conservatism reduction (Section 1 & Section 4)**:
   - `enlargedObstacle_mono_of_contract_subset` and `not_mem_enlargedObstacle_of_contract_subset`:
     shrinking the contract error set `ℤ_slow ⊆ ℤ_fast` shrinks the enlarged obstacle region
     `𝕆 ⊕ (-C) ℤ_slow ⊆ 𝕆 ⊕ (-C) ℤ_fast`.
   - `corridor_blocked_fast_passable_slow`: in any corridor position `y` lying inside
     `𝕆 ⊕ (-C) ℤ_fast` but outside `𝕆 ⊕ (-C) ℤ_slow`, single-mode fast planning is infeasible
     while the slow operating mode satisfies the enlarged obstacle avoidance constraint.
2. **Concrete two-mode 3D quadcopter instance and joint satisfiability (Section 4)**:
   - Continuous-time 10-state 3D quadcopter matrices `(quadExampleA, quadExampleB, quadC3D)` with
     controllability certificate `isControllable_quadExample`.
   - Exact fast-rate (`T_t = 0.05 s`) ZOH discretization
     `quadDiscA = Dynamics.zohStateMat quadExampleA (1 / 20)` and
     `quadDiscB = Dynamics.zohInputMat quadExampleA quadExampleB (1 / 20)`, matching the
     slow-rate (`T_p = 0.5 s`, `M = 10`) ZOH planning dynamics via `zohStateMat_quad_plan` and
     `zohInputMat_quad_plan`, with controllability certificates `isControllable_quadDisc` and
     `isControllable_quadDisc_plan` and Schur-stabilizing state-feedback gain `quadFeedbackK`.
   - Concrete 3D polyhedral center obstacle `quadCenterBoxObstacle` (`(-1/2, 1/2)^3`), two-mode
     disturbance boxes `𝕎_slow ⊂ 𝕎_fast`, compact convex polyhedral finite-step RPI contract
     sets `ℤ_slow ⊂ ℤ_fast`, and horizon `M = 10`, `N = 2`.
   - Joint satisfiability (`quadTwoMode_joint_assumptions`) of `ValidModeFamily`, `IsRPI`,
     `IsInterSampleConsistent`, and `IsTerminalInvariant`, together with
     `quadTwoMode_corridor_mode_switch` proving that at the corridor waypoint `quadCorridorState`
     single-mode fast planning is infeasible whereas switching to the slow operating mode yields an
     obstacle-avoiding plan, and `quadTwoMode_closedLoop_safe` certifying end-to-end closed-loop
     safety for every admissible disturbance sequence `w k ∈ (quadModes 1).distSet`.

## Main declarations

- `enlargedObstacle_mono_of_contract_subset`, `not_mem_enlargedObstacle_of_contract_subset`,
  `corridor_blocked_fast_passable_slow`.
- `QuadState`, `QuadInput`, `QuadOutput`, `quadExampleA`, `quadExampleB`,
  `isControllable_quadExample`.
- `quadCenterBoxObstacle`, `quadObstacleSet`, `quadDiscA`, `quadDiscB`,
  `isControllable_quadDisc`, `isControllable_quadDisc_plan`, `quadFeedbackK`,
  `quadFeedbackK_isSchurStable`, `quadModes`, `quadContracts`,
  `quadTwoMode_joint_assumptions`, `quadTwoMode_corridor_mode_switch`,
  `quadTwoMode_closedLoop_safe`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`), Sections 1, 3, and 4:
- Section 1 & Section 4, fast (`|v_x|, |v_y| ≤ 1.5`) vs. slow (`|v_x|, |v_y| ≤ 1.0`) operating
  modes and reduced conservatism: `enlargedObstacle_mono_of_contract_subset`,
  `not_mem_enlargedObstacle_of_contract_subset`, `corridor_blocked_fast_passable_slow`,
  `quadTwoMode_corridor_mode_switch`.
- Section 4, 3D quadcopter with `T_p = 0.5 s`, `T_t = 0.05 s` (`M = 10`),
  and polyhedral box obstacle: `quadExampleA`, `quadExampleB`, `isControllable_quadExample`,
  `quadCenterBoxObstacle`, `quadDiscA`, `quadDiscB`, `isControllable_quadDisc`,
  `quadTwoMode_joint_assumptions`, `quadTwoMode_closedLoop_safe`.

## Formalization Notes

`paper.tex` Section 4 presents numerical simulations without explicit numeric parameter tables for
the quadcopter coefficients, feedback gain, obstacle coordinates, or disturbance radii; this
module instantiates the exact ZOH discretization of the 10-state linearized quadcopter model
(`quadA3D`, `quadB3D`, `quadC3D` with `T_p = 1/2`, `T_t = 1/20`, `M = 10`) with a concrete
Schur-stabilizing gain `quadFeedbackK` and finite-step polyhedral RPI contract sets.
-/

public section

open Matrix MeasureTheory
open scoped Pointwise Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_14269

/-! ### 1. Multi-mode conservatism reduction -/

section MultiModeConservatism

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

omit [DecidableEq n] in
/-- Monotonicity of enlarged obstacles with respect to contract sets: `ℤ_slow ⊆ ℤ_fast` implies
`𝕆 ⊕ (-C) ℤ_slow ⊆ 𝕆 ⊕ (-C) ℤ_fast`. -/
theorem enlargedObstacle_mono_of_contract_subset (Oset : Set (p → ℝ)) (C : Matrix p n ℝ)
    {Z_slow Z_fast : ContractSet n} (hsub : Z_slow.set ⊆ Z_fast.set) :
    Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z_slow.set) ⊆
      Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z_fast.set) :=
  Set.add_subset_add_left (Set.image_mono hsub)

omit [DecidableEq n] in
/-- Any nominal output avoiding the fast-mode enlarged obstacle `𝕆 ⊕ (-C) ℤ_fast` also avoids
the slow-mode enlarged obstacle `𝕆 ⊕ (-C) ℤ_slow` whenever `ℤ_slow ⊆ ℤ_fast`. -/
theorem not_mem_enlargedObstacle_of_contract_subset {Oset : Set (p → ℝ)} {C : Matrix p n ℝ}
    {Z_slow Z_fast : ContractSet n} (hsub : Z_slow.set ⊆ Z_fast.set) {y : p → ℝ}
    (hfast : y ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z_fast.set)) :
    y ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z_slow.set) :=
  fun hslow ↦ hfast (enlargedObstacle_mono_of_contract_subset Oset C hsub hslow)

/-- **Corridor mode-switching advantage:** If an initial state `x_init` has nominal output
`C x_init` inside the fast-mode enlarged obstacle `𝕆 ⊕ (-C) ℤ_fast` but outside the slow-mode
enlarged obstacle `𝕆 ⊕ (-C) ℤ_slow`, then no upper-layer plan starting at `x_p(0) = x_init` is
feasible in the fast mode, while the slow mode satisfies the enlarged obstacle constraint. -/
theorem corridor_blocked_fast_passable_slow {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {i_fast i_slow : Fin Nw} {x_init : n → ℝ}
    (hN : 0 < N)
    (hblocked : C *ᵥ x_init ∈ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i_fast).set))
    (hclear : C *ᵥ x_init ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i_slow).set)) :
    (∀ (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ),
      x_p 0 = x_init →
      ¬ IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_init i_fast x_p u_p) ∧
    C *ᵥ x_init ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i_slow).set) := by
  refine ⟨fun x_p u_p hx0 hfeas ↦ ?_, hclear⟩
  have hy0 := hfeas.2.2.2.2.1 0 hN
  rw [hx0] at hy0
  exact hy0 hblocked

end MultiModeConservatism

/-! ### 2. Concrete two-mode 10-state 3D quadcopter instance with ZOH discretization -/

section QuadcopterInstance

/-- 10-dimensional state index type `((p_x, v_x, θ, w_x) ⊕ (p_y, v_y, φ, w_y)) ⊕ (p_z, v_z)`
for the decoupled 3D quadcopter model. -/
abbrev QuadState := (Fin 4 ⊕ Fin 4) ⊕ Fin 2

/-- 3-dimensional control input index type `(θ_c ⊕ φ_c) ⊕ T_c` for the 3D quadcopter model. -/
abbrev QuadInput := (Fin 1 ⊕ Fin 1) ⊕ Fin 1

/-- 3-dimensional position output index type `(p_x, p_y, p_z)`. -/
abbrev QuadOutput := Fin 3

/-- Concrete continuous-time 10-state 3D quadcopter state matrix with unit aerodynamic damping and
gravity `g = 10`. -/
def quadExampleA : Matrix QuadState QuadState ℝ :=
  quadA3D 1 1 1 10 1 1 1 1

/-- Definitional expression for `quadExampleA`. -/
theorem quadExampleA_def :
    quadExampleA = quadA3D 1 1 1 10 1 1 1 1 := by rfl

/-- Concrete continuous-time 3D quadcopter input matrix with unit control effectiveness. -/
def quadExampleB : Matrix QuadState QuadInput ℝ :=
  quadB3D 1 1 1

/-- Definitional expression for `quadExampleB`. -/
theorem quadExampleB_def :
    quadExampleB = quadB3D 1 1 1 := by rfl

/-- Controllability of the concrete continuous-time 10-state 3D quadcopter model. -/
theorem isControllable_quadExample :
    Matrix.IsControllable quadExampleA quadExampleB :=
  isControllable_quad3D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Coordinate-wise symmetric box `{x | ∀ k, |x k| ≤ r k}` in `ι → ℝ`. -/
def coordBox {ι : Type*} (r : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ k : ι, |x k| ≤ r k}

/-- Membership characterization for `coordBox`. -/
lemma mem_coordBox_iff {ι : Type*} (r : ι → ℝ) (x : ι → ℝ) :
    x ∈ coordBox r ↔ ∀ k : ι, |x k| ≤ r k := Iff.rfl

private noncomputable def boxHalfSpace {ι : Type*} (k : ι) (sgn : Bool) (c : ℝ) :
    (ι → ℝ) →ᴬ[ℝ] ℝ :=
  let p : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).toContinuousAffineMap
  (if sgn then p else -p) - ContinuousAffineMap.const ℝ (ι → ℝ) c

private lemma boxHalfSpace_apply {ι : Type*} (k : ι) (sgn : Bool) (c : ℝ) (x : ι → ℝ) :
    boxHalfSpace k sgn c x = (if sgn then x k else -x k) - c := by
  simp only [boxHalfSpace, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply]
  split_ifs <;> rfl

/-- Every coordinate-wise symmetric box `coordBox r` in a finite-dimensional space is a convex
polyhedron. -/
theorem isConvexPolyhedron_coordBox {ι : Type*} [Finite ι] (r : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (coordBox r) := by
  let g : (ι × Bool) → ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun p ↦ boxHalfSpace p.1 p.2 (r p.1)
  have hset : coordBox r = {x | ∀ p, g p x ≤ 0} := by
    ext x
    simp only [mem_coordBox_iff, Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool,
      boxHalfSpace_apply, Bool.false_eq_true, ite_true, ite_false, sub_nonpos, neg_le, g]
    refine ⟨fun h k ↦ ⟨(abs_le.mp (h k)).1, (abs_le.mp (h k)).2⟩, fun h k ↦ ?_⟩
    exact abs_le.mpr ⟨(h k).1, (h k).2⟩
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every coordinate-wise symmetric box `coordBox r` is compact by Tychonoff's theorem. -/
theorem isCompact_coordBox {ι : Type*} (r : ι → ℝ) :
    IsCompact (coordBox r) := by
  have hset : coordBox r = {x : ι → ℝ | ∀ k : ι, x k ∈ Set.Icc (-r k) (r k)} := by
    ext x
    simp only [mem_coordBox_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [hset]
  exact isCompact_pi_infinite fun _ ↦ isCompact_Icc

/-- The origin belongs to `coordBox r` whenever all radii are non-negative. -/
theorem zero_mem_coordBox {ι : Type*} {r : ι → ℝ} (hr : ∀ k, 0 ≤ r k) :
    (0 : ι → ℝ) ∈ coordBox r := by
  intro k
  simp [hr k]

/-- Concrete 3D open box obstacle `(-1/2, 1/2)^3` around the origin represented via 6 half-space
constraints `E = [I₃; -I₃]` and `f = (1/2, ..., 1/2)`. -/
noncomputable def quadCenterBoxObstacle : PolytopeObstacle QuadOutput where
  q := 6
  E := Matrix.of fun (a : Fin 6) (j : Fin 3) ↦
    if a.val < 3 then (if a.val = j.val then 1 else 0)
    else (if a.val - 3 = j.val then -1 else 0)
  f := fun _ ↦ (1 / 2 : ℝ)
  bounded := by
    refine ((isCompact_coordBox (fun _ : Fin 3 ↦ (1 / 2 : ℝ))).isBounded).subset ?_
    intro y hy j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h0 := hy 0
      have h3 := hy 3
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h3
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 := hy 1
      have h4 := hy 4
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h2 := hy 2
      have h5 := hy 5
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2 h5
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Definitional face count of `quadCenterBoxObstacle`. -/
theorem quadCenterBoxObstacle_q : quadCenterBoxObstacle.q = 6 := by rfl

/-- Obstacle set `𝕆` consisting of the single 3D box obstacle `quadCenterBoxObstacle`. -/
noncomputable def quadObstacleSet : Set (QuadOutput → ℝ) :=
  obstacleSet ![quadCenterBoxObstacle]

/-- Definitional expression for `quadObstacleSet`. -/
theorem quadObstacleSet_def :
    quadObstacleSet = obstacleSet ![quadCenterBoxObstacle] := by rfl

/-- Membership characterization for `quadObstacleSet` as the open cube `(-1/2, 1/2)^3`. -/
lemma mem_quadObstacleSet_iff (y : QuadOutput → ℝ) :
    y ∈ quadObstacleSet ↔
      (-(1 / 2 : ℝ) < y 0 ∧ y 0 < (1 / 2 : ℝ)) ∧
      (-(1 / 2 : ℝ) < y 1 ∧ y 1 < (1 / 2 : ℝ)) ∧
      (-(1 / 2 : ℝ) < y 2 ∧ y 2 < (1 / 2 : ℝ)) := by
  simp only [quadObstacleSet, obstacleSet_def, Set.mem_iUnion, Fin.exists_fin_one,
    PolytopeObstacle.mem_interior_iff, Matrix.cons_val_zero, quadCenterBoxObstacle]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hy0l, hy0u⟩, ⟨hy1l, hy1u⟩, ⟨hy2l, hy2u⟩⟩ a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

/-- Actual fast-rate (`T_t = 0.05 s`) ZOH discretized 10-state 3D quadcopter state matrix
`A_d = exp((1 / 20) • quadExampleA)`. -/
noncomputable def quadDiscA : Matrix QuadState QuadState ℝ :=
  Dynamics.zohStateMat quadExampleA (1 / 20 : ℝ)

/-- Definitional expression for `quadDiscA`. -/
theorem quadDiscA_def :
    quadDiscA = Dynamics.zohStateMat quadExampleA (1 / 20 : ℝ) := by rfl

/-- Actual fast-rate (`T_t = 0.05 s`) ZOH discretized 10-state 3D quadcopter input matrix
`B_d = (∫_0^{1/20} exp(τ • quadExampleA) dτ) quadExampleB`. -/
noncomputable def quadDiscB : Matrix QuadState QuadInput ℝ :=
  Dynamics.zohInputMat quadExampleA quadExampleB (1 / 20 : ℝ)

/-- Definitional expression for `quadDiscB`. -/
theorem quadDiscB_def :
    quadDiscB = Dynamics.zohInputMat quadExampleA quadExampleB (1 / 20 : ℝ) := by rfl

private lemma quadExampleA_plan_eq :
    planStateMat quadDiscA 10 = Dynamics.zohStateMat quadExampleA (1 / 2 : ℝ) := by
  rw [planStateMat_def, quadDiscA, quadExampleA, ← zohStateMat_quad_plan]

private lemma quadExampleB_plan_eq :
    planInputMat quadDiscA quadDiscB 10 =
      Dynamics.zohInputMat quadExampleA quadExampleB (1 / 2 : ℝ) := by
  rw [planInputMat_def, quadDiscA, quadDiscB, quadExampleA, quadExampleB, ← zohInputMat_quad_plan]

/-- Controllability of the slow ZOH planning pair `(A_p, B_p)` at `T_p = 0.5 s`. -/
theorem isControllable_quadDisc_plan :
    Matrix.IsControllable (planStateMat quadDiscA 10) (planInputMat quadDiscA quadDiscB 10) := by
  rw [quadExampleA_plan_eq, quadExampleB_plan_eq]
  refine isControllable_zoh_of_isControllable (by norm_num) isControllable_quadExample ?_
  intro lam w hw hAv
  have him := quadA3D_unit_leftEig_im_lt_one lam w hw hAv
  have hpi := Real.two_le_pi
  linarith

/-- Controllability of the fast ZOH discrete-time 10-state 3D quadcopter pair
`(quadDiscA, quadDiscB)` at `T_t = 0.05 s`, derived from `isControllable_quadDisc_plan` via
Assumption 2 (`isControllable_of_isControllable_plan`). -/
theorem isControllable_quadDisc :
    Matrix.IsControllable quadDiscA quadDiscB :=
  isControllable_of_isControllable_plan isControllable_quadDisc_plan

/-! #### 2b. Stabilizing feedback gain and finite-step polyhedral RPI contracts -/

private lemma exists_schurStabilizing_quadDisc :
    ∃ K : Matrix QuadInput QuadState ℝ, (quadDiscA + quadDiscB * K).IsSchurStable := by
  have hdisk : Matrix.IsDiskStabilizable 1 quadDiscA quadDiscB :=
    isControllable_quadDisc.isDiskStabilizable one_pos
  exact Matrix.isStabilizable_iff_exists_add_mul_isSchurStable.mp
    (Matrix.isDiskStabilizable_one_iff_isStabilizable.mp hdisk)

/-- Schur-stabilizing lower-layer feedback gain `K` for the ZOH discretized 10-state 3D
quadcopter `(quadDiscA, quadDiscB)`. -/
noncomputable def quadFeedbackK : Matrix QuadInput QuadState ℝ :=
  Classical.choose exists_schurStabilizing_quadDisc

/-- Closed-loop matrix `A_d + B_d K` under `quadFeedbackK` is Schur stable. -/
theorem quadFeedbackK_isSchurStable :
    (quadDiscA + quadDiscB * quadFeedbackK).IsSchurStable :=
  Classical.choose_spec exists_schurStabilizing_quadDisc

/-- Closed-loop error propagation matrix `A_cl = quadDiscA + quadDiscB * quadFeedbackK`. -/
noncomputable def quadClosedLoopMat : Matrix QuadState QuadState ℝ :=
  quadDiscA + quadDiscB * quadFeedbackK

/-- Definitional expression for `quadClosedLoopMat`. -/
theorem quadClosedLoopMat_def :
    quadClosedLoopMat = quadDiscA + quadDiscB * quadFeedbackK := by rfl

private lemma exists_rpiHorizon_quad :
    ∃ s : ℕ, 0 < s ∧
      ∀ i : QuadState, ∑ j : QuadState, |(quadClosedLoopMat ^ s) i j| ≤ (1 / 2 : ℝ) := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ quadClosedLoopMat ^ k) Filter.atTop (𝓝 0) :=
    quadFeedbackK_isSchurStable
  have hentry : ∀ i j : QuadState,
      ∀ᶠ k : ℕ in Filter.atTop, |(quadClosedLoopMat ^ k) i j| ≤ (1 / 20 : ℝ) := by
    intro i j
    have hij := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend) i)) j)
    obtain ⟨Nij, hNij⟩ := Metric.tendsto_atTop.mp hij (1 / 20 : ℝ) (by norm_num)
    refine Filter.eventually_atTop.mpr ⟨Nij, fun k hk ↦ ?_⟩
    simpa [Real.dist_eq] using (hNij k hk).le
  have hall : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ i j : QuadState, |(quadClosedLoopMat ^ k) i j| ≤ (1 / 20 : ℝ) :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hentry i j
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max s₀ 1, lt_of_lt_of_le one_pos (le_max_right s₀ 1), fun i ↦ ?_⟩
  have hle : ∑ j : QuadState, |(quadClosedLoopMat ^ max s₀ 1) i j| ≤
      ∑ _j : QuadState, (1 / 20 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ hs₀ (max s₀ 1) (le_max_left s₀ 1) i j
  have hcard : (Fintype.card QuadState : ℝ) = 10 := by
    norm_num [QuadState]
  calc ∑ j : QuadState, |(quadClosedLoopMat ^ max s₀ 1) i j|
      ≤ ∑ _j : QuadState, (1 / 20 : ℝ) := hle
    _ = (Fintype.card QuadState : ℝ) * (1 / 20 : ℝ) := by simp [Finset.sum_const]
    _ = (1 / 2 : ℝ) := by rw [hcard]; norm_num

private noncomputable def quadRPIHorizon : ℕ :=
  Classical.choose exists_rpiHorizon_quad

private lemma quadRPIHorizon_pos : 0 < quadRPIHorizon :=
  (Classical.choose_spec exists_rpiHorizon_quad).1

private lemma quadRPIHorizon_row_sum_le (i : QuadState) :
    ∑ j : QuadState, |(quadClosedLoopMat ^ quadRPIHorizon) i j| ≤ (1 / 2 : ℝ) :=
  (Classical.choose_spec exists_rpiHorizon_quad).2 i

private noncomputable def matRowL1Norm {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ ∑ j : κ, |M i j|

private lemma row_sum_le_matRowL1Norm {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (i : ι) :
    ∑ j : κ, |M i j| ≤ matRowL1Norm M :=
  Finset.le_sup' (f := fun i : ι ↦ ∑ j : κ, |M i j|) (Finset.mem_univ i)

private lemma matRowL1Norm_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : 0 ≤ matRowL1Norm M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (row_sum_le_matRowL1Norm M i)

private lemma matRowL1Norm_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    matRowL1Norm (1 : Matrix ι ι ℝ) = 1 := by
  have hrow : ∀ x : ι, ∑ j : ι, |(1 : Matrix ι ι ℝ) x j| = 1 := fun x ↦ by
    simp [Matrix.one_apply, apply_ite abs]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ (hrow x).le) ?_
  obtain ⟨x⟩ := ‹Nonempty ι›
  simpa [hrow x] using row_sum_le_matRowL1Norm (1 : Matrix ι ι ℝ) x

private lemma abs_mulVec_le_matRowL1Norm_of_nonempty {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (M : Matrix ι κ ℝ) (v : κ → ℝ) {B : ℝ}
    (hv : ∀ j : κ, |v j| ≤ B) (i : ι) :
    |(M *ᵥ v) i| ≤ matRowL1Norm M * B := by
  have hB : 0 ≤ B := (abs_nonneg (v (Classical.arbitrary κ))).trans (hv _)
  have h1 : |(M *ᵥ v) i| ≤ ∑ j : κ, |M i j| * |v j| := by
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : κ, M i j * v j|
        ≤ ∑ j : κ, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : κ, |M i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
  have h2 : ∑ j : κ, |M i j| * |v j| ≤ ∑ j : κ, |M i j| * B :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  rw [← Finset.sum_mul] at h2
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (row_sum_le_matRowL1Norm M i) hB))

private noncomputable def quadSumNorm : ℝ :=
  ∑ k ∈ Finset.range quadRPIHorizon, matRowL1Norm (quadClosedLoopMat ^ k)

private noncomputable def quadMaxNorm : ℝ :=
  Finset.univ.sup' ⟨⟨0, quadRPIHorizon_pos⟩, Finset.mem_univ _⟩ fun j : Fin quadRPIHorizon ↦
    matRowL1Norm (quadClosedLoopMat ^ j.val)

private lemma quadSumNorm_ge_one : 1 ≤ quadSumNorm := by
  unfold quadSumNorm
  have h0 : (0 : ℕ) ∈ Finset.range quadRPIHorizon := Finset.mem_range.mpr quadRPIHorizon_pos
  have hsingle := Finset.single_le_sum (f := fun k ↦ matRowL1Norm (quadClosedLoopMat ^ k))
    (fun k _ ↦ matRowL1Norm_nonneg _) h0
  simpa [pow_zero, matRowL1Norm_one] using hsingle

private lemma quadMaxNorm_ge_one : 1 ≤ quadMaxNorm := by
  unfold quadMaxNorm
  have h0 := Finset.le_sup'
    (f := fun j : Fin quadRPIHorizon ↦ matRowL1Norm (quadClosedLoopMat ^ j.val))
    (Finset.mem_univ (⟨0, quadRPIHorizon_pos⟩ : Fin quadRPIHorizon))
  simpa [pow_zero, matRowL1Norm_one] using h0

private noncomputable def quadRPIRadius (δ : ℝ) (j : ℕ) : ℝ :=
  δ * (quadSumNorm + ∑ k ∈ Finset.Ico j quadRPIHorizon, matRowL1Norm (quadClosedLoopMat ^ k))

private lemma quadRPIRadius_zero (δ : ℝ) :
    quadRPIRadius δ 0 = 2 * δ * quadSumNorm := by
  simp only [quadRPIRadius, quadSumNorm, Nat.Ico_zero_eq_range]
  ring

private lemma quadRPIRadius_succ {δ : ℝ} (j : ℕ) (hj : j < quadRPIHorizon) :
    quadRPIRadius δ j =
      quadRPIRadius δ (j + 1) + δ * matRowL1Norm (quadClosedLoopMat ^ j) := by
  unfold quadRPIRadius
  rw [Finset.sum_eq_sum_Ico_succ_bot hj]
  ring

private lemma quadRPIRadius_last {δ : ℝ} :
    quadRPIRadius δ (quadRPIHorizon - 1) =
      (1 / 2 : ℝ) * quadRPIRadius δ 0 +
        δ * matRowL1Norm (quadClosedLoopMat ^ (quadRPIHorizon - 1)) := by
  rw [quadRPIRadius_zero]
  unfold quadRPIRadius
  have hIco : Finset.Ico (quadRPIHorizon - 1) quadRPIHorizon = {quadRPIHorizon - 1} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    have hp := quadRPIHorizon_pos
    omega
  rw [hIco, Finset.sum_singleton]
  ring

private lemma quadRPIRadius_ge_sum {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    δ * quadSumNorm ≤ quadRPIRadius δ j := by
  unfold quadRPIRadius
  have hnn : 0 ≤ ∑ k ∈ Finset.Ico j quadRPIHorizon, matRowL1Norm (quadClosedLoopMat ^ k) :=
    Finset.sum_nonneg fun _ _ ↦ matRowL1Norm_nonneg _
  nlinarith

/-- Compact convex polyhedral RPI contract set `ℤ(δ)` constructed from `quadRPIHorizon` steps
of `quadClosedLoopMat`:
`{z | ∀ j < quadRPIHorizon, ∀ i, |((A_cl ^ j) *ᵥ z) i| ≤ quadRPIRadius δ j}`. -/
def quadContractPoly (δ : ℝ) : Set (QuadState → ℝ) :=
  {z | ∀ (j : Fin quadRPIHorizon) (i : QuadState),
    |((quadClosedLoopMat ^ j.val) *ᵥ z) i| ≤ quadRPIRadius δ j.val}

private noncomputable def rpiHalfSpace (j : Fin quadRPIHorizon) (i : QuadState) (sgn : Bool)
    (c : ℝ) : (QuadState → ℝ) →ᴬ[ℝ] ℝ :=
  let lin : (QuadState → ℝ) →L[ℝ] (QuadState → ℝ) :=
    (quadClosedLoopMat ^ j.val).mulVecLin.toContinuousLinearMap
  let proj : (QuadState → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : QuadState ↦ ℝ) i
  let f : (QuadState → ℝ) →ᴬ[ℝ] ℝ := (proj.comp lin).toContinuousAffineMap
  (if sgn then f else -f) - ContinuousAffineMap.const ℝ (QuadState → ℝ) c

private lemma rpiHalfSpace_apply (j : Fin quadRPIHorizon) (i : QuadState) (sgn : Bool) (c : ℝ)
    (z : QuadState → ℝ) :
    rpiHalfSpace j i sgn c z =
      (if sgn then ((quadClosedLoopMat ^ j.val) *ᵥ z) i
        else -((quadClosedLoopMat ^ j.val) *ᵥ z) i) - c := by
  simp only [rpiHalfSpace, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply]
  split_ifs <;> rfl

/-- For every `δ : ℝ`, `quadContractPoly δ` is a convex polyhedron. -/
theorem isConvexPolyhedron_quadContractPoly (δ : ℝ) :
    TauCeti.IsConvexPolyhedron (quadContractPoly δ) := by
  let g : (Fin quadRPIHorizon × QuadState × Bool) → ((QuadState → ℝ) →ᴬ[ℝ] ℝ) :=
    fun p ↦ rpiHalfSpace p.1 p.2.1 p.2.2 (quadRPIRadius δ p.1.val)
  have hset : quadContractPoly δ = {z | ∀ p, g p z ≤ 0} := by
    ext z
    simp only [quadContractPoly, Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool,
      rpiHalfSpace_apply, Bool.false_eq_true, ite_true, ite_false, sub_nonpos, g]
    refine ⟨fun h j i ↦ ⟨neg_le.mp (abs_le.mp (h j i)).1, (abs_le.mp (h j i)).2⟩, fun h j i ↦ ?_⟩
    exact abs_le.mpr ⟨neg_le.mp (h j i).1, (h j i).2⟩
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- For every `δ : ℝ`, `quadContractPoly δ` is compact. -/
theorem isCompact_quadContractPoly (δ : ℝ) :
    IsCompact (quadContractPoly δ) := by
  have hclosed : IsClosed (quadContractPoly δ) := by
    have hset : quadContractPoly δ =
        ⋂ (j : Fin quadRPIHorizon) (i : QuadState),
          {z | |((quadClosedLoopMat ^ j.val) *ᵥ z) i| ≤ quadRPIRadius δ j.val} := by
      ext z; simp [quadContractPoly]
    rw [hset]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ ?_
    have hcont : Continuous fun z : QuadState → ℝ ↦
        |((quadClosedLoopMat ^ j.val) *ᵥ z) i| := by
      let lin : (QuadState → ℝ) →L[ℝ] (QuadState → ℝ) :=
        (quadClosedLoopMat ^ j.val).mulVecLin.toContinuousLinearMap
      let proj : (QuadState → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : QuadState ↦ ℝ) i
      exact (proj.comp lin).continuous.abs
    exact isClosed_Iic.preimage hcont
  have hsub : quadContractPoly δ ⊆ coordBox (fun _ ↦ quadRPIRadius δ 0) := by
    intro z hz i
    have h0 := hz ⟨0, quadRPIHorizon_pos⟩ i
    simpa [pow_zero, Matrix.one_mulVec] using h0
  exact (isCompact_coordBox _).of_isClosed_subset hclosed hsub

/-- Zero belongs to `quadContractPoly δ` whenever `0 ≤ δ`. -/
theorem zero_mem_quadContractPoly {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : QuadState → ℝ) ∈ quadContractPoly δ := by
  intro j i
  simp only [Matrix.mulVec_zero, Pi.zero_apply, abs_zero]
  exact (mul_nonneg hδ (by linarith [quadSumNorm_ge_one])).trans (quadRPIRadius_ge_sum hδ j.val)

private lemma isRPI_quadContractPoly (δ : ℝ) :
    IsRPI quadDiscA quadDiscB quadFeedbackK
      (coordBox (fun _ ↦ δ)) (quadContractPoly δ) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, w, hw, rfl⟩ j i
  change |(quadClosedLoopMat ^ j.val *ᵥ (quadClosedLoopMat *ᵥ z + w)) i| ≤
    quadRPIRadius δ j.val
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
  have htri :
      |((quadClosedLoopMat ^ (j.val + 1)) *ᵥ z) i + ((quadClosedLoopMat ^ j.val) *ᵥ w) i| ≤
        |((quadClosedLoopMat ^ (j.val + 1)) *ᵥ z) i| +
          |((quadClosedLoopMat ^ j.val) *ᵥ w) i| := abs_add_le _ _
  have hw_bound :
      |((quadClosedLoopMat ^ j.val) *ᵥ w) i| ≤ δ * matRowL1Norm (quadClosedLoopMat ^ j.val) := by
    rw [mul_comm]
    exact abs_mulVec_le_matRowL1Norm_of_nonempty (quadClosedLoopMat ^ j.val) w hw i
  by_cases hj : j.val + 1 < quadRPIHorizon
  · have hz_bound :
        |((quadClosedLoopMat ^ (j.val + 1)) *ᵥ z) i| ≤ quadRPIRadius δ (j.val + 1) :=
      hz ⟨j.val + 1, hj⟩ i
    have hsum_eq := quadRPIRadius_succ (δ := δ) j.val j.isLt
    rw [Pi.add_apply]
    linarith
  · have hj_last : j.val = quadRPIHorizon - 1 := by
      have := j.isLt
      omega
    have hpow_split :
        (quadClosedLoopMat ^ (j.val + 1)) *ᵥ z =
          (quadClosedLoopMat ^ quadRPIHorizon) *ᵥ z := by
      have : j.val + 1 = quadRPIHorizon := by omega
      rw [this]
    have hz0 : ∀ k : QuadState, |z k| ≤ quadRPIRadius δ 0 := by
      intro k
      simpa [pow_zero, Matrix.one_mulVec] using hz ⟨0, quadRPIHorizon_pos⟩ k
    have hz_s :
        |((quadClosedLoopMat ^ quadRPIHorizon) *ᵥ z) i| ≤
          (1 / 2 : ℝ) * quadRPIRadius δ 0 := by
      have hL1 : matRowL1Norm (quadClosedLoopMat ^ quadRPIHorizon) ≤ (1 / 2 : ℝ) :=
        Finset.sup'_le _ _ fun r _ ↦ quadRPIHorizon_row_sum_le r
      have hmul := abs_mulVec_le_matRowL1Norm_of_nonempty
        (quadClosedLoopMat ^ quadRPIHorizon) z hz0 i
      have hr0_nn : 0 ≤ quadRPIRadius δ 0 := (abs_nonneg (z (Sum.inr 0))).trans (hz0 _)
      exact hmul.trans (mul_le_mul_of_nonneg_right hL1 hr0_nn)
    have hrad_last :
        quadRPIRadius δ j.val =
          (1 / 2 : ℝ) * quadRPIRadius δ 0 + δ * matRowL1Norm (quadClosedLoopMat ^ j.val) := by
      simpa [hj_last] using (quadRPIRadius_last (δ := δ))
    rw [hpow_split] at htri
    rw [Pi.add_apply, hpow_split]
    linarith

private lemma quadContractPoly_subset_coordBox (δ : ℝ) :
    quadContractPoly δ ⊆ coordBox (fun _ ↦ 2 * δ * quadSumNorm) := by
  intro z hz i
  have h0 := hz ⟨0, quadRPIHorizon_pos⟩ i
  simpa [pow_zero, Matrix.one_mulVec, quadRPIRadius_zero] using h0

private lemma coordBox_subset_quadContractPoly {δ : ℝ} (hδ : 0 ≤ δ) :
    coordBox (fun _ ↦ δ * quadSumNorm / quadMaxNorm) ⊆ quadContractPoly δ := by
  intro z hz j i
  have hmul := abs_mulVec_le_matRowL1Norm_of_nonempty (quadClosedLoopMat ^ j.val) z hz i
  have hmax : matRowL1Norm (quadClosedLoopMat ^ j.val) ≤ quadMaxNorm := by
    rw [quadMaxNorm]
    exact Finset.le_sup'
      (f := fun k : Fin quadRPIHorizon ↦ matRowL1Norm (quadClosedLoopMat ^ k.val))
      (Finset.mem_univ j)
  have hpos_max : 0 < quadMaxNorm := lt_of_lt_of_le one_pos quadMaxNorm_ge_one
  have hnn : 0 ≤ δ * quadSumNorm / quadMaxNorm :=
    div_nonneg (mul_nonneg hδ (by linarith [quadSumNorm_ge_one])) hpos_max.le
  have hle_prod :
      matRowL1Norm (quadClosedLoopMat ^ j.val) * (δ * quadSumNorm / quadMaxNorm) ≤
        quadMaxNorm * (δ * quadSumNorm / quadMaxNorm) :=
    mul_le_mul_of_nonneg_right hmax hnn
  have hcancel : quadMaxNorm * (δ * quadSumNorm / quadMaxNorm) = δ * quadSumNorm := by
    field_simp [hpos_max.ne']
  exact hmul.trans (hle_prod.trans (hcancel.le.trans (quadRPIRadius_ge_sum hδ j.val)))

private noncomputable def quadFeedbackKNorm : ℝ :=
  matRowL1Norm quadFeedbackK

private noncomputable def quadDeltaFast : ℝ :=
  min (1 / (8 * quadSumNorm)) (Real.pi / (8 * (quadFeedbackKNorm + 1) * quadSumNorm))

private lemma quadDeltaFast_pos : 0 < quadDeltaFast := by
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  have hK : 0 < quadFeedbackKNorm + 1 := by
    unfold quadFeedbackKNorm
    linarith [matRowL1Norm_nonneg quadFeedbackK]
  exact lt_min (by positivity) (div_pos Real.pi_pos (by positivity))

private noncomputable def quadRhoFast : ℝ :=
  quadDeltaFast * quadSumNorm / quadMaxNorm

private lemma quadRhoFast_pos : 0 < quadRhoFast := by
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  have hM : 0 < quadMaxNorm := lt_of_lt_of_le one_pos quadMaxNorm_ge_one
  exact div_pos (mul_pos quadDeltaFast_pos hS) hM

private lemma quadRhoFast_le_one_eighth : quadRhoFast ≤ 1 / 8 := by
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  have hM : 1 ≤ quadMaxNorm := quadMaxNorm_ge_one
  have h1 : quadDeltaFast ≤ 1 / (8 * quadSumNorm) := min_le_left _ _
  have h2 : quadDeltaFast * quadSumNorm ≤ 1 / 8 := by
    calc quadDeltaFast * quadSumNorm ≤ (1 / (8 * quadSumNorm)) * quadSumNorm :=
          mul_le_mul_of_nonneg_right h1 hS.le
      _ = 1 / 8 := by field_simp [hS.ne']
  exact (div_le_self (mul_nonneg quadDeltaFast_pos.le hS.le) hM).trans h2

private noncomputable def quadDeltaSlow : ℝ :=
  quadRhoFast / (8 * quadSumNorm)

private lemma quadDeltaSlow_pos : 0 < quadDeltaSlow := by
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  exact div_pos quadRhoFast_pos (by positivity)

private lemma quadDeltaSlow_lt_quadDeltaFast : quadDeltaSlow < quadDeltaFast := by
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  have hM : 1 ≤ quadMaxNorm := quadMaxNorm_ge_one
  have h1 : quadDeltaSlow = quadDeltaFast / (8 * quadMaxNorm) := by
    unfold quadDeltaSlow quadRhoFast
    field_simp [hS.ne', (lt_of_lt_of_le one_pos hM).ne']
  rw [h1]
  have hgt : 1 < 8 * quadMaxNorm := by linarith
  exact div_lt_self quadDeltaFast_pos hgt

/-- Coordinate-wise radii `(8δ, 3δ, 2δ, δ, 8δ, 3δ, 2δ, δ, 8δ, 3δ)` of a box tube
for disturbance bound `δ`. -/
def tubeRadii (δ : ℝ) : QuadState → ℝ
  | Sum.inl (Sum.inl 0) => 8 * δ
  | Sum.inl (Sum.inl 1) => 3 * δ
  | Sum.inl (Sum.inl 2) => 2 * δ
  | Sum.inl (Sum.inl 3) => δ
  | Sum.inl (Sum.inr 0) => 8 * δ
  | Sum.inl (Sum.inr 1) => 3 * δ
  | Sum.inl (Sum.inr 2) => 2 * δ
  | Sum.inl (Sum.inr 3) => δ
  | Sum.inr 0 => 8 * δ
  | Sum.inr 1 => 3 * δ

/-- All coordinate radii in `tubeRadii δ` are non-negative whenever `0 ≤ δ`. -/
theorem tubeRadii_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (k : QuadState) : 0 ≤ tubeRadii δ k := by
  rcases k with (i | i) | i <;> fin_cases i <;> simp [tubeRadii] <;> linarith

/-- Operating mode of the 3D quadcopter with horizontal velocity bound `vBound`, uniform
disturbance box `[-δ, δ]^10`, and compact convex polyhedral RPI contract set. -/
noncomputable def quadDistMode (vBound δ : ℝ) :
    OperatingMode QuadState QuadInput where
  stateSet := quadStateSet vBound
  inputSet := quadInputSet
  distSet := coordBox (fun _ ↦ δ)
  stateSet_poly := isConvexPolyhedron_quadStateSet vBound
  inputSet_poly := isConvexPolyhedron_quadInputSet
  distSet_poly := isConvexPolyhedron_coordBox _
  distSet_compact := isCompact_coordBox _

/-- State constraint set of `quadDistMode vBound δ`. -/
theorem quadDistMode_stateSet (vBound δ : ℝ) :
    (quadDistMode vBound δ).stateSet = quadStateSet vBound := by rfl

/-- Input constraint set of `quadDistMode vBound δ`. -/
theorem quadDistMode_inputSet (vBound δ : ℝ) :
    (quadDistMode vBound δ).inputSet = quadInputSet := by rfl

/-- Disturbance bound set of `quadDistMode vBound δ`. -/
theorem quadDistMode_distSet (vBound δ : ℝ) :
    (quadDistMode vBound δ).distSet = coordBox (fun _ ↦ δ) := by rfl

/-- Precision contract set `ℤ` for the 3D quadcopter corresponding to disturbance radius `δ`. -/
noncomputable def quadContractBox (δ : ℝ) : ContractSet QuadState where
  set := quadContractPoly δ
  poly := isConvexPolyhedron_quadContractPoly δ
  compact := isCompact_quadContractPoly δ

/-- Underlying set of `quadContractBox δ`. -/
theorem quadContractBox_set (δ : ℝ) :
    (quadContractBox δ).set = quadContractPoly δ := by rfl

/-- Two operating modes for the 3D quadcopter: mode `0` is fast (`|v_x|, |v_y| ≤ 3/2`,
disturbance bound `quadDeltaFast`) and mode `1` is slow (`|v_x|, |v_y| ≤ 1`, disturbance bound
`quadDeltaSlow`). -/
noncomputable def quadModes : Fin 2 → OperatingMode QuadState QuadInput
  | ⟨0, _⟩ => quadDistMode (3 / 2) quadDeltaFast
  | ⟨1, _⟩ => quadDistMode 1 quadDeltaSlow

/-- Fast mode `0` state constraint set `|v_x|, |v_y| ≤ 3/2`. -/
theorem quadModes_zero_stateSet :
    (quadModes 0).stateSet = quadStateSet (3 / 2) := by rfl

/-- Slow mode `1` state constraint set `|v_x|, |v_y| ≤ 1`. -/
theorem quadModes_one_stateSet :
    (quadModes 1).stateSet = quadStateSet 1 := by rfl

/-- Input constraint set shared by both quadcopter operating modes. -/
theorem quadModes_inputSet (i : Fin 2) :
    (quadModes i).inputSet = quadInputSet := by
  fin_cases i <;> rfl

/-- Corresponding finite-step polyhedral RPI precision contract sets `ℤ_0` (fast) and
`ℤ_1` (slow). -/
noncomputable def quadContracts : Fin 2 → ContractSet QuadState
  | ⟨0, _⟩ => quadContractBox quadDeltaFast
  | ⟨1, _⟩ => quadContractBox quadDeltaSlow

/-- Origin membership in the concrete 2-mode precision contracts `quadContracts i`. -/
lemma quadContracts_zero_mem (i : Fin 2) :
    (0 : QuadState → ℝ) ∈ (quadContracts i).set := by
  fin_cases i
  · exact zero_mem_quadContractPoly quadDeltaFast_pos.le
  · exact zero_mem_quadContractPoly quadDeltaSlow_pos.le

/-- Origin membership in the concrete 2-mode disturbance sets `(quadModes i).distSet`. -/
theorem zero_mem_quadModes_distSet (i : Fin 2) :
    (0 : QuadState → ℝ) ∈ (quadModes i).distSet := by
  fin_cases i
  · exact zero_mem_coordBox fun _ ↦ quadDeltaFast_pos.le
  · exact zero_mem_coordBox fun _ ↦ quadDeltaSlow_pos.le

/-- Non-degeneracy of `(quadModes i).distSet`: each mode admits a nonzero disturbance vector. -/
theorem exists_nonzero_distSet_quadModes (i : Fin 2) :
    ∃ w₀ ∈ (quadModes i).distSet, w₀ ≠ 0 := by
  fin_cases i
  · refine ⟨fun _ ↦ quadDeltaFast, ?_, fun h ↦ quadDeltaFast_pos.ne' (congrFun h (Sum.inr 0))⟩
    intro _
    exact le_of_eq (abs_of_pos quadDeltaFast_pos)
  · refine ⟨fun _ ↦ quadDeltaSlow, ?_, fun h ↦ quadDeltaSlow_pos.ne' (congrFun h (Sum.inr 0))⟩
    intro _
    exact le_of_eq (abs_of_pos quadDeltaSlow_pos)

/-- Corridor hovering state `x_way = (1/2 + quadRhoFast/2, 0, ..., 0)` beside the obstacle
`(-1/2, 1/2)^3`: an exact equilibrium of `(quadDiscA, quadDiscB)` under `quadCorridorInput = 0`. -/
noncomputable def quadCorridorState : QuadState → ℝ
  | Sum.inl (Sum.inl 0) => 1 / 2 + quadRhoFast / 2
  | _ => 0

/-- The corridor hover state `quadCorridorState` lies strictly outside the center obstacle
`(-1/2, 1/2)^3` along `p_x`. -/
theorem quadCorridorState_pos_x :
    (1 / 2 : ℝ) < quadCorridorState (Sum.inl (Sum.inl 0)) := by
  simp only [quadCorridorState]
  linarith [quadRhoFast_pos]

/-- All coordinates of `quadCorridorState` other than `p_x` are zero. -/
theorem quadCorridorState_non_x {k : QuadState} (hk : k ≠ Sum.inl (Sum.inl 0)) :
    quadCorridorState k = 0 := by
  rcases k with (i | i) | i
  · fin_cases i
    · exact absurd rfl hk
    · rfl
    · rfl
    · rfl
  · rfl
  · rfl

/-- Equilibrium hover control input `u_eq = 0` maintaining `quadCorridorState`. -/
def quadCorridorInput : QuadInput → ℝ := 0

/-- Semantic equality `quadCorridorInput = 0`. -/
theorem quadCorridorInput_eq_zero : quadCorridorInput = 0 := by
  unfold quadCorridorInput
  rfl

private lemma quadExampleA_mulVec_corridor :
    quadExampleA *ᵥ quadCorridorState = 0 := by
  rw [quadExampleA, quadA3D_def]
  ext k
  rcases k with (i | i) | i <;> fin_cases i <;>
    simp [quadCorridorState, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four]

/-- `quadCorridorState` is an exact equilibrium of `(quadDiscA, quadDiscB)` under
`quadCorridorInput = 0`. -/
theorem quadDisc_corridor_eq :
    quadDiscA *ᵥ quadCorridorState + quadDiscB *ᵥ quadCorridorInput = quadCorridorState := by
  have heq := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt
    (A := quadExampleA) (B := quadExampleB) (x := fun _ : ℝ ↦ quadCorridorState)
    (u := quadCorridorInput) (a := (0 : ℝ)) (b := (1 / 20 : ℝ)) (by norm_num)
    continuous_const.continuousOn (fun t _ ↦ by
      have hd : HasDerivAt (fun _ : ℝ ↦ quadCorridorState) 0 t := hasDerivAt_const t _
      have hrhs : quadExampleA *ᵥ quadCorridorState + quadExampleB *ᵥ quadCorridorInput = 0 := by
        simp [quadExampleA_mulVec_corridor, quadCorridorInput]
      rwa [hrhs])
  simpa [quadDiscA, quadDiscB, sub_zero] using heq.symm

private lemma quadCorridor_mem_minkowskiSub (i : Fin 2) :
    quadCorridorState ∈ Set.minkowskiSub (quadModes i).stateSet (quadContracts i).set := by
  rw [Set.mem_minkowskiSub]
  intro z hz
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  have hpi : (1 / 4 : ℝ) ≤ Real.pi / 4 := by
    have := Real.two_le_pi
    linarith
  have hbox : z ∈ coordBox (fun _ ↦ (1 / 4 : ℝ)) := by
    have hz_fast : z ∈ coordBox (fun _ ↦ 2 * quadDeltaFast * quadSumNorm) := by
      fin_cases i
      · exact quadContractPoly_subset_coordBox quadDeltaFast hz
      · have hz_slow := quadContractPoly_subset_coordBox quadDeltaSlow hz
        intro k
        have hlt := quadDeltaSlow_lt_quadDeltaFast
        exact (hz_slow k).trans (by nlinarith [hS])
    have hbound : 2 * quadDeltaFast * quadSumNorm ≤ 1 / 4 := by
      have h1 : quadDeltaFast ≤ 1 / (8 * quadSumNorm) := min_le_left _ _
      calc 2 * quadDeltaFast * quadSumNorm
          ≤ 2 * (1 / (8 * quadSumNorm)) * quadSumNorm := by nlinarith [hS]
        _ = 1 / 4 := by field_simp [hS.ne']; ring
    intro k
    exact (hz_fast k).trans hbound
  have hv_bound : ∀ v : ℝ, (1 / 4 : ℝ) ≤ v →
      (∀ k, |z k| ≤ 1 / 4) → quadCorridorState + z ∈ quadStateSet v := by
    intro v hv hzk
    rw [mem_quadStateSet_iff]
    simp only [quadCorridorState, Pi.add_apply, zero_add]
    exact ⟨(hzk _).trans (by linarith), (hzk _).trans (by linarith),
      (hzk _).trans (by norm_num), (hzk _).trans hpi, (hzk _).trans hpi⟩
  fin_cases i
  · exact hv_bound (3 / 2) (by norm_num) hbox
  · exact hv_bound 1 (by norm_num) hbox

private lemma quadCorridorInput_mem_minkowskiSub (i : Fin 2) :
    quadCorridorInput ∈
      Set.minkowskiSub (quadModes i).inputSet
        ((fun z : QuadState → ℝ ↦ quadFeedbackK *ᵥ z) '' (quadContracts i).set) := by
  rw [Set.mem_minkowskiSub]
  rintro _ ⟨z, hz, rfl⟩
  have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
  have hKnn : 0 ≤ quadFeedbackKNorm := matRowL1Norm_nonneg quadFeedbackK
  have hz_fast : z ∈ coordBox (fun _ ↦ 2 * quadDeltaFast * quadSumNorm) := by
    fin_cases i
    · exact quadContractPoly_subset_coordBox quadDeltaFast hz
    · have hz_slow := quadContractPoly_subset_coordBox quadDeltaSlow hz
      intro k
      have hlt := quadDeltaSlow_lt_quadDeltaFast
      exact (hz_slow k).trans (by nlinarith [hS])
  have hKmul : ∀ k : QuadInput, |(quadFeedbackK *ᵥ z) k| ≤ Real.pi / 4 := by
    intro k
    have h1 := abs_mulVec_le_matRowL1Norm_of_nonempty quadFeedbackK z hz_fast k
    have h2 : quadDeltaFast ≤ Real.pi / (8 * (quadFeedbackKNorm + 1) * quadSumNorm) :=
      min_le_right _ _
    have h3 : quadFeedbackKNorm * (2 * quadDeltaFast * quadSumNorm) ≤ Real.pi / 4 := by
      have hle1 : 2 * quadDeltaFast * quadSumNorm ≤
          Real.pi / (4 * (quadFeedbackKNorm + 1)) := by
        calc 2 * quadDeltaFast * quadSumNorm
            ≤ 2 * (Real.pi / (8 * (quadFeedbackKNorm + 1) * quadSumNorm)) * quadSumNorm := by
              nlinarith [hS]
          _ = Real.pi / (4 * (quadFeedbackKNorm + 1)) := by
              field_simp [hS.ne', (by linarith : quadFeedbackKNorm + 1 ≠ 0)]
              ring
      have hle2 : quadFeedbackKNorm * (Real.pi / (4 * (quadFeedbackKNorm + 1))) ≤ Real.pi / 4 := by
        have hfrac : quadFeedbackKNorm / (quadFeedbackKNorm + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        calc quadFeedbackKNorm * (Real.pi / (4 * (quadFeedbackKNorm + 1)))
            = (quadFeedbackKNorm / (quadFeedbackKNorm + 1)) * (Real.pi / 4) := by
              field_simp [(by linarith : quadFeedbackKNorm + 1 ≠ 0)]
          _ ≤ 1 * (Real.pi / 4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
          _ = Real.pi / 4 := one_mul _
      exact (mul_le_mul_of_nonneg_left hle1 hKnn).trans hle2
    exact h1.trans h3
  have hmode_in : (quadModes i).inputSet = quadInputSet := by fin_cases i <;> rfl
  rw [hmode_in, mem_quadInputSet_iff]
  simp only [quadCorridorInput, zero_add]
  exact ⟨hKmul _, hKmul _⟩

/-- **Joint satisfiability of all standing hypotheses on the concrete 2-mode 3D quadcopter:**
`ValidModeFamily`, `IsRPI`, and `IsInterSampleConsistent` hold simultaneously for both modes, and
`IsTerminalInvariant` around the corridor equilibrium `{quadCorridorState}` holds for slow mode `1`
on the actual ZOH discretization `(quadDiscA, quadDiscB)`. -/
theorem quadTwoMode_joint_assumptions :
    ValidModeFamily (quadStateSet (3 / 2)) quadInputSet quadModes ∧
    (∀ i : Fin 2, IsRPI quadDiscA quadDiscB quadFeedbackK
      (quadModes i).distSet (quadContracts i).set) ∧
    (∀ i : Fin 2, IsInterSampleConsistent quadDiscA quadDiscB quadC3D quadObstacleSet 10
      (quadModes i) (quadContracts i)
      (directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
        (quadModes i) (quadContracts i))) ∧
    IsTerminalInvariant quadDiscA quadDiscB quadC3D quadFeedbackK
      quadObstacleSet 10 (quadModes 1) (quadContracts 1)
      (directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
        (quadModes 1) (quadContracts 1))
      {quadCorridorState} (fun _ ↦ quadCorridorInput) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp only
    · exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    · exact ⟨quadStateSet_one_subset_three_halves, Set.Subset.rfl⟩
  · intro i
    fin_cases i <;> dsimp only
    · exact isRPI_quadContractPoly quadDeltaFast
    · exact isRPI_quadContractPoly quadDeltaSlow
  · intro i
    exact isInterSampleConsistent_directInterSampleSet _ _ _ _ _ _ _
  · have hstep : ∀ j : ℕ,
        interSampleRef quadDiscA quadDiscB quadCorridorState quadCorridorInput j =
          quadCorridorState := by
      intro j
      induction j with
      | zero => exact interSampleRef_zero _ _ _ _
      | succ j ih =>
        rw [interSampleRef_succ, ih, quadDisc_corridor_eq]
    have hx_sub := quadCorridor_mem_minkowskiSub 1
    have hu_sub := quadCorridorInput_mem_minkowskiSub 1
    have hobs : quadC3D *ᵥ quadCorridorState ∉
        quadObstacleSet + ((fun z : QuadState → ℝ ↦ -(quadC3D *ᵥ z)) '' (quadContracts 1).set) := by
      rw [not_mem_add_neg_image_iff]
      intro z hz hmem
      have hz_box := quadContractPoly_subset_coordBox quadDeltaSlow hz
      have hz0 := hz_box (Sum.inl (Sum.inl 0))
      have hS : 0 < quadSumNorm := lt_of_lt_of_le one_pos quadSumNorm_ge_one
      have hrad : 2 * quadDeltaSlow * quadSumNorm = quadRhoFast / 4 := by
        unfold quadDeltaSlow
        field_simp [hS.ne']
        ring
      dsimp only at hz0
      rw [hrad, abs_le] at hz0
      rw [mem_quadObstacleSet_iff] at hmem
      have hx0 := hmem.1.2
      simp only [quadC3D_mulVec, Matrix.cons_val_zero, quadCorridorState, Pi.add_apply] at hx0
      have hpos := quadRhoFast_pos
      linarith
    have heq10 :
        planStateMat quadDiscA 10 *ᵥ quadCorridorState +
          planInputMat quadDiscA quadDiscB 10 *ᵥ quadCorridorInput = quadCorridorState :=
      (interSampleRef_def _ _ _ _ _).symm.trans (hstep 10)
    have hisc : (quadCorridorState, quadCorridorInput) ∈
        directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
          (quadModes 1) (quadContracts 1) := by
      intro l _ _
      have hl := hstep l
      rw [interSampleRef_def] at hl
      rw [hl]
      exact ⟨hx_sub, hobs⟩
    exact steadyStateTerminal_isTerminalInvariant heq10 hx_sub hu_sub hisc hobs

/-- **Two-mode corridor passage on the 3D quadcopter:** For any upper-layer plan starting at
`x_p 0 = quadCorridorState`, single fast-mode (`i = 0`) planning is infeasible because the enlarged
obstacle `𝕆 ⊕ (-C) ℤ_0` covers `(1/2 + quadRhoFast/2, 0, 0)`, whereas switching to the slow
mode (`i = 1`) makes the upper-layer plan feasible. -/
theorem quadTwoMode_corridor_mode_switch :
    (∀ (x_p : ℕ → QuadState → ℝ) (u_p : ℕ → QuadInput → ℝ),
      x_p 0 = quadCorridorState →
      ¬ IsUpperPlanFeasible quadDiscA quadDiscB quadC3D quadFeedbackK
        quadObstacleSet 10 2 quadModes quadContracts
        (fun i ↦ directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
          (quadModes i) (quadContracts i))
        (fun _ ↦ {quadCorridorState}) quadCorridorState 0 x_p u_p) ∧
    IsUpperPlanFeasible quadDiscA quadDiscB quadC3D quadFeedbackK
      quadObstacleSet 10 2 quadModes quadContracts
      (fun i ↦ directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
        (quadModes i) (quadContracts i))
      (fun _ ↦ {quadCorridorState}) quadCorridorState 1
      (fun _ ↦ quadCorridorState) (fun _ ↦ quadCorridorInput) := by
  obtain ⟨_, _, _, hterm1⟩ := quadTwoMode_joint_assumptions
  obtain ⟨heq10, hx_sub, hu_sub, hisc, hobs⟩ := hterm1 quadCorridorState rfl
  refine ⟨?_, ?_⟩
  · have hblocked : quadC3D *ᵥ quadCorridorState ∈
        quadObstacleSet + ((fun z : QuadState → ℝ ↦ -(quadC3D *ᵥ z)) '' (quadContracts 0).set) := by
      let z_pert : QuadState → ℝ := fun k ↦ if k = Sum.inl (Sum.inl 0) then -quadRhoFast else 0
      have hz_mem : z_pert ∈ (quadContracts 0).set := by
        have hz_box : z_pert ∈ coordBox (fun _ ↦ quadRhoFast) := by
          intro k
          by_cases hk : k = Sum.inl (Sum.inl 0)
          · subst hk
            simp [z_pert, abs_of_pos quadRhoFast_pos]
          · simp [z_pert, hk, quadRhoFast_pos.le]
        exact coordBox_subset_quadContractPoly quadDeltaFast_pos.le hz_box
      refine ⟨quadC3D *ᵥ (quadCorridorState + z_pert), ?_, -(quadC3D *ᵥ z_pert),
        ⟨z_pert, hz_mem, rfl⟩, ?_⟩
      · rw [mem_quadObstacleSet_iff]
        simp only [quadC3D_mulVec, Pi.add_apply, quadCorridorState, z_pert,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
        have hpos := quadRhoFast_pos
        have hle := quadRhoFast_le_one_eighth
        refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩⟩
      · rw [Matrix.mulVec_add]
        abel_nf
    exact (corridor_blocked_fast_passable_slow (by norm_num) hblocked hobs).1
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [sub_self]
      exact quadContracts_zero_mem 1
    · intro _ _
      exact heq10.symm
    · intro _ _
      exact hx_sub
    · intro _ _
      exact hu_sub
    · intro _ _
      exact hobs
    · intro _ _
      exact hisc

/-- **End-to-end closed-loop safety on the concrete 2-mode 3D quadcopter:** For every
admissible disturbance sequence `w k ∈ (quadModes 1).distSet`, applying the ZOH closed-loop
tube MPC feedback law starting at `quadCorridorState` in slow mode (`i = 1`) certifies recursive
feasibility, state/input constraint satisfaction, and obstacle avoidance
`quadC3D *ᵥ x k ∉ quadObstacleSet` at every step `k ≥ 0` via
`hierarchicalMPC_closedLoop_recursive_feasible_and_safe`. -/
theorem quadTwoMode_closedLoop_safe
    (w : ℕ → QuadState → ℝ)
    (hw : ∀ k : ℕ, w k ∈ (quadModes 1).distSet) :
    ∃ (x : ℕ → QuadState → ℝ) (u : ℕ → QuadInput → ℝ),
      x 0 = quadCorridorState ∧
      (∀ k : ℕ, x (k + 1) = plantStep quadDiscA quadDiscB (x k) (u k) (w k)) ∧
      (∀ k : ℕ,
        x k ∈ quadStateSet (3 / 2) ∧
        u k ∈ quadInputSet ∧
        quadC3D *ᵥ (x k) ∉ quadObstacleSet) := by
  obtain ⟨hvalid, hrpi, hisc, hterm1⟩ := quadTwoMode_joint_assumptions
  let Xf_modes : Fin 2 → Set (QuadState → ℝ)
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {quadCorridorState}
  have hterm_all : ∀ i : Fin 2, IsTerminalInvariant quadDiscA quadDiscB quadC3D
      quadFeedbackK quadObstacleSet 10 (quadModes i) (quadContracts i)
      (directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
        (quadModes i) (quadContracts i))
      (Xf_modes i) (fun _ ↦ quadCorridorInput) := by
    intro i
    fin_cases i <;> dsimp only [Xf_modes]
    · rintro x ⟨⟩
    · exact hterm1
  let x : ℕ → QuadState → ℝ :=
    Nat.rec quadCorridorState fun k xk ↦
      plantStep quadDiscA quadDiscB xk (quadFeedbackK *ᵥ (xk - quadCorridorState)) (w k)
  let u : ℕ → QuadInput → ℝ := fun k ↦ quadFeedbackK *ᵥ (x k - quadCorridorState)
  have hdyn_plant : ∀ k : ℕ, x (k + 1) = plantStep quadDiscA quadDiscB (x k) (u k) (w k) :=
    fun _ ↦ rfl
  have hx_err : ∀ k : ℕ, x k - quadCorridorState ∈ (quadContracts 1).set := by
    intro k
    induction k with
    | zero =>
      change quadCorridorState - quadCorridorState ∈ (quadContracts 1).set
      rw [sub_self]
      exact quadContracts_zero_mem 1
    | succ k ih =>
      have hstep_eq :
          x (k + 1) - quadCorridorState =
            quadClosedLoopMat *ᵥ (x k - quadCorridorState) + w k := by
        rw [hdyn_plant k, plantStep_apply]
        have heq_zero :
            quadDiscA *ᵥ quadCorridorState + quadDiscB *ᵥ quadCorridorInput = quadCorridorState :=
          quadDisc_corridor_eq
        have hu_eq : u k = quadFeedbackK *ᵥ (x k - quadCorridorState) := rfl
        rw [hu_eq]
        calc quadDiscA *ᵥ x k + quadDiscB *ᵥ (quadFeedbackK *ᵥ (x k - quadCorridorState)) +
              w k - quadCorridorState
            = quadDiscA *ᵥ (x k - quadCorridorState) +
                (quadDiscB * quadFeedbackK) *ᵥ (x k - quadCorridorState) + w k +
                (quadDiscA *ᵥ quadCorridorState - quadCorridorState) := by
                  rw [Matrix.mulVec_mulVec]
                  simp only [Matrix.mulVec_sub]
                  abel
          _ = quadClosedLoopMat *ᵥ (x k - quadCorridorState) + w k := by
                have hzero : quadDiscA *ᵥ quadCorridorState - quadCorridorState = 0 := by
                  have := heq_zero
                  simp only [quadCorridorInput, Matrix.mulVec_zero, add_zero] at this
                  exact sub_eq_zero.mpr this
                rw [hzero, add_zero, quadClosedLoopMat, Matrix.add_mulVec]
      rw [hstep_eq]
      exact hrpi 1 ⟨_, ⟨x k - quadCorridorState, ih, rfl⟩, w k, hw k, rfl⟩
  have hfeas1 : ∀ k_start : ℕ,
      IsUpperPlanFeasible quadDiscA quadDiscB quadC3D quadFeedbackK
        quadObstacleSet 10 2 quadModes quadContracts
        (fun i ↦ directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
          (quadModes i) (quadContracts i))
        Xf_modes (x k_start) 1
        (fun _ ↦ quadCorridorState) (fun _ ↦ quadCorridorInput) := by
    intro k_start
    obtain ⟨heq10, hx_sub, hu_sub, hisc1, hobs1⟩ := hterm1 quadCorridorState rfl
    refine ⟨hx_err k_start, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro _ _; exact heq10.symm
    · intro _ _; exact hx_sub
    · intro _ _; exact hu_sub
    · intro _ _; exact hobs1
    · intro _ _; exact hisc1
  have href_const : ∀ d : ℕ,
      interSampleRef quadDiscA quadDiscB quadCorridorState quadCorridorInput d =
        quadCorridorState := by
    intro d
    induction d with
    | zero => exact interSampleRef_zero _ _ _ _
    | succ d ihd => rw [interSampleRef_succ, ihd, quadDisc_corridor_eq]
  have hcl := hierarchicalMPC_closedLoop_recursive_feasible_and_safe
    (hM := by norm_num) (hN := by norm_num) hvalid hisc hterm_all hrpi
    (x := x) (u := u) (w := w)
    (mode_seq := fun _ ↦ 1) (xp_seq := fun _ _ ↦ quadCorridorState)
    (up_seq := fun _ _ ↦ quadCorridorInput)
    (hfeas1 0)
    (fun k _ _ ↦ hfeas1 (k + 1))
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (fun k _ ↦ by
      have href : ∀ t : ℕ,
          interSampleRef quadDiscA quadDiscB quadCorridorState quadCorridorInput
            (t - (k / 10) * 10) = quadCorridorState :=
        fun t ↦ href_const (t - (k / 10) * 10)
      obtain ⟨_, hx_sub, hu_sub, _, _⟩ := hterm1 quadCorridorState rfl
      simp only [href]
      let z_k : ℕ → QuadState → ℝ :=
        fun j ↦ quadCorridorState + (quadClosedLoopMat ^ j) *ᵥ (x k - quadCorridorState)
      let v_k : ℕ → QuadInput → ℝ :=
        fun j ↦ quadFeedbackK *ᵥ ((quadClosedLoopMat ^ j) *ᵥ (x k - quadCorridorState))
      have herr_j : ∀ j : ℕ,
          z_k j - quadCorridorState ∈
            Set.minkowskiSub (quadContracts 1).set
              (errorTube quadDiscA quadDiscB quadFeedbackK (quadModes 1).distSet j) := by
        intro j
        have hsub_eq : z_k j - quadCorridorState =
            (quadClosedLoopMat ^ j) *ᵥ (x k - quadCorridorState) := by
          simp [z_k]
        rw [hsub_eq]
        exact pow_closedLoop_image_subset_minkowskiSub (hrpi 1) j
          ⟨x k - quadCorridorState, hx_err k, rfl⟩
      refine ⟨z_k, v_k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [z_k, pow_zero, Matrix.one_mulVec]
      · intro j _
        dsimp only [z_k, v_k]
        have hstep_cl :
            quadCorridorState + (quadClosedLoopMat ^ (j + 1)) *ᵥ (x k - quadCorridorState) =
              quadDiscA *ᵥ
                  (quadCorridorState + (quadClosedLoopMat ^ j) *ᵥ (x k - quadCorridorState)) +
                quadDiscB *ᵥ
                  (quadFeedbackK *ᵥ ((quadClosedLoopMat ^ j) *ᵥ (x k - quadCorridorState))) := by
          have heq0 :
              quadDiscA *ᵥ quadCorridorState + quadDiscB *ᵥ quadCorridorInput = quadCorridorState :=
            quadDisc_corridor_eq
          simp only [quadCorridorInput, Matrix.mulVec_zero, add_zero] at heq0
          have h1 : ∀ v : QuadState → ℝ,
              quadClosedLoopMat *ᵥ v = quadDiscA *ᵥ v + quadDiscB *ᵥ (quadFeedbackK *ᵥ v) := by
            intro v
            rw [quadClosedLoopMat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
          rw [pow_succ', ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_add, heq0]
          abel
        exact hstep_cl
      · intro j _
        rw [Set.mem_minkowskiSub]
        intro e he
        have hz_in := Set.mem_minkowskiSub.mp (herr_j j) e he
        have heq : z_k j + e = quadCorridorState + (z_k j - quadCorridorState + e) := by abel
        rw [heq]
        exact Set.mem_minkowskiSub.mp hx_sub _ hz_in
      · intro j _
        rw [Set.mem_minkowskiSub]
        rintro _ ⟨e, he, rfl⟩
        have hz_in := Set.mem_minkowskiSub.mp (herr_j j) e he
        have heq : v_k j + quadFeedbackK *ᵥ e =
            quadCorridorInput + quadFeedbackK *ᵥ (z_k j - quadCorridorState + e) := by
          dsimp only [v_k, quadCorridorInput]
          rw [Matrix.mulVec_add]
          simp [z_k]
        rw [heq]
        exact Set.mem_minkowskiSub.mp hu_sub _ ⟨_, hz_in, rfl⟩
      · intro j _
        exact ⟨z_k j - quadCorridorState, herr_j j, rfl⟩
      · exact herr_j (cyclicHorizon 10 k)
      · simp [v_k, u, pow_zero])
    hdyn_plant
    (fun k i _ _ ↦ by
      fin_cases i
      · exact fun c ↦ (hw k c).trans quadDeltaSlow_lt_quadDeltaFast.le
      · exact hw k)
  exact ⟨x, u, rfl, hdyn_plant, fun k ↦ ⟨(hcl k).2.2.1, (hcl k).2.2.2.1, (hcl k).2.2.2.2⟩⟩

end QuadcopterInstance

end Papers.arxiv_2203_14269
