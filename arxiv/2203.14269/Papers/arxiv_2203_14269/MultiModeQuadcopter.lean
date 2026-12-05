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

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic

/-!
# Multi-Mode Conservatism Reduction and 3D Quadcopter Closed-Loop Witness

This module formalizes Section 4 of `arXiv:2203.14269v1` and provides a
concrete, non-degenerate, jointly inhabited two-mode 10-state 3D quadcopter instance certifying
all standing assumptions of the hierarchical MPC and planning architecture:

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
   - Concrete 3D polyhedral center obstacle `quadCenterBoxObstacle` (`(-1/2, 1/2)^3`) and
     two-mode discrete-time 10-state quadcopter model `(quadDiscA, quadDiscB, quadC3D)` with
     non-trivial disturbance boxes `𝕎_slow ⊂ 𝕎_fast`, RPI contract boxes `ℤ_slow ⊂ ℤ_fast`,
     and horizon `M = 10`, `N = 2`.
   - Joint satisfiability (`quadTwoMode_joint_assumptions`) of `ValidModeFamily`, `IsRPI`,
     `IsInterSampleConsistent`, `IsTerminalInvariant`, `IsUpperPlanFeasible`, and
     `IsLowerMPCFeasible`, together with `quadTwoMode_corridor_mode_switch` proving that at the
     corridor waypoint `(3/5, 0, 0)` single-mode fast planning is infeasible whereas switching to
     the slow operating mode yields an obstacle-avoiding plan and full closed-loop safety
     (`quadTwoMode_closedLoop_safe`).

## Main declarations

- `enlargedObstacle_mono_of_contract_subset`, `not_mem_enlargedObstacle_of_contract_subset`,
  `corridor_blocked_fast_passable_slow`.
- `QuadState`, `QuadInput`, `QuadOutput`, `quadExampleA`, `quadExampleB`,
  `isControllable_quadExample`.
- `quadCenterBoxObstacle`, `quadObstacleSet`, `quadDiscA`, `quadDiscB`,
  `isControllable_quadDisc`, `quadModes`, `quadContracts`, `quadTwoMode_joint_assumptions`,
  `quadTwoMode_corridor_mode_switch`, `quadTwoMode_closedLoop_safe`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`), Sections 1, 3,
and 4:
- Section 1 & Section 4, fast (`|v_x|, |v_y| ≤ 1.5`) vs. slow (`|v_x|, |v_y| ≤ 1.0`) operating
  modes and reduced conservatism: `enlargedObstacle_mono_of_contract_subset`,
  `not_mem_enlargedObstacle_of_contract_subset`, `corridor_blocked_fast_passable_slow`,
  `quadTwoMode_corridor_mode_switch`.
- Section 4, 3D quadcopter with `T_p = 0.5\,\mathrm{s}`, `T_t = 0.05\,\mathrm{s}` (`M = 10`),
  and polyhedral box obstacle: `quadExampleA`, `quadExampleB`, `isControllable_quadExample`,
  `quadCenterBoxObstacle`, `quadDiscA`, `quadDiscB`, `quadTwoMode_joint_assumptions`,
  `quadTwoMode_closedLoop_safe`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Pointwise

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

/-! ### 2. Concrete two-mode 10-state 3D quadcopter instance -/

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

/-- Concrete continuous-time 3D quadcopter input matrix with unit control effectiveness. -/
def quadExampleB : Matrix QuadState QuadInput ℝ :=
  quadB3D 1 1 1

/-- Controllability of the concrete continuous-time 10-state 3D quadcopter model. -/
theorem isControllable_quadExample :
    Matrix.IsControllable quadExampleA quadExampleB :=
  isControllable_quad3D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Coordinate-wise symmetric box `{x | ∀ k, |x k| ≤ r k}` in `ι → ℝ`. -/
def coordBox {ι : Type*} (r : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ k : ι, |x k| ≤ r k}

private lemma mem_coordBox_iff {ι : Type*} (r : ι → ℝ) (x : ι → ℝ) :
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

/-- Obstacle set `𝕆` consisting of the single 3D box obstacle `quadCenterBoxObstacle`. -/
noncomputable def quadObstacleSet : Set (QuadOutput → ℝ) :=
  obstacleSet ![quadCenterBoxObstacle]

private lemma mem_quadObstacleSet_iff (y : QuadOutput → ℝ) :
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

/-- Discrete-time 4-state horizontal quadcopter block matrix with position retention `1 / 2` and
cascaded velocity/angle/rate integration. -/
noncomputable def quadDiscHorizA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Discrete-time 4-state horizontal quadcopter input matrix. -/
noncomputable def quadDiscHorizB : Matrix (Fin 4) (Fin 1) ℝ :=
  !![1 / 2; 0; 0; 1]

/-- Discrete-time 2-state vertical quadcopter block matrix. -/
noncomputable def quadDiscVertA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1;
     0, 0]

/-- Discrete-time 2-state vertical quadcopter input matrix. -/
noncomputable def quadDiscVertB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![1 / 2; 1]

/-- Discrete-time 10-state 3D quadcopter state matrix `A_d` for the two-mode witness. -/
noncomputable def quadDiscA : Matrix QuadState QuadState ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks quadDiscHorizA 0 0 quadDiscHorizA)
    0 0 quadDiscVertA

/-- Discrete-time 10-state 3D quadcopter input matrix `B_d` for the two-mode witness. -/
noncomputable def quadDiscB : Matrix QuadState QuadInput ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks quadDiscHorizB 0 0 quadDiscHorizB)
    0 0 quadDiscVertB

/-- Controllability of the discrete-time 10-state 3D quadcopter pair `(quadDiscA, quadDiscB)` via
the PBH criterion. -/
theorem isControllable_quadDisc :
    Matrix.IsControllable quadDiscA quadDiscB := by
  have hHoriz : Matrix.IsControllable quadDiscHorizA quadDiscHorizB := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hbv : (1 / 2 : ℂ) * v 0 + v 3 = 0 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscHorizB, Fin.sum_univ_four] using congrFun hBv 0
    have ha0 : (1 / 2 : ℂ) * v 0 = lam * v 0 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscHorizA, Fin.sum_univ_four] using congrFun hAv 0
    have ha1 : v 0 = lam * v 1 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscHorizA, Fin.sum_univ_four] using congrFun hAv 1
    have ha2 : v 1 = lam * v 2 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscHorizA, Fin.sum_univ_four] using congrFun hAv 2
    have ha3 : v 2 = lam * v 3 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscHorizA, Fin.sum_univ_four] using congrFun hAv 3
    have hv0 : v 0 = 0 := by
      by_cases hlam : lam = 1 / 2
      · subst hlam
        have hv3 : v 3 = -(1 / 2 : ℂ) * v 0 := by linear_combination hbv
        have hv2 : v 2 = -(1 / 4 : ℂ) * v 0 := by linear_combination ha3 + (1 / 2 : ℂ) * hv3
        have hv1 : v 1 = -(1 / 8 : ℂ) * v 0 := by linear_combination ha2 + (1 / 2 : ℂ) * hv2
        have h16 : (17 / 16 : ℂ) * v 0 = 0 := by linear_combination ha1 + (1 / 2 : ℂ) * hv1
        exact (mul_eq_zero.mp h16).resolve_left (by norm_num)
      · have hmul : (lam - 1 / 2) * v 0 = 0 := by linear_combination -ha0
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam)
    have hv3 : v 3 = 0 := by linear_combination hbv - (1 / 2 : ℂ) * hv0
    have hv2 : v 2 = 0 := by linear_combination ha3 + lam * hv3
    have hv1 : v 1 = 0 := by linear_combination ha2 + lam * hv2
    apply hv
    ext i
    fin_cases i <;> assumption
  have hVert : Matrix.IsControllable quadDiscVertA quadDiscVertB := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hbv : (1 / 2 : ℂ) * v 0 + v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscVertB, Fin.sum_univ_two] using congrFun hBv 0
    have ha0 : (1 / 2 : ℂ) * v 0 = lam * v 0 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscVertA, Fin.sum_univ_two] using congrFun hAv 0
    have ha1 : v 0 = lam * v 1 := by
      simpa [Matrix.mulVec, dotProduct, quadDiscVertA, Fin.sum_univ_two] using congrFun hAv 1
    have hv0 : v 0 = 0 := by
      by_cases hlam : lam = 1 / 2
      · subst hlam
        have hv1 : v 1 = -(1 / 2 : ℂ) * v 0 := by linear_combination hbv
        have h5 : (5 / 4 : ℂ) * v 0 = 0 := by linear_combination ha1 + (1 / 2 : ℂ) * hv1
        exact (mul_eq_zero.mp h5).resolve_left (by norm_num)
      · have hmul : (lam - 1 / 2) * v 0 = 0 := by linear_combination -ha0
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam)
    have hv1 : v 1 = 0 := by linear_combination hbv - (1 / 2 : ℂ) * hv0
    apply hv
    ext i
    fin_cases i <;> assumption
  rw [Matrix.isControllable_real_iff_pbh] at hHoriz hVert ⊢
  intro lam v hv hAv hBv
  have hAmap :
      (quadDiscAᵀ.map (algebraMap ℝ ℂ)) =
        Matrix.fromBlocks
          (Matrix.fromBlocks (quadDiscHorizAᵀ.map (algebraMap ℝ ℂ)) 0 0
            (quadDiscHorizAᵀ.map (algebraMap ℝ ℂ)))
          0 0 (quadDiscVertAᵀ.map (algebraMap ℝ ℂ)) := by
    simp [quadDiscA, Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]
  have hBmap :
      (quadDiscBᵀ.map (algebraMap ℝ ℂ)) =
        Matrix.fromBlocks
          (Matrix.fromBlocks (quadDiscHorizBᵀ.map (algebraMap ℝ ℂ)) 0 0
            (quadDiscHorizBᵀ.map (algebraMap ℝ ℂ)))
          0 0 (quadDiscVertBᵀ.map (algebraMap ℝ ℂ)) := by
    simp [quadDiscB, Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]
  simp only [hAmap, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hAv
  simp only [hBmap, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hBv
  have hv_lon : (fun i : Fin 4 ↦ v (Sum.inl (Sum.inl i))) = 0 := by
    by_contra hne
    refine hHoriz lam _ hne ?_ ?_
    · ext i; exact congrFun hAv (Sum.inl (Sum.inl i))
    · ext i; exact congrFun hBv (Sum.inl (Sum.inl i))
  have hv_lat : (fun i : Fin 4 ↦ v (Sum.inl (Sum.inr i))) = 0 := by
    by_contra hne
    refine hHoriz lam _ hne ?_ ?_
    · ext i; exact congrFun hAv (Sum.inl (Sum.inr i))
    · ext i; exact congrFun hBv (Sum.inl (Sum.inr i))
  have hv_alt : (fun i : Fin 2 ↦ v (Sum.inr i)) = 0 := by
    by_contra hne
    refine hVert lam _ hne ?_ ?_
    · ext i; exact congrFun hAv (Sum.inr i)
    · ext i; exact congrFun hBv (Sum.inr i)
  apply hv
  ext x
  rcases x with (i | i) | i
  · exact congrFun hv_lon i
  · exact congrFun hv_lat i
  · exact congrFun hv_alt i

/-- Coordinate-wise radii `(8δ, 3δ, 2δ, δ, 8δ, 3δ, 2δ, δ, 8δ, 3δ)` of the RPI error-tube box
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

/-- Operating mode of the 3D quadcopter with horizontal velocity bound `vBound` and uniform
disturbance box `[-δ, δ]^10`. -/
noncomputable def quadDistMode (vBound δ : ℝ) (hδ : 0 ≤ δ) :
    OperatingMode QuadState QuadInput where
  stateSet := quadStateSet vBound
  inputSet := quadInputSet
  distSet := coordBox (fun _ ↦ δ)
  stateSet_poly := isConvexPolyhedron_quadStateSet vBound
  inputSet_poly := isConvexPolyhedron_quadInputSet
  distSet_poly := isConvexPolyhedron_coordBox _
  distSet_compact := isCompact_coordBox _
  zero_mem_distSet := zero_mem_coordBox fun _ ↦ hδ

/-- Precision contract set `ℤ` for the 3D quadcopter corresponding to disturbance radius `δ`. -/
noncomputable def quadContractBox (δ : ℝ) (hδ : 0 ≤ δ) : ContractSet QuadState where
  set := coordBox (tubeRadii δ)
  poly := isConvexPolyhedron_coordBox _
  compact := isCompact_coordBox _
  zero_mem := zero_mem_coordBox (tubeRadii_nonneg hδ)

/-- Two operating modes for the 3D quadcopter: mode `0` is fast (`|v_x|, |v_y| ≤ 3/2`,
disturbance bound `δ_fast = 1/10`) and mode `1` is slow (`|v_x|, |v_y| ≤ 1`, disturbance bound
`δ_slow = 1/160`). -/
noncomputable def quadModes : Fin 2 → OperatingMode QuadState QuadInput
  | ⟨0, _⟩ => quadDistMode (3 / 2) (1 / 10) (by norm_num)
  | ⟨1, _⟩ => quadDistMode 1 (1 / 160) (by norm_num)

/-- Corresponding precision contract sets `ℤ_0` (fast, position radius `4/5`) and `ℤ_1` (slow,
position radius `1/20`). -/
noncomputable def quadContracts : Fin 2 → ContractSet QuadState
  | ⟨0, _⟩ => quadContractBox (1 / 10) (by norm_num)
  | ⟨1, _⟩ => quadContractBox (1 / 160) (by norm_num)

private lemma quadDiscA_mulVec_coord (z : QuadState → ℝ) (k : QuadState) :
    (quadDiscA *ᵥ z) k =
      match k with
      | Sum.inl (Sum.inl 0) => (1 / 2 : ℝ) * z (Sum.inl (Sum.inl 0)) + z (Sum.inl (Sum.inl 1))
      | Sum.inl (Sum.inl 1) => z (Sum.inl (Sum.inl 2))
      | Sum.inl (Sum.inl 2) => z (Sum.inl (Sum.inl 3))
      | Sum.inl (Sum.inl 3) => 0
      | Sum.inl (Sum.inr 0) => (1 / 2 : ℝ) * z (Sum.inl (Sum.inr 0)) + z (Sum.inl (Sum.inr 1))
      | Sum.inl (Sum.inr 1) => z (Sum.inl (Sum.inr 2))
      | Sum.inl (Sum.inr 2) => z (Sum.inl (Sum.inr 3))
      | Sum.inl (Sum.inr 3) => 0
      | Sum.inr 0 => (1 / 2 : ℝ) * z (Sum.inr 0) + z (Sum.inr 1)
      | Sum.inr 1 => 0 := by
  rcases k with (i | i) | i <;> fin_cases i <;>
    simp [quadDiscA, quadDiscHorizA, quadDiscVertA, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma quadDisc_isRPI (δ : ℝ) (hδ : 0 ≤ δ) :
    IsRPI quadDiscA quadDiscB (0 : Matrix QuadInput QuadState ℝ)
      (coordBox (fun _ ↦ δ)) (coordBox (tubeRadii δ)) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, w, hw, rfl⟩ k
  have hK0 : quadDiscA + quadDiscB * (0 : Matrix QuadInput QuadState ℝ) = quadDiscA := by simp
  rw [hK0]
  simp only [Pi.add_apply, quadDiscA_mulVec_coord]
  have hz' : ∀ j : QuadState, |z j| ≤ tubeRadii δ j := hz
  have hw' : ∀ j : QuadState, |w j| ≤ δ := hw
  rcases k with (i | i) | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tubeRadii, zero_add]
  · have h0 := abs_le.mp (hz' (Sum.inl (Sum.inl 0)))
    have h1 := abs_le.mp (hz' (Sum.inl (Sum.inl 1)))
    have hw0 := abs_le.mp (hw' (Sum.inl (Sum.inl 0)))
    simp only [tubeRadii] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h2 := abs_le.mp (hz' (Sum.inl (Sum.inl 2)))
    have hw1 := abs_le.mp (hw' (Sum.inl (Sum.inl 1)))
    simp only [tubeRadii] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h3 := abs_le.mp (hz' (Sum.inl (Sum.inl 3)))
    have hw2 := abs_le.mp (hw' (Sum.inl (Sum.inl 2)))
    simp only [tubeRadii] at h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact hw' (Sum.inl (Sum.inl 3))
  · have h0 := abs_le.mp (hz' (Sum.inl (Sum.inr 0)))
    have h1 := abs_le.mp (hz' (Sum.inl (Sum.inr 1)))
    have hw0 := abs_le.mp (hw' (Sum.inl (Sum.inr 0)))
    simp only [tubeRadii] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h2 := abs_le.mp (hz' (Sum.inl (Sum.inr 2)))
    have hw1 := abs_le.mp (hw' (Sum.inl (Sum.inr 1)))
    simp only [tubeRadii] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h3 := abs_le.mp (hz' (Sum.inl (Sum.inr 3)))
    have hw2 := abs_le.mp (hw' (Sum.inl (Sum.inr 2)))
    simp only [tubeRadii] at h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact hw' (Sum.inl (Sum.inr 3))
  · have h0 := abs_le.mp (hz' (Sum.inr 0))
    have h1 := abs_le.mp (hz' (Sum.inr 1))
    have hw0 := abs_le.mp (hw' (Sum.inr 0))
    simp only [tubeRadii] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hw1 := abs_le.mp (hw' (Sum.inr 1))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Corridor steady-flight state `x_way = (3/5, 1/5, 1/5, 1/5, 0, 0, 0, 0, 0, 0)` moving along
the corridor at `(p_x, p_y, p_z) = (3/5, 0, 0)` beside the obstacle `(-1/2, 1/2)^3`. -/
noncomputable def quadCorridorState : QuadState → ℝ
  | Sum.inl (Sum.inl 0) => 3 / 5
  | Sum.inl (Sum.inl 1) => 1 / 5
  | Sum.inl (Sum.inl 2) => 1 / 5
  | Sum.inl (Sum.inl 3) => 1 / 5
  | _ => 0

/-- Steady-flight control input `u_eq = (1/5, 0, 0)` maintaining `quadCorridorState` as an
exact equilibrium of `(quadDiscA, quadDiscB)`. -/
noncomputable def quadCorridorInput : QuadInput → ℝ
  | Sum.inl (Sum.inl 0) => 1 / 5
  | _ => 0

private lemma quadDisc_corridor_eq :
    quadDiscA *ᵥ quadCorridorState + quadDiscB *ᵥ quadCorridorInput = quadCorridorState := by
  ext k
  rcases k with (i | i) | i <;> fin_cases i <;>
    simp [quadDiscA, quadDiscB, quadDiscHorizA, quadDiscHorizB, quadDiscVertA, quadDiscVertB,
      quadCorridorState, quadCorridorInput, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_four]; norm_num

private lemma quadCorridor_mem_minkowskiSub (i : Fin 2) :
    quadCorridorState ∈ Set.minkowskiSub (quadModes i).stateSet (quadContracts i).set := by
  rw [Set.mem_minkowskiSub]
  intro z hz
  have hpi : (1 / 2 : ℝ) ≤ Real.pi / 4 := by
    have := Real.two_le_pi
    linarith
  fin_cases i <;> dsimp only
  · have hz' : ∀ j : QuadState, |z j| ≤ tubeRadii (1 / 10) j := hz
    have h1 := abs_le.mp (hz' (Sum.inl (Sum.inl 1)))
    have h2 := abs_le.mp (hz' (Sum.inl (Sum.inr 1)))
    have h3 := abs_le.mp (hz' (Sum.inr 1))
    have h4 := abs_le.mp (hz' (Sum.inl (Sum.inl 2)))
    have h5 := abs_le.mp (hz' (Sum.inl (Sum.inr 2)))
    simp only [tubeRadii] at h1 h2 h3 h4 h5
    change quadCorridorState + z ∈ quadStateSet (3 / 2)
    rw [mem_quadStateSet_iff]
    simp only [quadCorridorState, Pi.add_apply, zero_add]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hpi,
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hpi⟩
  · have hz' : ∀ j : QuadState, |z j| ≤ tubeRadii (1 / 160) j := hz
    have h1 := abs_le.mp (hz' (Sum.inl (Sum.inl 1)))
    have h2 := abs_le.mp (hz' (Sum.inl (Sum.inr 1)))
    have h3 := abs_le.mp (hz' (Sum.inr 1))
    have h4 := abs_le.mp (hz' (Sum.inl (Sum.inl 2)))
    have h5 := abs_le.mp (hz' (Sum.inl (Sum.inr 2)))
    simp only [tubeRadii] at h1 h2 h3 h4 h5
    change quadCorridorState + z ∈ quadStateSet 1
    rw [mem_quadStateSet_iff]
    simp only [quadCorridorState, Pi.add_apply, zero_add]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hpi,
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hpi⟩

/-- **Joint satisfiability of all standing hypotheses on the concrete 2-mode 3D quadcopter:**
`ValidModeFamily`, `IsRPI`, `IsInterSampleConsistent`, and `IsTerminalInvariant` around the
corridor equilibrium `{quadCorridorState}` all hold simultaneously for both modes. -/
theorem quadTwoMode_joint_assumptions :
    ValidModeFamily (quadStateSet (3 / 2)) quadInputSet quadModes ∧
    (∀ i : Fin 2, IsRPI quadDiscA quadDiscB (0 : Matrix QuadInput QuadState ℝ)
      (quadModes i).distSet (quadContracts i).set) ∧
    (∀ i : Fin 2, IsInterSampleConsistent quadDiscA quadDiscB quadC3D quadObstacleSet 10
      (quadModes i) (quadContracts i)
      (directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
        (quadModes i) (quadContracts i))) ∧
    IsTerminalInvariant quadDiscA quadDiscB quadC3D (0 : Matrix QuadInput QuadState ℝ)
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
    · exact quadDisc_isRPI (1 / 10) (by norm_num)
    · exact quadDisc_isRPI (1 / 160) (by norm_num)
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
    have hu_sub : quadCorridorInput ∈
        Set.minkowskiSub (quadModes 1).inputSet
          ((fun z : QuadState → ℝ ↦ (0 : Matrix QuadInput QuadState ℝ) *ᵥ z) ''
            (quadContracts 1).set) := by
      rw [Set.mem_minkowskiSub]
      rintro _ ⟨z, _, rfl⟩
      change quadCorridorInput + (0 : Matrix QuadInput QuadState ℝ) *ᵥ z ∈ quadInputSet
      rw [mem_quadInputSet_iff]
      simp only [quadCorridorInput, Matrix.zero_mulVec, Pi.add_apply, add_zero, Pi.zero_apply,
        abs_zero]
      have hpi : (1 / 5 : ℝ) ≤ Real.pi / 4 := by
        have := Real.two_le_pi
        linarith
      exact ⟨by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] using hpi, by linarith⟩
    have hobs : quadC3D *ᵥ quadCorridorState ∉
        quadObstacleSet + ((fun z : QuadState → ℝ ↦ -(quadC3D *ᵥ z)) '' (quadContracts 1).set) := by
      rw [not_mem_add_neg_image_iff]
      intro z hz hmem
      have hz' : ∀ k : QuadState, |z k| ≤ tubeRadii (1 / 160) k := hz
      have hz0 := hz' (Sum.inl (Sum.inl 0))
      simp only [tubeRadii] at hz0
      rw [mem_quadObstacleSet_iff] at hmem
      have hx0 := hmem.1.2
      simp [quadC3D_mulVec, quadCorridorState] at hx0
      rw [abs_le] at hz0
      linarith
    have heq10 :
        planStateMat quadDiscA 10 *ᵥ quadCorridorState +
          planInputMat quadDiscA quadDiscB 10 *ᵥ quadCorridorInput = quadCorridorState :=
      hstep 10
    have hisc : (quadCorridorState, quadCorridorInput) ∈
        directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
          (quadModes 1) (quadContracts 1) := by
      intro l _ _
      have hl := hstep l
      rw [interSampleRef_def] at hl
      rw [hl]
      exact ⟨hx_sub, hobs⟩
    exact steadyStateTerminal_isTerminalInvariant heq10 hx_sub hu_sub hisc hobs

/-- **Two-mode corridor passage on the 3D quadcopter:** At `quadCorridorState`, single fast-mode
(`i = 0`) upper-layer planning is infeasible because the enlarged obstacle `𝕆 ⊕ (-C) ℤ_0` covers
`(3/5, 0, 0)`, whereas switching to the slow mode (`i = 1`) makes the upper-layer plan
feasible. -/
theorem quadTwoMode_corridor_mode_switch :
    (∀ (x_p : ℕ → QuadState → ℝ) (u_p : ℕ → QuadInput → ℝ),
      x_p 0 = quadCorridorState →
      ¬ IsUpperPlanFeasible quadDiscA quadDiscB quadC3D (0 : Matrix QuadInput QuadState ℝ)
        quadObstacleSet 10 2 quadModes quadContracts
        (fun i ↦ directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
          (quadModes i) (quadContracts i))
        (fun _ ↦ {quadCorridorState}) quadCorridorState 0 x_p u_p) ∧
    IsUpperPlanFeasible quadDiscA quadDiscB quadC3D (0 : Matrix QuadInput QuadState ℝ)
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
      let z_pert : QuadState → ℝ := fun k ↦ if k = Sum.inl (Sum.inl 0) then -(2 / 5 : ℝ) else 0
      have hz_mem : z_pert ∈ (quadContracts 0).set := by
        change ∀ k : QuadState, |z_pert k| ≤ tubeRadii (1 / 10) k
        intro k
        rcases k with (i | i) | i <;> fin_cases i <;>
          simp [z_pert, tubeRadii]; norm_num
      refine ⟨quadC3D *ᵥ (quadCorridorState + z_pert), ?_, -(quadC3D *ᵥ z_pert),
        ⟨z_pert, hz_mem, rfl⟩, ?_⟩
      · rw [mem_quadObstacleSet_iff]
        simp [z_pert, quadC3D_mulVec, quadCorridorState]
        norm_num
      · rw [Matrix.mulVec_add]
        abel_nf
    exact (corridor_blocked_fast_passable_slow (by norm_num) hblocked hobs).1
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [sub_self]
      exact (quadContracts 1).zero_mem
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

/-- **End-to-end closed-loop safety on the concrete 2-mode 3D quadcopter:** Applying
`hierarchicalMPC_closedLoop_recursive_feasible_and_safe` to the concrete 2-mode 3D quadcopter
system starting at `quadCorridorState` in slow mode (`i = 1`) certifies recursive feasibility
and obstacle avoidance `quadC3D *ᵥ x k ∉ quadObstacleSet` at every step `k ≥ 0`. -/
theorem quadTwoMode_closedLoop_safe :
    ∀ k : ℕ,
      (fun _ : ℕ ↦ quadCorridorState) k ∈ quadStateSet (3 / 2) ∧
      (fun _ : ℕ ↦ quadCorridorInput) k ∈ quadInputSet ∧
      quadC3D *ᵥ ((fun _ : ℕ ↦ quadCorridorState) k) ∉ quadObstacleSet := by
  obtain ⟨hvalid, hrpi, hisc, hterm1⟩ := quadTwoMode_joint_assumptions
  let Xf_modes : Fin 2 → Set (QuadState → ℝ)
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {quadCorridorState}
  have hterm_all : ∀ i : Fin 2, IsTerminalInvariant quadDiscA quadDiscB quadC3D
      (0 : Matrix QuadInput QuadState ℝ) quadObstacleSet 10 (quadModes i) (quadContracts i)
      (directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
        (quadModes i) (quadContracts i))
      (Xf_modes i) (fun _ ↦ quadCorridorInput) := by
    intro i
    fin_cases i <;> dsimp only [Xf_modes]
    · rintro x ⟨⟩
    · exact hterm1
  have hfeas1 :
      IsUpperPlanFeasible quadDiscA quadDiscB quadC3D (0 : Matrix QuadInput QuadState ℝ)
        quadObstacleSet 10 2 quadModes quadContracts
        (fun i ↦ directInterSampleSet quadDiscA quadDiscB quadC3D quadObstacleSet 10
          (quadModes i) (quadContracts i))
        Xf_modes quadCorridorState 1
        (fun _ ↦ quadCorridorState) (fun _ ↦ quadCorridorInput) := by
    obtain ⟨heq10, hx_sub, hu_sub, hisc1, hobs1⟩ := hterm1 quadCorridorState rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [sub_self]; exact (quadContracts 1).zero_mem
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
    (x := fun _ ↦ quadCorridorState) (u := fun _ ↦ quadCorridorInput) (w := fun _ ↦ 0)
    (mode_seq := fun _ ↦ 1) (xp_seq := fun _ _ ↦ quadCorridorState)
    (up_seq := fun _ _ ↦ quadCorridorInput)
    hfeas1
    (fun _ _ _ ↦ hfeas1)
    (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (fun k _ ↦ by
      have href : ∀ t : ℕ,
          interSampleRef quadDiscA quadDiscB quadCorridorState quadCorridorInput
            (t - (k / 10) * 10) = quadCorridorState :=
        fun t ↦ href_const (t - (k / 10) * 10)
      obtain ⟨heq10, hx_sub, hu_sub, _, _⟩ := hterm1 quadCorridorState rfl
      simp only [href]
      refine ⟨fun _ ↦ quadCorridorState, fun _ ↦ quadCorridorInput,
        ⟨rfl, fun _ _ ↦ quadDisc_corridor_eq.symm, ?_, ?_, ?_, ?_⟩, rfl⟩
      · intro j _
        rw [Set.mem_minkowskiSub]
        exact fun e he ↦ Set.mem_minkowskiSub.mp hx_sub e
          (errorTube_subset_rpi (quadContracts 1).zero_mem (hrpi 1) j he)
      · intro j _
        rw [Set.mem_minkowskiSub]
        rintro _ ⟨e, he, rfl⟩
        exact Set.mem_minkowskiSub.mp hu_sub _
          ⟨e, errorTube_subset_rpi (quadContracts 1).zero_mem (hrpi 1) j he, rfl⟩
      · intro j _
        refine ⟨0, ?_, by simp⟩
        rw [Set.mem_minkowskiSub]
        intro e he
        simpa using errorTube_subset_rpi (quadContracts 1).zero_mem (hrpi 1) j he
      · rw [sub_self, Set.mem_minkowskiSub]
        intro e he
        simpa using
          errorTube_subset_rpi (quadContracts 1).zero_mem (hrpi 1) (cyclicHorizon 10 k) he)
    (fun _ ↦ by simp [plantStep_apply, quadDisc_corridor_eq])
    (fun _ i _ _ ↦ (quadModes i).zero_mem_distSet)
  intro k
  exact ⟨(hcl k).2.2.1, (hcl k).2.2.2.1, (hcl k).2.2.2.2⟩

end QuadcopterInstance

end Papers.arxiv_2203_14269
