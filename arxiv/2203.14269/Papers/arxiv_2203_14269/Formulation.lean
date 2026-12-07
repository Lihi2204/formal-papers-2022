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

public import PaperLib.Geometry.Convex.MinkowskiSubtraction
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Problem Formulation, Multi-Rate Dynamics, Obstacles, Operating Modes, and Contracts

This module formalizes Section 2 and Section 3
of `arXiv:2203.14269v1`:

1. **Uncertain discrete-time linear plant and state/input constraints**: `plantStep`, `plantTraj`,
   `plantOutput`, and `StateInputAdmissible`.
2. **Polyhedral obstacles and disjunctive avoidance**: `PolytopeObstacle`, `obstacleSet`,
   equivalence with half-space disjunctions `not_mem_obstacleSet_iff`, and Minkowski enlargement
   safety `not_mem_of_not_mem_add_neg_image` linking `C x_p ∉ 𝕆 ⊕ (-C) ℤ_i` to `C x ∉ 𝕆`.
3. **Operating regions/modes**: `OperatingMode`, `ValidModeFamily`, and `ModeDisturbanceBounded`
   (Assumption 1).
4. **Multi-rate planning dynamics and controllability**: `planStateMat`, `planInputMat`, exact
   multi-rate rollout identities `controlTrajectory_const_period` and `controlTrajectory_const_mul`,
   and the PBH proof `isControllable_of_isControllable_plan` that controllability of `(A_p, B_p)`
   implies controllability of `(A, B)`.
5. **Precision contracts**: `ContractSet` and `SatisfiesContract`.

## Main declarations

- `plantStep`, `plantTraj`, `plantOutput`, `StateInputAdmissible`.
- `PolytopeObstacle`, `obstacleSet`, `not_mem_obstacleSet_iff`, `not_mem_add_neg_image_iff`,
  `not_mem_of_not_mem_add_neg_image`.
- `OperatingMode`, `ValidModeFamily`, `ModeDisturbanceBounded`.
- `planStateMat`, `planInputMat`, `controlTrajectory_const_period`,
  `controlTrajectory_const_mul`, `isControllable_of_isControllable_plan`.
- `ContractSet`, `SatisfiesContract`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`), Sections 2–3:
- Section 2, Eqs. (1a)–(1c): `plantStep`, `plantTraj`, `plantOutput`,
  `StateInputAdmissible`.
- Section 2, Eqs. (2)–(3):
  `PolytopeObstacle`, `obstacleSet`, `not_mem_obstacleSet_iff`.
- Section 2, Assumption 1: `OperatingMode`, `ValidModeFamily`,
  `ModeDisturbanceBounded`.
- Section 3, Eqs. (4), (5), Assumption 2:
  `planStateMat`, `planInputMat`, `controlTrajectory_const_period`,
  `controlTrajectory_const_mul`, `isControllable_of_isControllable_plan`.
- Section 3, Eq. (6): `ContractSet`, `SatisfiesContract`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Pointwise

namespace Papers.arxiv_2203_14269

/-! ### 1. Uncertain discrete-time linear plant dynamics and constraints -/

section StateInputConstraints

variable {n m : Type*}

/-- State and input constraint satisfaction `x ∈ Xset ∧ u ∈ Uset`. -/
def StateInputAdmissible (Xset : Set (n → ℝ)) (Uset : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) : Prop :=
  x ∈ Xset ∧ u ∈ Uset

/-- Definitional equality for `StateInputAdmissible`. -/
theorem stateInputAdmissible_def (Xset : Set (n → ℝ)) (Uset : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) :
    StateInputAdmissible Xset Uset x u = (x ∈ Xset ∧ u ∈ Uset) := by rfl

/-- Characterization of `StateInputAdmissible`. -/
@[grind =]
lemma stateInputAdmissible_iff (Xset : Set (n → ℝ)) (Uset : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) :
    StateInputAdmissible Xset Uset x u ↔ x ∈ Xset ∧ u ∈ Uset := Iff.rfl

end StateInputConstraints

section PlantOutput

variable {n p : Type*} [Fintype n]

/-- Linear output equation `y(k) = C x(k)`. -/
def plantOutput (C : Matrix p n ℝ) (x : n → ℝ) : p → ℝ :=
  C *ᵥ x

/-- Definitional expression for `plantOutput`. -/
theorem plantOutput_def (C : Matrix p n ℝ) (x : n → ℝ) :
    plantOutput C x = C *ᵥ x := by rfl

/-- Evaluation of `plantOutput`. -/
@[simp, grind =]
lemma plantOutput_apply (C : Matrix p n ℝ) (x : n → ℝ) :
    plantOutput C x = C *ᵥ x := by rfl

end PlantOutput

section PlantDynamics

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Single-step discrete-time linear plant update `x(k + 1) = A x(k) + B u(k) + w(k)`. -/
def plantStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) (w : n → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u + w

/-- Definitional expression for `plantStep`. -/
theorem plantStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) (w : n → ℝ) :
    plantStep A B x u w = A *ᵥ x + B *ᵥ u + w := by rfl

/-- Evaluation of `plantStep`. -/
@[simp, grind =]
lemma plantStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) (w : n → ℝ) :
    plantStep A B x u w = A *ᵥ x + B *ᵥ u + w := by rfl

/-- Uncertain plant state trajectory `x(k)` starting at `x₀` under control sequence `u` and
additive disturbance sequence `w`, represented via `Matrix.disturbanceTrajectory`. -/
def plantTraj [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k : ℕ) : n → ℝ :=
  Matrix.disturbanceTrajectory A B (1 : Matrix n n ℝ) x₀ u w k

/-- Definitional expression for `plantTraj`. -/
theorem plantTraj_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    plantTraj A B x₀ u w k =
      Matrix.disturbanceTrajectory A B (1 : Matrix n n ℝ) x₀ u w k := by rfl

/-- At `k = 0`, `plantTraj` equals the initial state `x₀`. -/
@[simp, grind =]
lemma plantTraj_zero [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    plantTraj A B x₀ u w 0 = x₀ := by rfl

/-- One-step recurrence for `plantTraj`. -/
@[simp, grind =]
lemma plantTraj_succ [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    plantTraj A B x₀ u w (k + 1) = plantStep A B (plantTraj A B x₀ u w k) (u k) (w k) := by
  simp [plantTraj, plantStep]

end PlantDynamics

/-! ### 2. Polyhedral obstacles, disjunctive avoidance, and Minkowski enlargement -/

section Obstacles

/-- A bounded open polyhedral obstacle `𝕆_ℓ = {y | ∀ a, (E_ℓ y)_a < f_ℓ,a}` in output space
`p → ℝ`. -/
@[ext]
structure PolytopeObstacle (p : Type*) [Fintype p] where
  /-- Number of half-space faces `q_ℓ`. -/
  q : ℕ
  /-- Face normal matrix `E_ℓ ∈ ℝ^{q_ℓ × p}`. -/
  E : Matrix (Fin q) p ℝ
  /-- Face offset vector `f_ℓ ∈ ℝ^{q_ℓ}`. -/
  f : Fin q → ℝ
  /-- Boundedness of the open obstacle polytope. -/
  bounded : Bornology.IsBounded {y : p → ℝ | ∀ a : Fin q, (E *ᵥ y) a < f a}

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Open polyhedral region occupied by a single obstacle `O`. -/
def PolytopeObstacle.interior (O : PolytopeObstacle p) : Set (p → ℝ) :=
  {y | ∀ a : Fin O.q, (O.E *ᵥ y) a < O.f a}

/-- Membership characterization for `PolytopeObstacle.interior`. -/
@[simp, grind =]
lemma PolytopeObstacle.mem_interior_iff (O : PolytopeObstacle p) (y : p → ℝ) :
    y ∈ O.interior ↔ ∀ a : Fin O.q, (O.E *ᵥ y) a < O.f a := Iff.rfl

/-- Union `𝕆 = ⋃_{ℓ=1}^H 𝕆_ℓ` of a finite family of `H` polyhedral obstacles. -/
def obstacleSet {H : ℕ} (O : Fin H → PolytopeObstacle p) : Set (p → ℝ) :=
  ⋃ l : Fin H, (O l).interior

/-- Definitional expression for `obstacleSet`. -/
theorem obstacleSet_def {H : ℕ} (O : Fin H → PolytopeObstacle p) :
    obstacleSet O = ⋃ l : Fin H, (O l).interior := by rfl

/-- Equivalence between obstacle avoidance `y ∉ 𝕆` and the disjunctive half-space condition
`∀ ℓ, ∃ a, f_{ℓ, a} ≤ (E_ℓ y)_a`. -/
theorem not_mem_obstacleSet_iff {H : ℕ} (O : Fin H → PolytopeObstacle p) (y : p → ℝ) :
    y ∉ obstacleSet O ↔ ∀ l : Fin H, ∃ a : Fin (O l).q, (O l).f a ≤ ((O l).E *ᵥ y) a := by
  simp only [obstacleSet, Set.mem_iUnion, PolytopeObstacle.mem_interior_iff, not_exists,
    not_forall, not_lt]

end Obstacles

section EnlargedObstacleAvoidance

variable {n p : Type*} [Fintype n]

/-- Characterization of avoidance of a Minkowski-enlarged obstacle set
`y ∉ Oset + ((fun z ↦ -(C *ᵥ z)) '' Zset)`: `y + C *ᵥ z ∉ Oset` for every `z ∈ Zset`. -/
theorem not_mem_add_neg_image_iff (Oset : Set (p → ℝ)) (C : Matrix p n ℝ)
    (Zset : Set (n → ℝ)) (y : p → ℝ) :
    y ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Zset) ↔ ∀ z ∈ Zset, y + C *ᵥ z ∉ Oset := by
  simp only [Set.mem_add, Set.mem_image, not_exists, not_and]
  constructor
  · intro h z hz hyz
    exact h (y + C *ᵥ z) hyz (-(C *ᵥ z)) ⟨z, hz, rfl⟩ (by abel)
  · rintro h o ho _ ⟨z, hz, rfl⟩ hy
    have heq : y + C *ᵥ z = o := by
      calc
        y + C *ᵥ z = (o + -(C *ᵥ z)) + C *ᵥ z := by rw [hy]
        _ = o := by abel
    exact h z hz (heq ▸ ho)

/-- If the nominal output `C *ᵥ x_p` avoids the enlarged obstacle `Oset ⊕ (-C) Zset` and the
tracking error `x - x_p` belongs to `Zset`, then the true output `C *ᵥ x` avoids `Oset`. -/
theorem not_mem_of_not_mem_add_neg_image {Oset : Set (p → ℝ)} {C : Matrix p n ℝ}
    {Zset : Set (n → ℝ)} {x x_p : n → ℝ}
    (hnom : C *ᵥ x_p ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Zset))
    (herr : x - x_p ∈ Zset) :
    C *ᵥ x ∉ Oset := by
  have havoid := (not_mem_add_neg_image_iff Oset C Zset (C *ᵥ x_p)).mp hnom (x - x_p) herr
  have hlin : C *ᵥ x_p + C *ᵥ (x - x_p) = C *ᵥ x := by
    rw [← Matrix.mulVec_add, add_sub_cancel]
  rwa [hlin] at havoid

end EnlargedObstacleAvoidance

/-! ### 3. Operating modes and mode-dependent disturbance bounds -/

section OperatingModes

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Low-layer controller operating region/mode `i` specified by convex polyhedral state and
input regions `𝕏_i`, `𝕌_i` and compact convex polyhedral disturbance bound `𝕎_i`. -/
@[ext]
structure OperatingMode (n m : Type*) where
  /-- Mode state operating region `𝕏_i`. -/
  stateSet : Set (n → ℝ)
  /-- Mode input operating region `𝕌_i`. -/
  inputSet : Set (m → ℝ)
  /-- Mode disturbance bound `𝕎_i`. -/
  distSet : Set (n → ℝ)
  /-- `𝕏_i` is a convex polyhedron. -/
  stateSet_poly : TauCeti.IsConvexPolyhedron stateSet
  /-- `𝕌_i` is a convex polyhedron. -/
  inputSet_poly : TauCeti.IsConvexPolyhedron inputSet
  /-- `𝕎_i` is a convex polyhedron. -/
  distSet_poly : TauCeti.IsConvexPolyhedron distSet
  /-- `𝕎_i` is compact. -/
  distSet_compact : IsCompact distSet

/-- Every operating mode `i` lies inside the global state and input constraint sets
`Xset`, `Uset`. -/
@[expose]
def ValidModeFamily {Nw : ℕ} (Xset : Set (n → ℝ)) (Uset : Set (m → ℝ))
    (modes : Fin Nw → OperatingMode n m) : Prop :=
  ∀ i : Fin Nw, (modes i).stateSet ⊆ Xset ∧ (modes i).inputSet ⊆ Uset

/-- Mode-dependent disturbance bound (Assumption 1): whenever `(x, u) ∈ 𝕏_i × 𝕌_i`, the realized
disturbance satisfies `w ∈ 𝕎_i`. -/
@[expose]
def ModeDisturbanceBounded {Nw : ℕ} (modes : Fin Nw → OperatingMode n m)
    (x : n → ℝ) (u : m → ℝ) (w : n → ℝ) : Prop :=
  ∀ i : Fin Nw, x ∈ (modes i).stateSet → u ∈ (modes i).inputSet → w ∈ (modes i).distSet

end OperatingModes

/-! ### 4. Multi-rate planning dynamics and controllability -/

section MultiRateDefs

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Multi-rate planning state transition matrix `A_p = A ^ M` over `M` fast steps. -/
def planStateMat (A : Matrix n n ℝ) (M : ℕ) : Matrix n n ℝ :=
  A ^ M

/-- Definitional expression for `planStateMat`. -/
theorem planStateMat_def (A : Matrix n n ℝ) (M : ℕ) :
    planStateMat A M = A ^ M := by rfl

/-- Zero-horizon planning state matrix `A ^ 0 = 1`. -/
@[simp, grind =]
lemma planStateMat_zero (A : Matrix n n ℝ) :
    planStateMat A 0 = 1 := pow_zero A

/-- Multi-rate planning input matrix `B_p = ∑_{i=0}^{M-1} A^i B` for piecewise-constant input
over `M` fast steps. -/
def planInputMat (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    Matrix n m ℝ :=
  ∑ i ∈ Finset.range M, A ^ i * B

/-- Definitional expression for `planInputMat`. -/
theorem planInputMat_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    planInputMat A B M = ∑ i ∈ Finset.range M, A ^ i * B := by rfl

/-- Zero-horizon planning input matrix `0`. -/
@[simp, grind =]
lemma planInputMat_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    planInputMat A B 0 = 0 := by
  simp [planInputMat]

end MultiRateDefs

section MultiRatePlanning

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma finset_sum_mulVec {R ι r c : Type*} [Semiring R] [Fintype c]
    (s : Finset ι) (f : ι → Matrix r c R) (v : c → R) :
    (∑ i ∈ s, f i) *ᵥ v = ∑ i ∈ s, f i *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-- Exact single-period multi-rate rollout: applying constant input `u_p` for `M` fast steps from
`x₀` reaches `A_p x₀ + B_p u_p`. -/
theorem controlTrajectory_const_period
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u_p : m → ℝ) (M : ℕ) :
    Matrix.controlTrajectory A B x₀ (fun _ ↦ u_p) M =
      planStateMat A M *ᵥ x₀ + planInputMat A B M *ᵥ u_p := by
  induction M with
  | zero =>
    simp [planStateMat, planInputMat]
  | succ M ih =>
    rw [Matrix.controlTrajectory_succ, ih, planStateMat, planStateMat, pow_succ',
      Matrix.mulVec_add, ← Matrix.mulVec_mulVec, planInputMat, planInputMat,
      finset_sum_mulVec, finset_sum_mulVec, Finset.sum_range_succ']
    have hsum :
        A *ᵥ (∑ i ∈ Finset.range M, (A ^ i * B) *ᵥ u_p) =
          ∑ i ∈ Finset.range M, (A ^ (i + 1) * B) *ᵥ u_p := by
      have hlin : ∀ v : n → ℝ, A *ᵥ v = (A.mulVecLin) v := fun _ ↦ rfl
      simp_rw [hlin, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change A *ᵥ ((A ^ i * B) *ᵥ u_p) = (A ^ (i + 1) * B) *ᵥ u_p
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    rw [hsum]
    simp only [pow_zero, Matrix.one_mul]
    abel

/-- Multi-period multi-rate rollout: holding `u_p k` constant on each block `[k M, (k + 1) M)`
matches the slow-rate trajectory under `(A_p, B_p)` at every multiple `k * M`. -/
theorem controlTrajectory_const_mul
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u_p : ℕ → m → ℝ) (M k : ℕ) :
    Matrix.controlTrajectory A B x₀ (fun t ↦ u_p (t / M)) (k * M) =
      Matrix.controlTrajectory (planStateMat A M) (planInputMat A B M) x₀ u_p k := by
  by_cases hM : M = 0
  · subst hM
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Nat.mul_zero, Matrix.controlTrajectory_zero, Matrix.controlTrajectory_succ,
        planStateMat, pow_zero, Matrix.one_mulVec, planInputMat, Finset.range_zero,
        Finset.sum_empty, Matrix.zero_mulVec, add_zero] at ih ⊢
      exact ih
  · induction k with
    | zero =>
      simp
    | succ k ih =>
      have hidx : (k + 1) * M = k * M + M := Nat.succ_mul k M
      rw [hidx, Matrix.controlTrajectory_add_time, ih, Matrix.controlTrajectory_succ]
      have hcongr :
          Matrix.controlTrajectory A B
              (Matrix.controlTrajectory (planStateMat A M) (planInputMat A B M) x₀ u_p k)
              (fun j ↦ u_p ((k * M + j) / M)) M =
            Matrix.controlTrajectory A B
              (Matrix.controlTrajectory (planStateMat A M) (planInputMat A B M) x₀ u_p k)
              (fun _ ↦ u_p k) M := by
        refine Matrix.controlTrajectory_congr fun j hj ↦ ?_
        have hdiv : (k * M + j) / M = k := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hM), Nat.div_eq_of_lt hj, add_zero]
        rw [hdiv]
      rw [hcongr, controlTrajectory_const_period]

/-- Controllability of the slow multi-rate pair `(A_p, B_p)` implies controllability of the
fast pair `(A, B)`, proved via the Popov--Belevitch--Hautus (PBH) left-eigenvector criterion. -/
theorem isControllable_of_isControllable_plan
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ}
    (hplan : Matrix.IsControllable (planStateMat A M) (planInputMat A B M)) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_real_iff_pbh] at hplan ⊢
  intro lam v hv hAv hBv
  have hpow : ∀ k : ℕ, ((A ^ k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (lam ^ k) • v := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, hAv, smul_smul, pow_succ, mul_comm]
  have hAp : ((planStateMat A M)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (lam ^ M) • v := by
    simpa [planStateMat] using hpow M
  have hBp : ((planInputMat A B M)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    have hsum :
        ((planInputMat A B M)ᵀ.map (algebraMap ℝ ℂ)) =
          ∑ i ∈ Finset.range M,
            (Bᵀ.map (algebraMap ℝ ℂ)) * ((A ^ i)ᵀ.map (algebraMap ℝ ℂ)) := by
      ext a b
      simp [planInputMat, Matrix.sum_apply, Matrix.mul_apply, -Matrix.transpose_pow, mul_comm]
    rw [hsum, finset_sum_mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, hpow i, Matrix.mulVec_smul, hBv, smul_zero]
  exact hplan (lam ^ M) v hv hAp hBp

end MultiRatePlanning

/-! ### 5. Precision contracts between planning and tracking layers -/

section Contracts

variable {n : Type*}

/-- Precision contract set `ℤ_i` specifying the guaranteed closed-loop tracking error bound at
planning instants `k = k_p M`. -/
@[ext]
structure ContractSet (n : Type*) where
  /-- Tracking error bound set `ℤ_i`. -/
  set : Set (n → ℝ)
  /-- `ℤ_i` is a convex polyhedron. -/
  poly : TauCeti.IsConvexPolyhedron set
  /-- `ℤ_i` is compact. -/
  compact : IsCompact set

/-- Contract satisfaction at a planning instant: `x((k_p + 1) M) - x_p(k_p + 1) ∈ ℤ_i`. -/
def SatisfiesContract (Z : ContractSet n) (x_plant x_plan : n → ℝ) : Prop :=
  x_plant - x_plan ∈ Z.set

/-- Definitional equality for `SatisfiesContract`. -/
theorem satisfiesContract_def (Z : ContractSet n) (x_plant x_plan : n → ℝ) :
    SatisfiesContract Z x_plant x_plan = (x_plant - x_plan ∈ Z.set) := by rfl

/-- Characterization of `SatisfiesContract`. -/
@[simp, grind =]
lemma satisfiesContract_iff (Z : ContractSet n) (x_plant x_plan : n → ℝ) :
    SatisfiesContract Z x_plant x_plan ↔ x_plant - x_plan ∈ Z.set := by rfl

end Contracts

end Papers.arxiv_2203_14269
