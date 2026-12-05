module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions for Optimal Consensus Control Models on the Sphere

Core mathematical definitions and API lemmas for the controlled first-order and second-order
swarm sphere (generalized Kuramoto) models on `EuclideanSpace ℝ (Fin d)` from Hui Huang and
Hansol Park, *Optimal consensus control models on the sphere* (`arXiv:2208.05281`).

## Main declarations

* `Papers.arxiv_2208_05281.meanPos`, `maxVelNorm`, `IsOnSphereConfig`, `IsTangentConfig`:
  mean particle position, maximum speed, sphere and tangent-bundle configuration predicates.
* `Papers.arxiv_2208_05281.secondOrderVelRHS`, `IsSecondOrderSol`, `secondOrderCost`,
  `controlL2Max`, `smallnessLHS`, `velocityBoundConst`: second-order controlled swarm sphere
  dynamics, Carathéodory solution predicate, quadratic consensus-plus-energy cost, and a priori
  Bernoulli–Grönwall constants.
* `Papers.arxiv_2208_05281.firstOrderRHS`, `IsFirstOrderSol`, `firstOrderCost`: first-order
  controlled swarm sphere dynamics, Carathéodory solution predicate, and cost functional.
* `Papers.arxiv_2208_05281.firstOrderAdjointNegRHS`, `firstOrderGrad`,
  `secondOrderAdjointNegPosRHS`, `secondOrderAdjointNegVelRHS`, `secondOrderGrad`: corrected
  backward adjoint right-hand sides and exact $L^2$-gradients for the Pontryagin Minimum
  Principle.
* `Papers.arxiv_2208_05281.barzilaiBorweinStep`, `firstOrderBBUpdate`: Barzilai–Borwein
  gradient descent step for the first-order optimal control algorithm.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Section 1 & Section 2 & Section 3.1):
  - Eq. `(1.1)`, `(1.2)`: `uncontrolledFirstOrderRHS`,
    `uncontrolledSecondOrderVelRHS`.
  - Eq. `(2.1)`, `(2.2)`: `secondOrderVelRHS`,
    `IsSecondOrderSol`, `secondOrderCost`.
  - Eq. `(2.4)`: `smallnessLHS`, `velocityBoundConst`.
  - Eq. `(2.8)`–`(2.9)`:
    `secondOrderAdjointNegPosRHS`, `secondOrderAdjointNegVelRHS`, `secondOrderGrad`.
  - Eq. `(2.10)`–`(2.13)`: `firstOrderRHS`, `IsFirstOrderSol`, `firstOrderCost`,
    `firstOrderAdjointNegRHS`, `firstOrderGrad`.
  - Algorithm 1: `barzilaiBorweinStep`, `firstOrderBBUpdate`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2208_05281/Errata.lean` for
discrepancies in compiled equations `(2.8)`, `(2.12)`, `(2.13)` and the proof of Theorem 2.2.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2208_05281

/-! ### Particle configurations and admissible controls -/

section Configurations

variable {N d : ℕ}

/-- Mean position `x̄ = N⁻¹ ∑ j, x j` of an `N`-particle configuration in `ℝ^d`. -/
noncomputable def meanPos (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, x j

theorem meanPos_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    meanPos x = (N : ℝ)⁻¹ • ∑ j : Fin N, x j := by rfl

@[simp]
theorem meanPos_apply (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    meanPos x k = (N : ℝ)⁻¹ * ∑ j : Fin N, x j k := by
  simp [meanPos, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Maximum particle speed `V(t) = max_{i ∈ [N]} ‖v i‖`. -/
noncomputable def maxVelNorm [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖v i‖

theorem maxVelNorm_def [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    maxVelNorm v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖v i‖ := by rfl

theorem norm_le_maxVelNorm [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖v i‖ ≤ maxVelNorm v :=
  Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ i)

theorem maxVelNorm_le [NeZero N] {v : Fin N → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (h : ∀ i, ‖v i‖ ≤ C) : maxVelNorm v ≤ C :=
  Finset.sup'_le _ _ fun i _ ↦ h i

theorem maxVelNorm_nonneg [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxVelNorm v :=
  (norm_nonneg (v 0)).trans (norm_le_maxVelNorm v 0)

theorem norm_meanPos_le_one [NeZero N] {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ = 1) : ‖meanPos x‖ ≤ 1 := by
  rw [meanPos_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, x j‖
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j‖ := by gcongr; exact norm_sum_le _ _
    _ = (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by simp [hx]
    _ = 1 := by simp [hN.ne']

/-- Sphere configuration predicate: every particle position lies on the unit sphere `S^{d-1}`. -/
def IsOnSphereConfig (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, ‖x i‖ = 1

theorem isOnSphereConfig_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsOnSphereConfig x = ∀ i : Fin N, ‖x i‖ = 1 := by rfl

@[simp]
theorem isOnSphereConfig_iff (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsOnSphereConfig x ↔ ∀ i : Fin N, ‖x i‖ = 1 := by rfl

/-- Tangent-bundle configuration predicate `(x_i, v_i) ∈ T S^{d-1}`:
unit positions `‖x_i‖ = 1` and orthogonal velocities `⟪x_i, v_i⟫ = 0`. -/
def IsTangentConfig (x v : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, ‖x i‖ = 1 ∧ ⟪x i, v i⟫_ℝ = 0

theorem isTangentConfig_def (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsTangentConfig x v = ∀ i : Fin N, ‖x i‖ = 1 ∧ ⟪x i, v i⟫_ℝ = 0 := by rfl

@[simp]
theorem isTangentConfig_iff (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsTangentConfig x v ↔ ∀ i : Fin N, ‖x i‖ = 1 ∧ ⟪x i, v i⟫_ℝ = 0 := by rfl

/-- Admissibility of control signals `u_i ∈ L²([0, T]; ℝ^d)` for `i ∈ [N]`. -/
def IsAdmissibleControl (T : ℝ) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, MemLp (u i) 2 (volume.restrict (Icc (0 : ℝ) T))

theorem isAdmissibleControl_def (T : ℝ) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleControl T u = ∀ i : Fin N, MemLp (u i) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  rfl

@[simp]
theorem isAdmissibleControl_iff (T : ℝ) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleControl T u ↔ ∀ i : Fin N, MemLp (u i) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  rfl

/-- Maximum `L²([0, T]; ℝ^d)` norm `M = max_{i ∈ [N]} ‖u_i‖_{L²}` across all particles. -/
noncomputable def controlL2Max [NeZero N] (T : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.sqrt (∫ t in (0 : ℝ)..T, ‖u i t‖ ^ 2)

theorem controlL2Max_def [NeZero N] (T : ℝ) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    controlL2Max T u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.sqrt (∫ t in (0 : ℝ)..T, ‖u i t‖ ^ 2) := by
  rfl

theorem sqrt_integral_norm_sq_le_controlL2Max [NeZero N] (T : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    Real.sqrt (∫ t in (0 : ℝ)..T, ‖u i t‖ ^ 2) ≤ controlL2Max T u :=
  Finset.le_sup' (fun j ↦ Real.sqrt (∫ t in (0 : ℝ)..T, ‖u j t‖ ^ 2)) (Finset.mem_univ i)

theorem controlL2Max_nonneg [NeZero N] (T : ℝ) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ controlL2Max T u :=
  (Real.sqrt_nonneg _).trans (sqrt_integral_norm_sq_le_controlL2Max T u 0)

end Configurations

/-! ### Second-order swarm sphere model, cost, and smallness bounds -/

section SecondOrderDefs

variable {N d : ℕ}

/-- Uncontrolled first-order swarm sphere right-hand side with natural frequency matrices `Ω_i`
(Eq. `(1.1)`). -/
noncomputable def uncontrolledFirstOrderRHS (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (Matrix.mulVec (Ω i) (EuclideanSpace.equiv (Fin d) ℝ (x i))) +
    (κ / N) • ∑ k : Fin N, (x k - (⟪x i, x k⟫_ℝ / ‖x i‖ ^ 2) • x i)

theorem uncontrolledFirstOrderRHS_def (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    uncontrolledFirstOrderRHS κ Ω x i =
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (Matrix.mulVec (Ω i) (EuclideanSpace.equiv (Fin d) ℝ (x i))) +
        (κ / N) • ∑ k : Fin N, (x k - (⟪x i, x k⟫_ℝ / ‖x i‖ ^ 2) • x i) := by
  rfl

/-- Uncontrolled second-order swarm sphere velocity right-hand side (Eq. `(1.2)`). -/
noncomputable def uncontrolledSecondOrderVelRHS (m γ κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -(γ / m) • v i - (‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i +
    m⁻¹ • (EuclideanSpace.equiv (Fin d) ℝ).symm
      (Matrix.mulVec (Ω i) (EuclideanSpace.equiv (Fin d) ℝ (x i))) +
    (κ / (m * N)) • ∑ k : Fin N, (x k - (⟪x i, x k⟫_ℝ / ‖x i‖ ^ 2) • x i)

theorem uncontrolledSecondOrderVelRHS_def (m γ κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    uncontrolledSecondOrderVelRHS m γ κ Ω x v i =
      -(γ / m) • v i - (‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i +
        m⁻¹ • (EuclideanSpace.equiv (Fin d) ℝ).symm
          (Matrix.mulVec (Ω i) (EuclideanSpace.equiv (Fin d) ℝ (x i))) +
        (κ / (m * N)) • ∑ k : Fin N, (x k - (⟪x i, x k⟫_ℝ / ‖x i‖ ^ 2) • x i) := by
  rfl

/-- Controlled second-order swarm sphere velocity right-hand side (Eq. `(2.1)`):
`-(‖v_i‖² / ‖x_i‖²) x_i - (γ/m) v_i + (κ/(mN)) ∑_j (x_j - (⟪x_i,x_j⟫/‖x_i‖²) x_i)`
`+ (u_i - (⟪u_i,x_i⟫/‖x_i‖²) x_i)`. -/
noncomputable def secondOrderVelRHS (m γ κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  -(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i - (γ / m) • v i +
    (κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i) +
    (u i t - (⟪u i t, x i⟫_ℝ / ‖x i‖ ^ 2) • x i)

theorem secondOrderVelRHS_def (m γ κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    secondOrderVelRHS m γ κ u t x v i =
      -(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i - (γ / m) • v i +
        (κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i) +
        (u i t - (⟪u i t, x i⟫_ℝ / ‖x i‖ ^ 2) • x i) := by
  rfl

@[simp]
theorem secondOrderVelRHS_apply (m γ κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    secondOrderVelRHS m γ κ u t x v i =
      -(‖v i‖ ^ 2 / ‖x i‖ ^ 2) • x i - (γ / m) • v i +
        (κ / (m * N)) • ∑ j : Fin N, (x j - (⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2) • x i) +
        (u i t - (⟪u i t, x i⟫_ℝ / ‖x i‖ ^ 2) • x i) := by
  rfl

/-- Carathéodory solution `(x, v)` to the controlled second-order swarm sphere system `(2.1)` on
`[0, T]` with initial data `(x₀, v₀)` and control `u`. -/
def IsSecondOrderSol (m γ κ T : ℝ)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  AbsolutelyContinuousOnInterval v 0 T ∧
  x 0 = x₀ ∧ v 0 = v₀ ∧
  (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, x t i ≠ 0) ∧
  ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    HasDerivAt x (v t) t ∧ HasDerivAt v (secondOrderVelRHS m γ κ u t (x t) (v t)) t

theorem isSecondOrderSol_def (m γ κ T : ℝ)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderSol m γ κ T x₀ v₀ u x v =
      (AbsolutelyContinuousOnInterval x 0 T ∧
       AbsolutelyContinuousOnInterval v 0 T ∧
       x 0 = x₀ ∧ v 0 = v₀ ∧
       (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, x t i ≠ 0) ∧
       ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
         HasDerivAt x (v t) t ∧ HasDerivAt v (secondOrderVelRHS m γ κ u t (x t) (v t)) t) := by
  rfl

@[simp]
theorem isSecondOrderSol_iff (m γ κ T : ℝ)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderSol m γ κ T x₀ v₀ u x v ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      x 0 = x₀ ∧ v 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, x t i ≠ 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt x (v t) t ∧ HasDerivAt v (secondOrderVelRHS m γ κ u t (x t) (v t)) t := by
  rfl

/-- Second-order consensus-plus-energy cost functional `(2.2)`:
`J(u) = ∫₀ᵀ (1/N ∑_j ‖x_j - x̄‖²) dt + λ ∫₀ᵀ (1/N ∑_j ‖u_j‖²) dt`. -/
noncomputable def secondOrderCost (T lam : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x t j - meanPos (x t)‖ ^ 2) +
    lam * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖u j t‖ ^ 2

theorem secondOrderCost_def (T lam : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    secondOrderCost T lam x u =
      (∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x t j - meanPos (x t)‖ ^ 2) +
        lam * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖u j t‖ ^ 2 := by
  rfl

theorem secondOrderCost_nonneg {T lam : ℝ} (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ secondOrderCost T lam x u := by
  rw [secondOrderCost_def]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x t j - meanPos (x t)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ j : Fin N, ‖u j t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  exact add_nonneg h1 (mul_nonneg hlam h2)

/-- Combined initial-and-forcing envelope `V(0) + 2κT/m + 2M T^{1/2}` appearing in Theorem 2.1. -/
noncomputable def bernoulliAlpha [NeZero N] (m κ T : ℝ)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  maxVelNorm v₀ + 2 * κ * T / m + 2 * controlL2Max T u * Real.sqrt T

theorem bernoulliAlpha_def [NeZero N] (m κ T : ℝ)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    bernoulliAlpha m κ T v₀ u =
      maxVelNorm v₀ + 2 * κ * T / m + 2 * controlL2Max T u * Real.sqrt T := by
  rfl

theorem bernoulliAlpha_nonneg [NeZero N] {m κ T : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ bernoulliAlpha m κ T v₀ u := by
  rw [bernoulliAlpha_def]
  have hv := maxVelNorm_nonneg v₀
  have hM := controlL2Max_nonneg T u
  positivity

/-- Left-hand side of Theorem 2.1's smallness hypothesis:
`(m/γ) * (V(0) + 2κT/m + 2M T^{1/2}) * (exp(γT/m) - 1)`. -/
noncomputable def smallnessLHS [NeZero N] (m γ κ T : ℝ)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m / γ) * bernoulliAlpha m κ T v₀ u * (Real.exp (γ * T / m) - 1)

theorem smallnessLHS_def [NeZero N] (m γ κ T : ℝ)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    smallnessLHS m γ κ T v₀ u =
      (m / γ) * bernoulliAlpha m κ T v₀ u * (Real.exp (γ * T / m) - 1) := by
  rfl

/-- Explicit velocity upper bound `C_V` in `(2.4)` from Theorem 2.1. -/
noncomputable def velocityBoundConst [NeZero N] (m γ κ T : ℝ)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (γ * T / m) * bernoulliAlpha m κ T v₀ u / (1 - smallnessLHS m γ κ T v₀ u)

theorem velocityBoundConst_def [NeZero N] (m γ κ T : ℝ)
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    velocityBoundConst m γ κ T v₀ u =
      Real.exp (γ * T / m) * bernoulliAlpha m κ T v₀ u / (1 - smallnessLHS m γ κ T v₀ u) := by
  rfl

end SecondOrderDefs

/-! ### First-order swarm sphere model and cost -/

section FirstOrderDefs

variable {N d : ℕ}

/-- Controlled first-order swarm sphere right-hand side (Eq. `(2.10)`):
`(κ/N) ∑_k (x_k - ⟪x_i, x_k⟫ x_i) + (u_i - ⟪u_i, x_i⟫ x_i)`. -/
noncomputable def firstOrderRHS (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (κ / N) • ∑ k : Fin N, (x k - ⟪x i, x k⟫_ℝ • x i) + (u i t - ⟪u i t, x i⟫_ℝ • x i)

theorem firstOrderRHS_def (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    firstOrderRHS κ u t x i =
      (κ / N) • ∑ k : Fin N, (x k - ⟪x i, x k⟫_ℝ • x i) + (u i t - ⟪u i t, x i⟫_ℝ • x i) := by
  rfl

@[simp]
theorem firstOrderRHS_apply (κ : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    firstOrderRHS κ u t x i =
      (κ / N) • ∑ k : Fin N, (x k - ⟪x i, x k⟫_ℝ • x i) + (u i t - ⟪u i t, x i⟫_ℝ • x i) := by
  rfl

/-- Carathéodory solution `x` to the controlled first-order swarm sphere system `(2.10)` on
`[0, T]` with initial data `x₀` and control `u`. -/
def IsFirstOrderSol (κ T : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  x 0 = x₀ ∧
  ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt x (firstOrderRHS κ u t (x t)) t

theorem isFirstOrderSol_def (κ T : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderSol κ T x₀ u x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
       x 0 = x₀ ∧
       ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt x (firstOrderRHS κ u t (x t)) t) := by
  rfl

@[simp]
theorem isFirstOrderSol_iff (κ T : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderSol κ T x₀ u x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt x (firstOrderRHS κ u t (x t)) t := by
  rfl

/-- First-order cost functional `(2.11)`:
`J̃(u) = ∫₀ᵀ (1/N ∑_i (‖x_i - x̄‖² + λ ‖u_i‖²)) dt`. -/
noncomputable def firstOrderCost (T lam : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ i : Fin N, (‖x t i - meanPos (x t)‖ ^ 2 + lam * ‖u i t‖ ^ 2)

theorem firstOrderCost_def (T lam : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    firstOrderCost T lam x u =
      ∫ t in (0 : ℝ)..T,
        (N : ℝ)⁻¹ * ∑ i : Fin N, (‖x t i - meanPos (x t)‖ ^ 2 + lam * ‖u i t‖ ^ 2) := by
  rfl

theorem firstOrderCost_nonneg {T lam : ℝ} (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ firstOrderCost T lam x u := by
  rw [firstOrderCost_def]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _)))

end FirstOrderDefs

/-! ### Pontryagin adjoint equations, gradients, and Barzilai–Borwein step -/

section PMPDefs

variable {N d : ℕ}

/-- Corrected backward adjoint right-hand side `-dp_i/dt` for the first-order model (repairing
`-⟪x_i,x_j⟫ p_j ↦ -⟪x_i,x_j⟫ p_i` and `x_i - x̄ ⟪x_i,x̄⟫ ↦ x_i - x̄` in `(2.12)`). -/
noncomputable def firstOrderAdjointNegRHS (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (κ / N) • ∑ j : Fin N,
      (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p i) -
    ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t +
    ((2 : ℝ) / N) • (x t i - meanPos (x t))

theorem firstOrderAdjointNegRHS_def (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    firstOrderAdjointNegRHS κ x u t p i =
      (κ / N) • ∑ j : Fin N,
          (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p i) -
        ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t +
        ((2 : ℝ) / N) • (x t i - meanPos (x t)) := by
  rfl

/-- Corrected `L²`-gradient of `J̃` (repairing the sign of `⟪p_j, x_j⟫ x_j` in `(2.13)`):
`(∇ J̃(u))_i(t) = (2λ/N) u_i(t) + (p_i(t) - ⟪p_i(t), x_i(t)⟫ x_i(t))`. -/
noncomputable def firstOrderGrad (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x p : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ((2 * lam) / N) • u i t + (p t i - ⟪p t i, x t i⟫_ℝ • x t i)

theorem firstOrderGrad_def (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x p : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) :
    firstOrderGrad lam u x p i t =
      ((2 * lam) / N) • u i t + (p t i - ⟪p t i, x t i⟫_ℝ • x t i) := by
  rfl

/-- Corrected backward adjoint right-hand side `-dp_i/dt` for the second-order model (repairing
`-2/N (⟪x̄, x̄_i⟫ x̄ - x_i) ↦ -2/N (x̄ - x_i)` in `(2.8)`). -/
noncomputable def secondOrderAdjointNegPosRHS (m κ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  -(‖v t i‖ ^ 2) • q i +
    (κ / (m * N)) • ∑ j : Fin N,
      (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j - ⟪x t j, q j⟫_ℝ • x t j) -
    ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t -
    ((2 : ℝ) / N) • (meanPos (x t) - x t i)

theorem secondOrderAdjointNegPosRHS_def (m κ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    secondOrderAdjointNegPosRHS m κ x v u t q i =
      -(‖v t i‖ ^ 2) • q i +
        (κ / (m * N)) • ∑ j : Fin N,
          (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j - ⟪x t j, q j⟫_ℝ • x t j) -
        ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t -
        ((2 : ℝ) / N) • (meanPos (x t) - x t i) := by
  rfl

/-- Second-order backward adjoint right-hand side `-dq_i/dt` (Eq. `(2.8)`):
`p_i - 2 ⟪x_i, q_i⟫ v_i - (γ/m) q_i`. -/
noncomputable def secondOrderAdjointNegVelRHS (m γ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  p i - (2 * ⟪x t i, q i⟫_ℝ) • v t i - (γ / m) • q i

theorem secondOrderAdjointNegVelRHS_def (m γ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    secondOrderAdjointNegVelRHS m γ x v t p q i =
      p i - (2 * ⟪x t i, q i⟫_ℝ) • v t i - (γ / m) • q i := by
  rfl

/-- Exact `L²`-gradient of `J` (Eq. `(2.9)`):
`(∇ J(u))_i(t) = (2λ/N) u_i(t) + (q_i(t) - ⟪q_i(t), x_i(t)⟫ x_i(t))`. -/
noncomputable def secondOrderGrad (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x q : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ((2 * lam) / N) • u i t + (q t i - ⟪q t i, x t i⟫_ℝ • x t i)

theorem secondOrderGrad_def (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x q : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) :
    secondOrderGrad lam u x q i t =
      ((2 * lam) / N) • u i t + (q t i - ⟪q t i, x t i⟫_ℝ • x t i) := by
  rfl

/-- Barzilai–Borwein step size `α_k` in Algorithm 1:
`⟪u_curr - u_prev, g_curr - g_prev⟫_{L²} / ‖g_curr - g_prev‖²_{L²}`. -/
noncomputable def barzilaiBorweinStep (T : ℝ)
    (uCurr uPrev gCurr gPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪uCurr i t - uPrev i t, gCurr i t - gPrev i t⟫_ℝ) /
    (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖gCurr i t - gPrev i t‖ ^ 2)

theorem barzilaiBorweinStep_def (T : ℝ)
    (uCurr uPrev gCurr gPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    barzilaiBorweinStep T uCurr uPrev gCurr gPrev =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ⟪uCurr i t - uPrev i t, gCurr i t - gPrev i t⟫_ℝ) /
        (∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖gCurr i t - gPrev i t‖ ^ 2) := by
  rfl

/-- One Barzilai–Borwein gradient-descent update `u_{k+1} = u_k - α_k ∇ J̃(u_k)`
from Algorithm 1. -/
noncomputable def firstOrderBBUpdate (T : ℝ)
    (uCurr uPrev gCurr gPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  uCurr i t - barzilaiBorweinStep T uCurr uPrev gCurr gPrev • gCurr i t

theorem firstOrderBBUpdate_def (T : ℝ)
    (uCurr uPrev gCurr gPrev : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) :
    firstOrderBBUpdate T uCurr uPrev gCurr gPrev i t =
      uCurr i t - barzilaiBorweinStep T uCurr uPrev gCurr gPrev • gCurr i t := by
  rfl

end PMPDefs

end Papers.arxiv_2208_05281
