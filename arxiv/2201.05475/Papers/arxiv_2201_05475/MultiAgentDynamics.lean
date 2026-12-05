module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingwei Meng, Zhen Zhang, Jérôme Darbon,
   George Em Karniadakis, "SympOCnet: Solving Optimal Control Problems with Applications to
   High-Dimensional Multiagent Path Planning Problems", arXiv:2201.05475,
   https://arxiv.org/abs/2201.05475, DOI: https://doi.org/10.1137/22m1472206. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Agent Path-Planning State Space, Speed-Limited Hamiltonians, and Pairwise Clearances

This module formalizes the multi-agent configuration Hilbert space, minimum-energy running cost,
affine kinetic-energy lower bound, closed-form speed-limited single-drone and multi-drone
Pontryagin Hamiltonians, pairwise inter-drone collision avoidance constraints, and minimal
normalized grid distance from Section 5 of Meng, Zhang, Darbon, and Karniadakis, *SympOCnet:
Solving Optimal Control Problems with Applications to High-Dimensional Multiagent Path Planning
Problems* (`arXiv:2201.05475`), proved under standard Lean axioms.

## Main declarations

* **Multi-agent space, running cost, and affine lower bound**:
  `Papers.arxiv_2201_05475.MultiAgentSpace`, `Papers.arxiv_2201_05475.multiAgentEquiv`,
  `Papers.arxiv_2201_05475.multiDroneRunningCost`,
  `Papers.arxiv_2201_05475.multiDroneRunningCost_eq_sum`,
  `Papers.arxiv_2201_05475.scaledMultiDroneCost`, `Papers.arxiv_2201_05475.affineInterp`,
  `Papers.arxiv_2201_05475.kineticEnergy_affineInterp`,
  `Papers.arxiv_2201_05475.kineticEnergy_ge_affineInterp`.
* **Speed-limited single-drone and multi-drone Hamiltonians**:
  `Papers.arxiv_2201_05475.droneBallHamiltonian`, `Papers.arxiv_2201_05475.droneClampedVel`,
  `Papers.arxiv_2201_05475.sSup_inner_sub_half_norm_sq_closedBall`,
  `Papers.arxiv_2201_05475.hasFDerivAt_droneBallHamiltonian`,
  `Papers.arxiv_2201_05475.hasGradientAt_droneBallHamiltonian`,
  `Papers.arxiv_2201_05475.gradient_droneBallHamiltonian`,
  `Papers.arxiv_2201_05475.contDiff_one_droneBallHamiltonian`,
  `Papers.arxiv_2201_05475.convexOn_univ_droneBallHamiltonian`,
  `Papers.arxiv_2201_05475.multiDroneAdmissibleVel`,
  `Papers.arxiv_2201_05475.isCompact_multiDroneAdmissibleVel`,
  `Papers.arxiv_2201_05475.nonempty_multiDroneAdmissibleVel`,
  `Papers.arxiv_2201_05475.multiDroneHamiltonian`,
  `Papers.arxiv_2201_05475.sSup_multiDroneAdmissibleVel_eq`,
  `Papers.arxiv_2201_05475.contDiff_one_multiDroneHamiltonian`,
  `Papers.arxiv_2201_05475.convexOn_univ_multiDroneHamiltonian`,
  `Papers.arxiv_2201_05475.hasGradientAt_multiDroneHamiltonian`,
  `Papers.arxiv_2201_05475.gradient_multiDroneHamiltonian`.
* **Pairwise inter-drone collision avoidance and minimal normalized distance**:
  `Papers.arxiv_2201_05475.ball_inter_ball_nonempty_iff`,
  `Papers.arxiv_2201_05475.dronePairEquiv`, `Papers.arxiv_2201_05475.interDroneClearance`,
  `Papers.arxiv_2201_05475.contDiff_interDroneClearance`,
  `Papers.arxiv_2201_05475.interDroneClearance_lt_zero_iff`,
  `Papers.arxiv_2201_05475.forall_interDroneClearance_nonneg_iff`,
  `Papers.arxiv_2201_05475.minNormalizedDroneDist`,
  `Papers.arxiv_2201_05475.minNormalizedDroneDist_lt_one_iff`,
  `Papers.arxiv_2201_05475.one_le_minNormalizedDroneDist_iff`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2201.05475`:
* Multi-drone state/control spaces, running cost, scaled cost, and speed-limited Hamiltonian:
  `numerical_simpler.tex` lines 2–22; `numerical_multidrones.tex` line 15.
* Inter-drone pairwise collision-avoidance constraint map and
  minimal normalized pairwise distance:
  `numerical_simpler.tex` lines 35–43; `numerical_multidrones.tex` lines 9–19.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05475

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Multi-agent Hilbert configuration space, kinetic energy, and affine lower bound -/

/-- Configuration Hilbert space of `M` agents in `ℝ^d`, modeled as
`PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))`. -/
abbrev MultiAgentSpace (M d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))

/-- Canonical linear isometric equivalence between `MultiAgentSpace M d` and
`EuclideanSpace ℝ (Fin (M * d))` indexed via `finProdFinEquiv`. -/
noncomputable def multiAgentEquiv (M d : ℕ) :
    MultiAgentSpace M d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (M * d)) :=
  { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    invFun := fun y ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ y (finProdFinEquiv (i, j))
    map_add' := fun _ _ ↦ by ext k; simp
    map_smul' := fun _ _ ↦ by ext k; simp
    left_inv := fun _ ↦ by ext i j; simp only [Equiv.symm_apply_apply]
    right_inv := fun y ↦ by ext k; exact congr_arg y.ofLp (finProdFinEquiv.apply_symm_apply k)
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2]
      change ∑ k : Fin (M * d), ‖x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2 = _
      rw [← finProdFinEquiv.sum_comp
        (fun k : Fin (M * d) ↦ ‖x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2)]
      simp only [Equiv.symm_apply_apply]
      exact Fintype.sum_prod_type fun p : Fin M × Fin d ↦ ‖x p.1 p.2‖ ^ 2 }

lemma multiAgentEquiv_def (M d : ℕ) (x : MultiAgentSpace M d) :
    multiAgentEquiv M d x =
      WithLp.toLp 2 fun k ↦ x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =]
lemma multiAgentEquiv_apply (M d : ℕ) (x : MultiAgentSpace M d) (k : Fin (M * d)) :
    multiAgentEquiv M d x k = x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Coordinate evaluation of `multiAgentEquiv M d x` at `finProdFinEquiv (i, j)`. -/
theorem multiAgentEquiv_apply_finProdFinEquiv (M d : ℕ) (x : MultiAgentSpace M d)
    (i : Fin M) (j : Fin d) :
    multiAgentEquiv M d x (finProdFinEquiv (i, j)) = x i j := by simp

@[simp, grind =] lemma multiAgentEquiv_symm_apply (M d : ℕ) (y : EuclideanSpace ℝ (Fin (M * d)))
    (i : Fin M) (j : Fin d) :
    (multiAgentEquiv M d).symm y i j = y (finProdFinEquiv (i, j)) := by rfl

/-- `multiAgentEquiv` preserves the Hilbert norm. -/
theorem multiAgentEquiv_norm (M d : ℕ) (x : MultiAgentSpace M d) :
    ‖multiAgentEquiv M d x‖ = ‖x‖ := (multiAgentEquiv M d).norm_map x

/-- `multiAgentEquiv` preserves the real inner product. -/
theorem multiAgentEquiv_inner (M d : ℕ) (x y : MultiAgentSpace M d) :
    ⟪multiAgentEquiv M d x, multiAgentEquiv M d y⟫ = ⟪x, y⟫ :=
  (multiAgentEquiv M d).inner_map_map x y

/-- Multi-drone quadratic kinetic-energy running cost `(1 / 2) * ‖v‖ ^ 2`. -/
noncomputable def multiDroneRunningCost {M d : ℕ} (v : MultiAgentSpace M d) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2

lemma multiDroneRunningCost_def {M d : ℕ} :
    multiDroneRunningCost (M := M) (d := d) = fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by rfl

@[simp, grind =] lemma multiDroneRunningCost_apply {M d : ℕ} (v : MultiAgentSpace M d) :
    multiDroneRunningCost v = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by rfl

/-- Separable decomposition of `multiDroneRunningCost` across the `M` agents. -/
theorem multiDroneRunningCost_eq_sum {M d : ℕ} (v : MultiAgentSpace M d) :
    multiDroneRunningCost v = ∑ i : Fin M, (1 / 2 : ℝ) * ‖v i‖ ^ 2 := by
  rw [multiDroneRunningCost_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]

/-- Per-drone scaled trajectory kinetic-energy cost
`(1 / M) * ∫ t in 0..T, (1 / 2) * ‖deriv x t‖ ^ 2` on `[0, T]`. -/
noncomputable def scaledMultiDroneCost {M d : ℕ} (T : ℝ) (x : ℝ → MultiAgentSpace M d) : ℝ :=
  (1 / (M : ℝ)) * ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2

lemma scaledMultiDroneCost_def {M d : ℕ} (T : ℝ) :
    scaledMultiDroneCost (M := M) (d := d) T =
      fun x ↦ (1 / (M : ℝ)) * ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by rfl

@[simp, grind =] lemma scaledMultiDroneCost_apply {M d : ℕ} (T : ℝ)
    (x : ℝ → MultiAgentSpace M d) :
    scaledMultiDroneCost T x =
      (1 / (M : ℝ)) * ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by rfl

/-- Constant-velocity affine trajectory `x₀ + (t / T) • (xT - x₀)` interpolating between `x₀` at
`t = 0` and `xT` at `t = T` (`T ≠ 0`). -/
noncomputable def affineInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ xT : E) (T t : ℝ) : E :=
  x₀ + (t / T) • (xT - x₀)

lemma affineInterp_def {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ xT : E) (T : ℝ) :
    affineInterp x₀ xT T = fun t ↦ x₀ + (t / T) • (xT - x₀) := by rfl

@[simp, grind =] lemma affineInterp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ xT : E) (T t : ℝ) : affineInterp x₀ xT T t = x₀ + (t / T) • (xT - x₀) := by rfl

/-- Initial value `affineInterp x₀ xT T 0 = x₀`. -/
theorem affineInterp_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ xT : E) (T : ℝ) :
    affineInterp x₀ xT T 0 = x₀ := by simp

/-- Terminal value `affineInterp x₀ xT T T = xT` when `T ≠ 0`. -/
theorem affineInterp_self {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ xT : E) {T : ℝ}
    (hT : T ≠ 0) : affineInterp x₀ xT T T = xT := by simp [div_self hT]

/-- Time derivative of `affineInterp x₀ xT T` at every `t : ℝ`. -/
theorem hasDerivAt_affineInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ xT : E) (T t : ℝ) :
    HasDerivAt (affineInterp x₀ xT T) ((1 / T) • (xT - x₀)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := by
    simpa [one_div] using (hasDerivAt_id t).div_const T
  simpa [affineInterp_def] using (hlin.smul_const (xT - x₀)).const_add x₀

/-- Explicit `deriv` of `affineInterp x₀ xT T`. -/
theorem deriv_affineInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ xT : E) (T t : ℝ) :
    deriv (affineInterp x₀ xT T) t = (1 / T) • (xT - x₀) :=
  (hasDerivAt_affineInterp x₀ xT T t).deriv

/-- Exact kinetic energy `‖xT - x₀‖ ^ 2 / (2 * T)` of `affineInterp x₀ xT T` on `[0, T]`
(`0 < T`). -/
theorem kineticEnergy_affineInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (x₀ xT : E) :
    ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖deriv (affineInterp x₀ xT T) t‖ ^ 2 =
      ‖xT - x₀‖ ^ 2 / (2 * T) := by
  have hderiv : ∀ t : ℝ, (1 / 2 : ℝ) * ‖deriv (affineInterp x₀ xT T) t‖ ^ 2 =
      (1 / 2 : ℝ) * (1 / T) ^ 2 * ‖xT - x₀‖ ^ 2 := fun t ↦ by
    rw [deriv_affineInterp, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hT.le), mul_pow]
    ring
  simp_rw [hderiv]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hT.ne']

/-- **Minimum-energy lower bound for inner-product-space curves.** For `0 < T`, any continuous
curve `x : ℝ → E` on `[0, T]` into a real inner product space `E` with `x 0 = x₀`, `x T = xT`,
derivative `v` on `(0, T)`, and Bochner-integrable `v` and `‖v‖ ^ 2` on `0..T` has kinetic energy
at least `‖xT - x₀‖ ^ 2 / (2 * T)`. -/
theorem kineticEnergy_ge_affineInterp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {x₀ xT : E} {x v : ℝ → E}
    (hcont : ContinuousOn x (Icc 0 T)) (hx0 : x 0 = x₀) (hxT : x T = xT)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (hv_int : IntervalIntegrable v volume 0 T)
    (hv2_int : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T) :
    ‖xT - x₀‖ ^ 2 / (2 * T) ≤ ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by
  let w : E := (1 / T) • (xT - x₀)
  have h_inner_int : IntervalIntegrable (fun t ↦ ⟪w, v t⟫) volume 0 T :=
    ⟨(innerSL ℝ w).integrable_comp hv_int.1, (innerSL ℝ w).integrable_comp hv_int.2⟩
  have h_inner_eq : ∫ t in (0 : ℝ)..T, ⟪w, v t⟫ = ‖xT - x₀‖ ^ 2 / T := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((innerSL ℝ w).continuous.comp_continuousOn hcont)
      (fun t ht ↦ (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t (hderiv t ht)) h_inner_int
    simp only [Function.comp_apply, innerSL_apply_apply, hxT, hx0, ← inner_sub_right] at hftc
    rw [hftc, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖v t - w‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ by positivity
  have hsplit : ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖v t - w‖ ^ 2 =
      (∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ‖v t‖ ^ 2) - ‖xT - x₀‖ ^ 2 / (2 * T) := by
    have h_eq : (fun t ↦ (1 / 2 : ℝ) * ‖v t - w‖ ^ 2) =
        fun t ↦ ((1 / 2 : ℝ) * ‖v t‖ ^ 2 - ⟪w, v t⟫) + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      ext t; rw [norm_sub_sq_real, real_inner_comm]; ring
    rw [h_eq, intervalIntegral.integral_add ((hv2_int.const_mul (1 / 2 : ℝ)).sub h_inner_int)
      intervalIntegrable_const, intervalIntegral.integral_sub (hv2_int.const_mul (1 / 2 : ℝ))
      h_inner_int, intervalIntegral.integral_const_mul, h_inner_eq,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show ‖w‖ ^ 2 = (1 / T) ^ 2 * ‖xT - x₀‖ ^ 2 by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hT.le), mul_pow]]
    field_simp [hT.ne']; ring
  linarith

/-! ### 2. Closed-form speed-limited single-drone and multi-drone Hamiltonians -/

section SingleDroneDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Closed-form single-agent speed-limited Hamiltonian, equal to `(1 / 2) * ‖p‖ ^ 2` for
`‖p‖ ≤ C_v` and `C_v * ‖p‖ - C_v ^ 2 / 2` for `‖p‖ > C_v`. -/
noncomputable def droneBallHamiltonian (C_v : ℝ) (p : E) : ℝ :=
  if ‖p‖ ≤ C_v then (1 / 2 : ℝ) * ‖p‖ ^ 2 else C_v * ‖p‖ - C_v ^ 2 / 2

lemma droneBallHamiltonian_def (C_v : ℝ) :
    droneBallHamiltonian (E := E) C_v =
      fun p ↦ if ‖p‖ ≤ C_v then (1 / 2 : ℝ) * ‖p‖ ^ 2 else C_v * ‖p‖ - C_v ^ 2 / 2 := by rfl

lemma droneBallHamiltonian_apply (C_v : ℝ) (p : E) :
    droneBallHamiltonian C_v p =
      if ‖p‖ ≤ C_v then (1 / 2 : ℝ) * ‖p‖ ^ 2 else C_v * ‖p‖ - C_v ^ 2 / 2 := by rfl

@[simp, grind =] lemma droneBallHamiltonian_of_le {C_v : ℝ} {p : E} (h : ‖p‖ ≤ C_v) :
    droneBallHamiltonian C_v p = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by simp [droneBallHamiltonian_apply, h]

@[simp, grind =] lemma droneBallHamiltonian_of_gt {C_v : ℝ} {p : E} (h : C_v < ‖p‖) :
    droneBallHamiltonian C_v p = C_v * ‖p‖ - C_v ^ 2 / 2 := by
  simp [droneBallHamiltonian_apply, not_le.mpr h]

section NormedSpace

variable [NormedSpace ℝ E]

/-- Maximizing clamped velocity `p` for `‖p‖ ≤ C_v` and `(C_v / ‖p‖) • p` for `‖p‖ > C_v`. -/
noncomputable def droneClampedVel (C_v : ℝ) (p : E) : E :=
  if ‖p‖ ≤ C_v then p else (C_v / ‖p‖) • p

lemma droneClampedVel_def (C_v : ℝ) :
    droneClampedVel (E := E) C_v = fun p ↦ if ‖p‖ ≤ C_v then p else (C_v / ‖p‖) • p := by rfl

lemma droneClampedVel_apply (C_v : ℝ) (p : E) :
    droneClampedVel C_v p = if ‖p‖ ≤ C_v then p else (C_v / ‖p‖) • p := by rfl

@[simp, grind =] lemma droneClampedVel_of_le {C_v : ℝ} {p : E} (h : ‖p‖ ≤ C_v) :
    droneClampedVel C_v p = p := by simp [droneClampedVel_apply, h]

@[simp, grind =] lemma droneClampedVel_of_gt {C_v : ℝ} {p : E} (h : C_v < ‖p‖) :
    droneClampedVel C_v p = (C_v / ‖p‖) • p := by simp [droneClampedVel_apply, not_le.mpr h]

/-- For `0 ≤ C_v`, `droneClampedVel C_v p` lies in `Metric.closedBall 0 C_v`. -/
theorem droneClampedVel_mem_closedBall {C_v : ℝ} (hC : 0 ≤ C_v) (p : E) :
    droneClampedVel C_v p ∈ Metric.closedBall (0 : E) C_v := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases le_or_gt ‖p‖ C_v with hp | hp
  · rwa [droneClampedVel_of_le hp]
  · have hp_pos : 0 < ‖p‖ := hC.trans_lt hp
    rw [droneClampedVel_of_gt hp, norm_smul, Real.norm_of_nonneg (div_nonneg hC hp_pos.le),
      div_mul_cancel₀ _ hp_pos.ne']

/-- Continuity of the clamped velocity map `droneClampedVel C_v` for `0 ≤ C_v`. -/
theorem continuous_droneClampedVel {C_v : ℝ} (hC : 0 ≤ C_v) :
    Continuous (droneClampedVel C_v : E → E) := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hzero : (droneClampedVel 0 : E → E) = fun _ ↦ 0 := by
      ext p; rcases le_or_gt ‖p‖ 0 with hp | hp
      · rw [droneClampedVel_of_le hp, norm_le_zero_iff.mp hp]
      · rw [droneClampedVel_of_gt hp, zero_div, zero_smul]
    exact hzero ▸ continuous_const
  · have hformula : (droneClampedVel C_v : E → E) = fun p ↦ (C_v / max C_v ‖p‖) • p := by
      ext p; rcases le_or_gt ‖p‖ C_v with hp | hp
      · rw [droneClampedVel_of_le hp, max_eq_left hp, div_self hC_pos.ne', one_smul]
      · rw [droneClampedVel_of_gt hp, max_eq_right hp.le]
    rw [hformula]; refine Continuous.smul ?_ continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) fun p ↦
      (lt_of_lt_of_le hC_pos (le_max_left C_v ‖p‖)).ne'

end NormedSpace
end SingleDroneDefs

section SingleDroneHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluating `⟪v, p⟫ - (1 / 2) * ‖v‖ ^ 2` at `v = droneClampedVel C_v p` recovers
`droneBallHamiltonian C_v p` for `0 ≤ C_v`. -/
theorem inner_droneClampedVel_sub_half_norm_sq {C_v : ℝ} (hC : 0 ≤ C_v) (p : E) :
    ⟪droneClampedVel C_v p, p⟫ - (1 / 2 : ℝ) * ‖droneClampedVel C_v p‖ ^ 2 =
      droneBallHamiltonian C_v p := by
  rcases le_or_gt ‖p‖ C_v with hp | hp
  · rw [droneClampedVel_of_le hp, droneBallHamiltonian_of_le hp, real_inner_self_eq_norm_sq]; ring
  · have hp_pos : 0 < ‖p‖ := hC.trans_lt hp
    rw [droneClampedVel_of_gt hp, droneBallHamiltonian_of_gt hp, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (div_nonneg hC hp_pos.le), div_mul_cancel₀ _ hp_pos.ne']
    field_simp [hp_pos.ne']

/-- Pointwise Fenchel–Young bound on `Metric.closedBall 0 C_v`:
`⟪v, p⟫ - (1 / 2) * ‖v‖ ^ 2 ≤ droneBallHamiltonian C_v p`. -/
theorem inner_sub_half_norm_sq_le_droneBallHamiltonian {C_v : ℝ} {v : E}
    (hv : v ∈ Metric.closedBall (0 : E) C_v) (p : E) :
    ⟪v, p⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ droneBallHamiltonian C_v p := by
  have hv_norm : ‖v‖ ≤ C_v := by simpa [Metric.mem_closedBall] using hv
  rcases le_or_gt ‖p‖ C_v with hp | hp
  · rw [droneBallHamiltonian_of_le hp]
    have hsq : 0 ≤ ‖v - p‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at hsq; linarith
  · rw [droneBallHamiltonian_of_gt hp]
    have hcs : ⟪v, p⟫ ≤ ‖v‖ * ‖p‖ := real_inner_le_norm v p
    have hgap : 0 ≤ (C_v - ‖v‖) * (‖p‖ - (C_v + ‖v‖) / 2) :=
      mul_nonneg (sub_nonneg.mpr hv_norm) (by linarith)
    nlinarith

/-- Equality holds in `inner_sub_half_norm_sq_le_droneBallHamiltonian` on
`Metric.closedBall 0 C_v` if and only if `v = droneClampedVel C_v p`. -/
theorem inner_sub_half_norm_sq_eq_droneBallHamiltonian_iff {C_v : ℝ} {v : E}
    (hv : v ∈ Metric.closedBall (0 : E) C_v) (p : E) :
    ⟪v, p⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2 = droneBallHamiltonian C_v p ↔
      v = droneClampedVel C_v p := by
  have hv_norm : ‖v‖ ≤ C_v := by simpa [Metric.mem_closedBall] using hv
  have hC : 0 ≤ C_v := (norm_nonneg v).trans hv_norm
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact inner_droneClampedVel_sub_half_norm_sq hC p⟩
  rcases le_or_gt ‖p‖ C_v with hp | hp
  · rw [droneBallHamiltonian_of_le hp] at heq; rw [droneClampedVel_of_le hp]
    have hsq : ‖v - p‖ ^ 2 = 0 := by rw [norm_sub_sq_real]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · have hp_pos : 0 < ‖p‖ := hC.trans_lt hp
    rw [droneBallHamiltonian_of_gt hp] at heq; rw [droneClampedVel_of_gt hp]
    have hcs : 0 ≤ ‖v‖ * ‖p‖ - ⟪v, p⟫ := sub_nonneg.mpr (real_inner_le_norm v p)
    have hfac : 0 < ‖p‖ - (C_v + ‖v‖) / 2 := by linarith
    have hprod_nonneg : 0 ≤ (C_v - ‖v‖) * (‖p‖ - (C_v + ‖v‖) / 2) :=
      mul_nonneg (sub_nonneg.mpr hv_norm) hfac.le
    have hprod_zero : (C_v - ‖v‖) * (‖p‖ - (C_v + ‖v‖) / 2) = 0 := by linarith
    have hv_eq_C : ‖v‖ = C_v := by rcases mul_eq_zero.mp hprod_zero with h1 | h2 <;> linarith
    have hinner_eq : ⟪v, p⟫ = C_v * ‖p‖ := by nlinarith
    have hdist : ‖v - (C_v / ‖p‖) • p‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hC hp_pos.le), div_mul_cancel₀ _ hp_pos.ne',
        hv_eq_C, hinner_eq]
      field_simp [hp_pos.ne']; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))

/-- Closed-form supremum identity on `Metric.closedBall 0 C_v` (`0 ≤ C_v`). -/
theorem sSup_inner_sub_half_norm_sq_closedBall {C_v : ℝ} (hC : 0 ≤ C_v) (p : E) :
    sSup ((fun v : E ↦ ⟪v, p⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2) '' Metric.closedBall 0 C_v) =
      droneBallHamiltonian C_v p := by
  refine IsGreatest.csSup_eq ⟨⟨droneClampedVel C_v p, droneClampedVel_mem_closedBall hC p,
    inner_droneClampedVel_sub_half_norm_sq hC p⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩; exact inner_sub_half_norm_sq_le_droneBallHamiltonian hv p

private lemma hasFDerivAt_of_eq_or_eq {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : G → F} {L : G →L[ℝ] F} {p : G}
    (hg : HasFDerivAt g L p) (hh : HasFDerivAt h L p)
    (hfp : f p = g p) (hhp : h p = g p) (hor : ∀ q, f q = g q ∨ f q = h q) :
    HasFDerivAt f L p := by
  rw [hasFDerivAt_iff_isLittleO] at hg hh ⊢
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hg.bound hc, hh.bound hc] with q hqg hqh
  rcases hor q with hq | hq <;> [simpa [hq, hfp] using hqg; simpa [hq, hfp, ← hhp] using hqh]

/-- Fréchet derivative of `droneBallHamiltonian C_v` for `0 < C_v`: at every `p : E`, the
derivative is `innerSL ℝ (droneClampedVel C_v p)`. -/
theorem hasFDerivAt_droneBallHamiltonian {C_v : ℝ} (hC : 0 < C_v) (p : E) :
    HasFDerivAt (droneBallHamiltonian C_v) (innerSL ℝ (droneClampedVel C_v p)) p := by
  have hquad : ∀ q : E, HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ q) q := by
    intro q; refine (((hasStrictFDerivAt_norm_sq q).hasFDerivAt).const_mul _).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, two_smul, innerSL_apply_apply, smul_eq_mul]; ring
  have hcone : ∀ q : E, 0 < ‖q‖ →
      HasFDerivAt (fun x : E ↦ C_v * ‖x‖ - C_v ^ 2 / 2) (innerSL ℝ ((C_v / ‖q‖) • q)) q := by
    intro q hq_pos
    have hsqrt_eq : (fun x : E ↦ ‖x‖) = (Real.sqrt ∘ fun x : E ↦ ‖x‖ ^ 2) :=
      funext fun x ↦ (Real.sqrt_sq (norm_nonneg x)).symm
    have hnorm : HasFDerivAt (fun x : E ↦ ‖x‖) ((1 / ‖q‖) • innerSL ℝ q) q := by
      rw [hsqrt_eq]
      refine (HasFDerivAt.comp q (Real.hasDerivAt_sqrt (sq_pos_of_pos hq_pos).ne').hasFDerivAt
        (hasStrictFDerivAt_norm_sq q).hasFDerivAt).congr_fderiv ?_
      ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, add_apply, Real.sqrt_sq (norm_nonneg q), two_smul, innerSL_apply_apply,
        smul_eq_mul]; ring
    refine ((hnorm.const_mul C_v).sub_const (C_v ^ 2 / 2)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  rcases lt_trichotomy ‖p‖ C_v with hp | hp | hp
  · rw [droneClampedVel_of_le hp.le]; refine (hquad p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with q hq
    exact droneBallHamiltonian_of_le hq.le
  · rw [droneClampedVel_of_le hp.le]
    have hcone_p : HasFDerivAt (fun x : E ↦ C_v * ‖x‖ - C_v ^ 2 / 2) (innerSL ℝ p) p := by
      simpa [hp, div_self hC.ne'] using hcone p (hp ▸ hC)
    refine hasFDerivAt_of_eq_or_eq (hquad p) hcone_p (droneBallHamiltonian_of_le hp.le)
      (by rw [hp]; ring) fun q ↦ ?_
    rcases le_or_gt ‖q‖ C_v with hq | hq
    · exact Or.inl (droneBallHamiltonian_of_le hq)
    · exact Or.inr (droneBallHamiltonian_of_gt hq)
  · rw [droneClampedVel_of_gt hp]; refine (hcone p (hC.trans hp)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
    exact droneBallHamiltonian_of_gt hq

/-- Riesz gradient of `droneBallHamiltonian C_v` (`0 < C_v`) in a real Hilbert space. -/
theorem hasGradientAt_droneBallHamiltonian [CompleteSpace E] {C_v : ℝ} (hC : 0 < C_v) (p : E) :
    HasGradientAt (droneBallHamiltonian C_v) (droneClampedVel C_v p) p :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_droneBallHamiltonian hC p)

/-- Explicit Riesz `gradient` of `droneBallHamiltonian C_v` (`0 < C_v`) in a real Hilbert
space. -/
theorem gradient_droneBallHamiltonian [CompleteSpace E] {C_v : ℝ} (hC : 0 < C_v) (p : E) :
    gradient (droneBallHamiltonian C_v) p = droneClampedVel C_v p :=
  (hasGradientAt_droneBallHamiltonian hC p).gradient

/-- Global `C¹` smoothness of `droneBallHamiltonian C_v` for `0 < C_v`. -/
theorem contDiff_one_droneBallHamiltonian {C_v : ℝ} (hC : 0 < C_v) :
    ContDiff ℝ 1 (droneBallHamiltonian C_v : E → ℝ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_droneBallHamiltonian hC p).differentiableAt, ?_⟩
  rw [show fderiv ℝ (droneBallHamiltonian C_v : E → ℝ) =
      fun p ↦ innerSL ℝ (droneClampedVel C_v p) from
    funext fun p ↦ ContinuousLinearMap.ext fun v ↦
      DFunLike.congr_fun (hasFDerivAt_droneBallHamiltonian hC p).fderiv v]
  exact (innerSL ℝ).continuous.comp (continuous_droneClampedVel hC.le)

/-- Convexity of `droneBallHamiltonian C_v` on `Set.univ` for `0 ≤ C_v`. -/
theorem convexOn_univ_droneBallHamiltonian {C_v : ℝ} (hC : 0 ≤ C_v) :
    ConvexOn ℝ univ (droneBallHamiltonian C_v : E → ℝ) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  let v := droneClampedVel C_v (a • p₁ + b • p₂)
  have hv : v ∈ Metric.closedBall (0 : E) C_v := droneClampedVel_mem_closedBall hC _
  have h1 := inner_sub_half_norm_sq_le_droneBallHamiltonian hv p₁
  have h2 := inner_sub_half_norm_sq_le_droneBallHamiltonian hv p₂
  have heq := (inner_droneClampedVel_sub_half_norm_sq hC (a • p₁ + b • p₂)).symm
  have hlin : ⟪v, a • p₁ + b • p₂⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2 =
      a * (⟪v, p₁⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2) + b * (⟪v, p₂⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hsum : (a + b) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by rw [hab, one_mul]
    linarith
  simp only [smul_eq_mul]
  exact (heq.trans hlin).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb))

end SingleDroneHamiltonian

section MultiDroneHamiltonian

/-- Product set `U^M` of admissible multi-drone velocities where each agent's velocity lies in
`Metric.closedBall 0 C_v`. -/
def multiDroneAdmissibleVel (M d : ℕ) (C_v : ℝ) : Set (MultiAgentSpace M d) :=
  {v | ∀ i : Fin M, v i ∈ Metric.closedBall 0 C_v}

lemma multiDroneAdmissibleVel_def (M d : ℕ) (C_v : ℝ) :
    multiDroneAdmissibleVel M d C_v = {v | ∀ i : Fin M, v i ∈ Metric.closedBall 0 C_v} := by rfl

@[simp, grind =] lemma mem_multiDroneAdmissibleVel_iff {M d : ℕ} {C_v : ℝ}
    {v : MultiAgentSpace M d} :
    v ∈ multiDroneAdmissibleVel M d C_v ↔ ∀ i : Fin M, v i ∈ Metric.closedBall 0 C_v := Iff.rfl

/-- Compactness of the admissible multi-drone velocity set `multiDroneAdmissibleVel M d C_v`. -/
theorem isCompact_multiDroneAdmissibleVel (M d : ℕ) (C_v : ℝ) :
    IsCompact (multiDroneAdmissibleVel M d C_v) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d))
  have heq : multiDroneAdmissibleVel M d C_v =
      e.symm '' (univ.pi fun _ : Fin M ↦ Metric.closedBall 0 C_v) := by
    ext v; exact ⟨fun hv ↦ ⟨e v, fun i _ ↦ hv i, e.symm_apply_apply v⟩,
      by rintro ⟨w, hw, rfl⟩ i; exact hw i (mem_univ i)⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).image e.symm.continuous

/-- Nonemptiness of `multiDroneAdmissibleVel M d C_v` when `0 ≤ C_v`. -/
theorem nonempty_multiDroneAdmissibleVel {M d : ℕ} {C_v : ℝ} (hC : 0 ≤ C_v) :
    (multiDroneAdmissibleVel M d C_v).Nonempty :=
  ⟨0, fun _ ↦ Metric.mem_closedBall_self hC⟩

/-- Separable speed-limited multi-drone Hamiltonian `∑ i : Fin M, droneBallHamiltonian C_v (p i)`.
-/
noncomputable def multiDroneHamiltonian {M d : ℕ} (C_v : ℝ) (p : MultiAgentSpace M d) : ℝ :=
  ∑ i : Fin M, droneBallHamiltonian C_v (p i)

lemma multiDroneHamiltonian_def {M d : ℕ} (C_v : ℝ) :
    multiDroneHamiltonian (M := M) (d := d) C_v =
      fun p ↦ ∑ i : Fin M, droneBallHamiltonian C_v (p i) := by rfl

@[simp, grind =] lemma multiDroneHamiltonian_apply {M d : ℕ} (C_v : ℝ) (p : MultiAgentSpace M d) :
    multiDroneHamiltonian C_v p = ∑ i : Fin M, droneBallHamiltonian C_v (p i) := by rfl

/-- Exact supremum representation of `multiDroneHamiltonian` over
`multiDroneAdmissibleVel M d C_v` for `0 ≤ C_v`. -/
theorem sSup_multiDroneAdmissibleVel_eq {M d : ℕ} {C_v : ℝ} (hC : 0 ≤ C_v)
    (p : MultiAgentSpace M d) :
    sSup ((fun v : MultiAgentSpace M d ↦ ⟪v, p⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2) ''
      multiDroneAdmissibleVel M d C_v) = multiDroneHamiltonian C_v p := by
  have hdecomp : ∀ v : MultiAgentSpace M d,
      ⟪v, p⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2 =
        ∑ i : Fin M, (⟪v i, p i⟫ - (1 / 2 : ℝ) * ‖v i‖ ^ 2) := fun v ↦ by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let vStar : MultiAgentSpace M d := WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v (p i)
  have hvStar_mem : vStar ∈ multiDroneAdmissibleVel M d C_v := fun i ↦
    droneClampedVel_mem_closedBall hC (p i)
  have hvStar_val : ⟪vStar, p⟫ - (1 / 2 : ℝ) * ‖vStar‖ ^ 2 = multiDroneHamiltonian C_v p := by
    rw [hdecomp, multiDroneHamiltonian_apply]
    exact Finset.sum_congr rfl fun i _ ↦ inner_droneClampedVel_sub_half_norm_sq hC (p i)
  refine IsGreatest.csSup_eq ⟨⟨vStar, hvStar_mem, hvStar_val⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩; dsimp only; rw [hdecomp, multiDroneHamiltonian_apply]
  exact Finset.sum_le_sum fun i _ ↦ inner_sub_half_norm_sq_le_droneBallHamiltonian (hv i) (p i)

/-- Global `C¹` smoothness of `multiDroneHamiltonian C_v` for `0 < C_v`. -/
theorem contDiff_one_multiDroneHamiltonian {M d : ℕ} {C_v : ℝ} (hC : 0 < C_v) :
    ContDiff ℝ 1 (multiDroneHamiltonian (M := M) (d := d) C_v) := by
  rw [multiDroneHamiltonian_def]
  exact ContDiff.sum fun i _ ↦
    (contDiff_one_droneBallHamiltonian hC).comp (contDiff_piLp_apply (p := 2) (i := i))

/-- Convexity of `multiDroneHamiltonian C_v` on `Set.univ` for `0 ≤ C_v`. -/
theorem convexOn_univ_multiDroneHamiltonian {M d : ℕ} {C_v : ℝ} (hC : 0 ≤ C_v) :
    ConvexOn ℝ univ (multiDroneHamiltonian (M := M) (d := d) C_v) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [multiDroneHamiltonian_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using
    (convexOn_univ_droneBallHamiltonian hC).2 (mem_univ (p₁ i)) (mem_univ (p₂ i)) ha hb hab

/-- Riesz gradient of `multiDroneHamiltonian C_v` (`0 < C_v`) on `MultiAgentSpace M d`. -/
theorem hasGradientAt_multiDroneHamiltonian {M d : ℕ} {C_v : ℝ} (hC : 0 < C_v)
    (p : MultiAgentSpace M d) :
    HasGradientAt (multiDroneHamiltonian C_v)
      (WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v (p i)) p := by
  rw [hasGradientAt_iff_hasFDerivAt, multiDroneHamiltonian_def]
  let proj := fun i : Fin M ↦
    PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d)) i
  have hsum : HasFDerivAt
      (fun q : MultiAgentSpace M d ↦ ∑ i : Fin M, droneBallHamiltonian C_v (q i))
      (∑ i : Fin M, (innerSL ℝ (droneClampedVel C_v (p i))).comp (proj i)) p :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      exact (hasFDerivAt_droneBallHamiltonian hC (p i)).comp p (proj i).hasFDerivAt
  refine hsum.congr_fderiv ?_; ext v; simp [proj, PiLp.inner_apply]

/-- Explicit Riesz `gradient` of `multiDroneHamiltonian C_v` (`0 < C_v`) on
`MultiAgentSpace M d`. -/
theorem gradient_multiDroneHamiltonian {M d : ℕ} {C_v : ℝ} (hC : 0 < C_v)
    (p : MultiAgentSpace M d) :
    gradient (multiDroneHamiltonian C_v) p =
      WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v (p i) :=
  (hasGradientAt_multiDroneHamiltonian hC p).gradient

end MultiDroneHamiltonian

/-! ### 3. Pairwise inter-drone collision avoidance and minimal normalized distance -/

/-- Two open balls `Metric.ball c₁ r₁` and `Metric.ball c₂ r₂` of positive radii in a real
seminormed space overlap if and only if `‖c₁ - c₂‖ < r₁ + r₂`. -/
theorem ball_inter_ball_nonempty_iff {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {c₁ c₂ : V} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂).Nonempty ↔ ‖c₁ - c₂‖ < r₁ + r₂ := by
  constructor
  · rintro ⟨z, hz₁, hz₂⟩; rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
    calc ‖c₁ - c₂‖ = ‖(c₁ - z) + (z - c₂)‖ := by abel_nf
      _ ≤ ‖z - c₁‖ + ‖z - c₂‖ := by simpa [norm_sub_rev c₁ z] using norm_add_le (c₁ - z) (z - c₂)
      _ < r₁ + r₂ := add_lt_add hz₁ hz₂
  · intro hlt
    have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    let t : ℝ := r₁ / (r₁ + r₂)
    have ht_pos : 0 < t := div_pos hr₁ hsum
    have h1t_eq : 1 - t = r₂ / (r₁ + r₂) := by dsimp [t]; field_simp [hsum.ne']; ring
    have h1t_pos : 0 < 1 - t := h1t_eq ▸ div_pos hr₂ hsum
    refine ⟨c₁ + t • (c₂ - c₁), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
      exact (mul_lt_mul_of_pos_left hlt ht_pos).trans_eq (div_mul_cancel₀ r₁ hsum.ne')
    · have hsub : c₁ + t • (c₂ - c₁) - c₂ = -((1 - t) • (c₂ - c₁)) := by
        rw [sub_smul, one_smul]; abel
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul,
        Real.norm_of_nonneg h1t_pos.le, norm_sub_rev]
      exact (mul_lt_mul_of_pos_left hlt h1t_pos).trans_eq
        (by rw [h1t_eq]; exact div_mul_cancel₀ r₂ hsum.ne')

/-- Canonical colexicographic bijection between strictly ordered agent pairs
`{p : Fin M × Fin M // p.1 < p.2}` and `Fin (M * (M - 1) / 2)` sending `(i, j)` with `i < j` to
`i + j * (j - 1) / 2`. -/
noncomputable def dronePairEquiv (M : ℕ) :
    {p : Fin M × Fin M // p.1 < p.2} ≃ Fin (M * (M - 1) / 2) :=
  have hsucc : ∀ j : ℕ, (j + 1) * j / 2 = j * (j - 1) / 2 + j := fun j ↦ by
    cases j with
    | zero => rfl
    | succ m =>
      have hmul : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
      simpa [hmul] using Nat.add_mul_div_right ((m + 1) * m) (m + 1) (by omega : 0 < 2)
  have hmono : ∀ a b : ℕ, a < b → a * (a - 1) / 2 + a ≤ b * (b - 1) / 2 := fun a b hab ↦ by
    induction b with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact (hsucc a).ge
      · exact (ih hlt).trans ((Nat.le_add_right _ m).trans_eq (hsucc m).symm)
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1.val + p.1.2.val * (p.1.2.val - 1) / 2, by
      have hij : p.1.1.val < p.1.2.val := p.2
      have hstep := hmono p.1.2.val M p.1.2.isLt; omega⟩)
    ⟨fun p₁ p₂ heq ↦ by
      have hval : p₁.1.1.val + p₁.1.2.val * (p₁.1.2.val - 1) / 2 =
          p₂.1.1.val + p₂.1.2.val * (p₂.1.2.val - 1) / 2 := congr_arg Fin.val heq
      have h1 : p₁.1.1.val < p₁.1.2.val := p₁.2; have h2 : p₂.1.1.val < p₂.1.2.val := p₂.2
      have hj_eq : p₁.1.2.val = p₂.1.2.val := by
        rcases lt_trichotomy p₁.1.2.val p₂.1.2.val with hlt | heqj | hgt
        · have hm := hmono _ _ hlt; omega
        · exact heqj
        · have hm := hmono _ _ hgt; omega
      have hi_eq : p₁.1.1.val = p₂.1.1.val := by rw [hj_eq] at hval; omega
      ext <;> [exact hi_eq; exact hj_eq],
    fun k ↦ by
      have hex : ∀ n (r : ℕ), r < n * (n - 1) / 2 →
          ∃ i j : ℕ, i < j ∧ j < n ∧ i + j * (j - 1) / 2 = r := fun n ↦ by
        induction n with
        | zero => intro r hr; simp at hr
        | succ m ih =>
          intro r hr; rw [show (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m from hsucc m] at hr
          rcases lt_or_ge r (m * (m - 1) / 2) with hlt | hge
          · obtain ⟨i, j, hij, hjm, heqr⟩ := ih r hlt
            exact ⟨i, j, hij, Nat.lt_succ_of_lt hjm, heqr⟩
          · exact ⟨r - m * (m - 1) / 2, m, by omega, Nat.lt_succ_self m, by omega⟩
      obtain ⟨i, j, hij, hjM, heqr⟩ := hex M k.val k.isLt
      exact ⟨⟨(⟨i, hij.trans hjM⟩, ⟨j, hjM⟩), Fin.lt_def.mpr hij⟩, Fin.ext heqr⟩⟩

@[simp, grind =] lemma val_dronePairEquiv (M : ℕ) (p : {p : Fin M × Fin M // p.1 < p.2}) :
    (dronePairEquiv M p).val = p.1.1.val + p.1.2.val * (p.1.2.val - 1) / 2 := by rfl

/-- Pairwise squared-distance inter-drone clearance map into `ℝ^{M (M - 1) / 2}` with components
`‖x_i - x_j‖ ^ 2 - (2 * C_d) ^ 2` for `i < j`. -/
noncomputable def interDroneClearance {M d : ℕ} (C_d : ℝ) (x : MultiAgentSpace M d) :
    EuclideanSpace ℝ (Fin (M * (M - 1) / 2)) :=
  WithLp.toLp 2 fun k ↦
    let p := (dronePairEquiv M).symm k; ‖x p.1.1 - x p.1.2‖ ^ 2 - (2 * C_d) ^ 2

lemma interDroneClearance_def {M d : ℕ} (C_d : ℝ) :
    interDroneClearance (M := M) (d := d) C_d = fun x ↦ WithLp.toLp 2 fun k ↦
      let p := (dronePairEquiv M).symm k; ‖x p.1.1 - x p.1.2‖ ^ 2 - (2 * C_d) ^ 2 := by rfl

lemma interDroneClearance_apply {M d : ℕ} (C_d : ℝ) (x : MultiAgentSpace M d)
    (k : Fin (M * (M - 1) / 2)) :
    interDroneClearance C_d x k =
      ‖x ((dronePairEquiv M).symm k).1.1 - x ((dronePairEquiv M).symm k).1.2‖ ^ 2 -
        (2 * C_d) ^ 2 := by rfl

@[simp, grind =] lemma interDroneClearance_dronePairEquiv {M d : ℕ} (C_d : ℝ)
    (x : MultiAgentSpace M d) {i j : Fin M} (hij : i < j) :
    interDroneClearance C_d x (dronePairEquiv M ⟨(i, j), hij⟩) =
      ‖x i - x j‖ ^ 2 - (2 * C_d) ^ 2 := by simp [interDroneClearance_apply]

/-- `C^∞` smoothness of `interDroneClearance C_d`. -/
theorem contDiff_interDroneClearance {M d : ℕ} (C_d : ℝ) :
    ContDiff ℝ ⊤ (interDroneClearance (M := M) (d := d) C_d) := by
  refine contDiff_euclidean.mpr fun k ↦ ?_
  let p := (dronePairEquiv M).symm k
  change ContDiff ℝ ⊤ (fun x : MultiAgentSpace M d ↦ ‖x p.1.1 - x p.1.2‖ ^ 2 - (2 * C_d) ^ 2)
  exact (((contDiff_piLp_apply (p := 2) (i := p.1.1)).sub
    (contDiff_piLp_apply (p := 2) (i := p.1.2))).norm_sq ℝ).sub contDiff_const

/-- For `0 < C_d` and `i < j`, `interDroneClearance C_d x` at pair `(i, j)` is strictly negative
if and only if the open drone balls of radius `C_d` around `x i` and `x j` overlap. -/
theorem interDroneClearance_lt_zero_iff {M d : ℕ} {C_d : ℝ} (hCd : 0 < C_d)
    (x : MultiAgentSpace M d) {i j : Fin M} (hij : i < j) :
    interDroneClearance C_d x (dronePairEquiv M ⟨(i, j), hij⟩) < 0 ↔
      (Metric.ball (x i) C_d ∩ Metric.ball (x j) C_d).Nonempty := by
  rw [interDroneClearance_dronePairEquiv, sub_lt_zero,
    sq_lt_sq₀ (norm_nonneg _) (by positivity), two_mul, ball_inter_ball_nonempty_iff hCd hCd]

/-- For `0 < C_d`, all components of `interDroneClearance C_d x` are nonnegative if and only if
the open drone balls `Metric.ball (x i) C_d` are pairwise disjoint across all `i ≠ j`. -/
theorem forall_interDroneClearance_nonneg_iff {M d : ℕ} {C_d : ℝ} (hCd : 0 < C_d)
    (x : MultiAgentSpace M d) :
    (∀ k, 0 ≤ interDroneClearance C_d x k) ↔
      Pairwise fun i j : Fin M ↦ Disjoint (Metric.ball (x i) C_d) (Metric.ball (x j) C_d) := by
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnn := h (dronePairEquiv M ⟨(i, j), hlt⟩)
      rwa [← not_lt, interDroneClearance_lt_zero_iff hCd x hlt, not_nonempty_iff_eq_empty,
        ← disjoint_iff_inter_eq_empty] at hnn
    · have hnn := h (dronePairEquiv M ⟨(j, i), hgt⟩)
      rw [← not_lt, interDroneClearance_lt_zero_iff hCd x hgt, not_nonempty_iff_eq_empty,
        ← disjoint_iff_inter_eq_empty] at hnn
      exact hnn.symm
  · intro hp k
    rcases hp_eq : (dronePairEquiv M).symm k with ⟨⟨i, j⟩, hij⟩
    have hk : k = dronePairEquiv M ⟨(i, j), hij⟩ := by rw [← hp_eq, Equiv.apply_symm_apply]
    rw [hk, ← not_lt, interDroneClearance_lt_zero_iff hCd x hij, not_nonempty_iff_eq_empty,
      ← disjoint_iff_inter_eq_empty]
    exact hp hij.ne

/-- Minimal normalized pairwise drone distance
`(1 / (2 * C_d)) * min_{i < j} min_k ‖x (grid k) i - x (grid k) j‖` across a finite time grid
`grid : Fin N → ℝ` (`2 ≤ M`, `0 < N`). -/
noncomputable def minNormalizedDroneDist {M d N : ℕ} (hM : 2 ≤ M) (hN : 0 < N)
    (C_d : ℝ) (x : ℝ → MultiAgentSpace M d) (grid : Fin N → ℝ) : ℝ :=
  (1 / (2 * C_d)) * Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩)
    fun p : {p : Fin M × Fin M // p.1 < p.2} ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k : Fin N ↦
        ‖x (grid k) p.1.1 - x (grid k) p.1.2‖

lemma minNormalizedDroneDist_def {M d N : ℕ} (hM : 2 ≤ M) (hN : 0 < N) (C_d : ℝ) :
    minNormalizedDroneDist (d := d) hM hN C_d = fun x grid ↦
      (1 / (2 * C_d)) * Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩)
        fun p : {p : Fin M × Fin M // p.1 < p.2} ↦
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k : Fin N ↦
            ‖x (grid k) p.1.1 - x (grid k) p.1.2‖ := by rfl

@[simp, grind =] lemma minNormalizedDroneDist_apply {M d N : ℕ} (hM : 2 ≤ M) (hN : 0 < N)
    (C_d : ℝ) (x : ℝ → MultiAgentSpace M d) (grid : Fin N → ℝ) :
    minNormalizedDroneDist hM hN C_d x grid =
      (1 / (2 * C_d)) * Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩)
        fun p : {p : Fin M × Fin M // p.1 < p.2} ↦
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k : Fin N ↦
            ‖x (grid k) p.1.1 - x (grid k) p.1.2‖ := by rfl

/-- For `0 < C_d`, `minNormalizedDroneDist < 1` if and only if two distinct drones collide at some
sampled grid time `grid k`. -/
theorem minNormalizedDroneDist_lt_one_iff {M d N : ℕ} (hM : 2 ≤ M) (hN : 0 < N)
    {C_d : ℝ} (hCd : 0 < C_d) (x : ℝ → MultiAgentSpace M d) (grid : Fin N → ℝ) :
    minNormalizedDroneDist hM hN C_d x grid < 1 ↔
      ∃ k : Fin N, ∃ i j : Fin M, i < j ∧
        (Metric.ball (x (grid k) i) C_d ∩ Metric.ball (x (grid k) j) C_d).Nonempty := by
  have h2Cd : 0 < 2 * C_d := by positivity
  rw [minNormalizedDroneDist_apply, one_div_mul_eq_div, div_lt_iff₀ h2Cd, one_mul,
    Finset.inf'_lt_iff]
  simp_rw [Finset.inf'_lt_iff]
  refine ⟨fun ⟨⟨⟨i, j⟩, hij⟩, _, k, _, hk⟩ ↦
    ⟨k, i, j, hij, (ball_inter_ball_nonempty_iff hCd hCd).mpr (by simpa [two_mul] using hk)⟩,
    fun ⟨k, i, j, hij, hk⟩ ↦ ⟨⟨(i, j), hij⟩, Finset.mem_univ _, k, Finset.mem_univ _,
      by simpa [two_mul] using (ball_inter_ball_nonempty_iff hCd hCd).mp hk⟩⟩

/-- For `0 < C_d`, `1 ≤ minNormalizedDroneDist` if and only if at every sampled grid time `grid k`
the open drone balls of radius `C_d` are pairwise disjoint. -/
theorem one_le_minNormalizedDroneDist_iff {M d N : ℕ} (hM : 2 ≤ M) (hN : 0 < N)
    {C_d : ℝ} (hCd : 0 < C_d) (x : ℝ → MultiAgentSpace M d) (grid : Fin N → ℝ) :
    1 ≤ minNormalizedDroneDist hM hN C_d x grid ↔
      ∀ k : Fin N, Pairwise fun i j : Fin M ↦
        Disjoint (Metric.ball (x (grid k) i) C_d) (Metric.ball (x (grid k) j) C_d) := by
  rw [← not_lt, minNormalizedDroneDist_lt_one_iff hM hN hCd]; push Not
  refine ⟨fun h k i j hij ↦ ?_, fun h k i j hij ↦ disjoint_iff_inter_eq_empty.mp (h k hij.ne)⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_iff_inter_eq_empty.mpr (h k i j hlt)
  · exact (disjoint_iff_inter_eq_empty.mpr (h k j i hgt)).symm

end Papers.arxiv_2201_05475
