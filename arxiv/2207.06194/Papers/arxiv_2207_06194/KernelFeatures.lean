module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Alessandro Coclite, Giuseppe
   Fanizza, Tiziano Politi, "Bond-based peridynamics, a survey prospecting nonlocal theories of
   fluid-dynamics", arXiv:2207.06194, https://arxiv.org/abs/2207.06194. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  Title: "Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics"
  Source: arXiv:2207.06194 (v2), https://arxiv.org/abs/2207.06194
  Copyright © 2022 Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties (CC BY 4.0, Section 5).
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: nothing herein implies endorsement by the original authors or licensor.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_06194.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Nonlocal Kinematics, Material Impenetrability, and Nonlinear Fracture

This module formalizes the structural analysis of bond-based peridynamic kernels on
`EuclideanSpace ℝ (Fin n)`: local versus nonlocal fiber kinematics, material impenetrability under
repulsive versus reference-singular potentials, and Emmrich–Puhst regularized bond fracture versus
superlinear power-law force escalation.

## Main declarations

* Local versus nonlocal kinematics:
  `Papers.arxiv_2207_06194.isLittleO_deformedPos_sub_affine`,
  `Papers.arxiv_2207_06194.isLittleO_deformedPos_fiber`,
  `Papers.arxiv_2207_06194.fiberStretch_sq_eq_linear_add_nonlinear`,
  `Papers.arxiv_2207_06194.fiberStretch_eq_sqrt`,
  `Papers.arxiv_2207_06194.unrepaired_stretch_discrepancy_dim3`,
  `Papers.arxiv_2207_06194.smul_deformedBond_eq_fiberStretchRatio`,
  `Papers.arxiv_2207_06194.exists_ratio_profile_iff_pos_homog`,
  `Papers.arxiv_2207_06194.smul_deformedBond_of_pos_homog`.
* Impenetrability and singular versus non-singular potentials:
  `Papers.arxiv_2207_06194.exists_det_eq_zero_and_not_injective_of_det_neg`,
  `Papers.arxiv_2207_06194.exists_fiber_collapse_of_motion_det_neg`,
  `Papers.arxiv_2207_06194.fiber_collapse_3D_witness`,
  `Papers.arxiv_2207_06194.ennrealPotentialEnergy_antiPlaneShear_lt_top`,
  `Papers.arxiv_2207_06194.ennrealPotentialEnergy_quarticBond_lt_top`,
  `Papers.arxiv_2207_06194.elasticPotentialEnergy_antiPlaneShear_compenetration`,
  `Papers.arxiv_2207_06194.ennrealPotentialEnergy_quarticBond_compenetration_lt_top`,
  `Papers.arxiv_2207_06194.elasticPotentialEnergy_oddPower1D_compenetration`,
  `Papers.arxiv_2207_06194.ennrealPotentialEnergy_eq_top_of_collapse_ball`,
  `Papers.arxiv_2207_06194.not_collapse_ball_of_ennrealPotentialEnergy_le`,
  `Papers.arxiv_2207_06194.deformedDistBarrier_apply_neg_self`,
  `Papers.arxiv_2207_06194.compenetration_zero_energy_singularPower_dim3`,
  `Papers.arxiv_2207_06194.ennrealPotentialEnergy_stepCrack_eq_top_dim1`.
* Regularized bond damage and fracture escalation:
  `Papers.arxiv_2207_06194.thetaEps`,
  `Papers.arxiv_2207_06194.regularizedDamage`, `Papers.arxiv_2207_06194.thetaEps_eq_max_min`,
  `Papers.arxiv_2207_06194.antitone_thetaEps`,
  `Papers.arxiv_2207_06194.lipschitzWith_thetaEps`,
  `Papers.arxiv_2207_06194.continuous_thetaEps`,
  `Papers.arxiv_2207_06194.regularizedDamage_antitone_time`,
  `Papers.arxiv_2207_06194.regularizedDamage_antitone_time_of_continuousOn`,
  `Papers.arxiv_2207_06194.tendsto_regularizedDamage_nhdsWithin_eq_one`,
  `Papers.arxiv_2207_06194.tendsto_regularizedDamage_pmbDamage_of_forall_lt`,
  `Papers.arxiv_2207_06194.tendsto_regularizedDamage_pmbDamage_of_exists_gt`,
  `Papers.arxiv_2207_06194.norm_pmbKernel_div_le`,
  `Papers.arxiv_2207_06194.norm_singularPowerKernel_zero_perturbation`,
  `Papers.arxiv_2207_06194.tendsto_norm_singularPowerKernel_div_atTop`.

## Source correspondence

* `sec: features`, `subsec:non-loc`, `fibra`, `stretch` — fiber Taylor expansions, squared stretch
  identity, square-root formula, 3D dilation witness, and `fiberStretchRatio` reparameterization.
* `subsec:non-pen`, `imp`, `table:list`, `mod1`, `pot2`, `mod2`, `mod5`, `pot6`, `mod6` —
  classical Jacobian barrier, finite compenetration energy of non-singular models, deformed-distance
  repulsive barrier blow-up, 3D zero-energy compenetration for unperturbed `mod6`, and 1D step-crack
  energy divergence for `pot6`.
* `subsec: nonlincrak`, `brittle`, `confrcrack` — `thetaEps` and `regularizedDamage` sharp-damage
  convergence to `pmbDamage`, and superlinear stiffness escalation of `singularPowerKernel`.

## Formalization notes

Two formalization notes and statement discrepancies in `sec: features` are recorded and resolved:

1. **Squared fiber stretch in `stretch` (`subsec:non-loc`)**: For `‖e_R‖ = 1` and
   `e = (I + ∇_x u(x)) e_R`, display `stretch` equates `|e| / |e_R|` with `(e · e) / 1 =
   (1 + ∇_x u e_R · e_R + ∇_x u^T e_R · e_R) + ∇_x u^T ∇_x u e_R · e_R`. Since `e · e = ‖e‖^2`,
   this quadratic expression equals `(‖e‖ / ‖e_R‖)^2` (`fiberStretch_sq_eq_linear_add_nonlinear`),
   and recovering `‖e‖ / ‖e_R‖` requires `Real.sqrt` (`fiberStretch_eq_sqrt`), as witnessed in 3D
   by `u(x) = x` where `‖e‖ / ‖e_R‖ = 2` and `⟪e, e⟫_ℝ = 4` (`unrepaired_stretch_discrepancy_dim3`).
2. **Reference-distance versus deformed-distance singularity in `subsec:non-pen` (`imp`, `pot6`,
   `mod6`)**: Discussing `pot6` / `mod6`, the text remarks that `E[u](t) ≤ E[u](0)` excludes
   compenetration for finite-energy states before immediately qualifying that singularity over
   `B_δ(x)` is necessary rather than sufficient. When `Ψ = 0`, `p ≥ 2`, and `α ∈ (0, 1)`, the
   numerator `‖ξ + η‖^p` vanishes at `η = -ξ`, so `u(x, t) = -x` on `B_1(0) ⊂ ℝ³` solves the
   Cauchy problem with zero energy while collapsing the ball to `0`
   (`compenetration_zero_energy_singularPower_dim3`). Excluding ball compenetration requires a
   deformed-distance singularity `Φ(ξ, -ξ) = ⊤` (`ennrealPotentialEnergy_eq_top_of_collapse_ball`),
   whereas `‖ξ‖^{-(1 + α p)}` (`1 ≤ α * p`) penalizes jump discontinuities
   (`ennrealPotentialEnergy_stepCrack_eq_top_dim1`).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_06194

/-! ### 1. Local versus Nonlocal Fiber Kinematics -/

section FiberKinematics

variable {n : ℕ}

/-- First-order spatial Taylor expansion of `deformedPos u`: if `u` has Fréchet derivative `Du` at
`x`, then `deformedPos u x' - deformedPos u x = (I + Du)(x' - x) + o(x' - x)` as `x' → x`. -/
theorem isLittleO_deformedPos_sub_affine
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Du : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : HasFDerivAt u Du x) :
    (fun x' ↦ deformedPos u x' - deformedPos u x -
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + Du) (x' - x)) =o[𝓝 x]
      (fun x' ↦ x' - x) := by
  refine hu.isLittleO.congr_left fun x' ↦ ?_
  rw [deformedPos_sub_deformedPos]; simp only [add_apply, ContinuousLinearMap.id_apply]; abel

/-- Directional Taylor expansion of `deformedPos u` along a material fiber `x' = x + ℓ • eR` as
`ℓ → 0`. -/
theorem isLittleO_deformedPos_fiber
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Du : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : HasFDerivAt u Du x) (eR : EuclideanSpace ℝ (Fin n)) :
    (fun ℓ : ℝ ↦ deformedPos u (x + ℓ • eR) - deformedPos u x -
      ℓ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + Du) eR) =o[𝓝 0]
      (fun ℓ : ℝ ↦ ℓ) := by
  have hcont : Continuous (fun ℓ : ℝ ↦ x + ℓ • eR) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun ℓ : ℝ ↦ x + ℓ • eR) (𝓝 0) (𝓝 x) := by simpa using hcont.tendsto 0
  have hO : (fun ℓ : ℝ ↦ (x + ℓ • eR) - x) =O[𝓝 0] (fun ℓ : ℝ ↦ ℓ) :=
    isBigO_iff.mpr ⟨‖eR‖, Eventually.of_forall fun ℓ ↦ by
      rw [add_sub_cancel_left, norm_smul, mul_comm]⟩
  refine ((hu.isLittleO.comp_tendsto htend).trans_isBigO hO).congr_left fun ℓ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [deformedPos_sub_deformedPos, add_sub_cancel_left, map_smul]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_add]; abel

/-- Squared local fiber stretch decomposition: for a unit reference fiber `‖eR‖ = 1` and affinely
deformed fiber `e = (I + Du) eR`, `(‖e‖ / ‖eR‖)^2 = ⟪e, e⟫_ℝ` splits into the linear term
`1 + ⟪Du eR, eR⟫_ℝ + ⟪Du^* eR, eR⟫_ℝ` plus the nonlinear term `⟪Du^* (Du eR), eR⟫_ℝ`. -/
theorem fiberStretch_sq_eq_linear_add_nonlinear
    (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {eR : EuclideanSpace ℝ (Fin n)} (heR : ‖eR‖ = 1) :
    let e := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + Du) eR
    (‖e‖ / ‖eR‖) ^ 2 = ⟪e, e⟫_ℝ ∧
      ⟪e, e⟫_ℝ = (1 + ⟪Du eR, eR⟫_ℝ + ⟪LinearMap.adjoint Du.toLinearMap eR, eR⟫_ℝ) +
        ⟪LinearMap.adjoint Du.toLinearMap (Du eR), eR⟫_ℝ := by
  intro e
  refine ⟨by rw [heR, div_one, real_inner_self_eq_norm_sq], ?_⟩
  have he : e = eR + Du eR := by simp [e]
  rw [he, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, heR,
    one_pow, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.coe_coe]; ring

/-- Local fiber stretch formula: for a unit reference fiber `‖eR‖ = 1`, the stretch ratio
`‖(I + Du) eR‖ / ‖eR‖` equals the square root of the Green–Lagrange quadratic form. -/
theorem fiberStretch_eq_sqrt
    (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {eR : EuclideanSpace ℝ (Fin n)} (heR : ‖eR‖ = 1) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + Du) eR‖ / ‖eR‖ =
      Real.sqrt ((1 + ⟪Du eR, eR⟫_ℝ + ⟪LinearMap.adjoint Du.toLinearMap eR, eR⟫_ℝ) +
        ⟪LinearMap.adjoint Du.toLinearMap (Du eR), eR⟫_ℝ) := by
  have hsq := fiberStretch_sq_eq_linear_add_nonlinear Du heR
  rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _)), hsq.1, hsq.2]

/-- Three-dimensional uniform-dilation witness comparing local fiber stretch and its square: the
smooth orientation-preserving map `u(x) = x` on `EuclideanSpace ℝ (Fin 3)` has Jacobian determinant
`8 > 0` and maps the unit basis fiber `eR = e_0` to `e = 2 • eR` with `‖e‖ / ‖eR‖ = 2`, whereas
`⟪e, e⟫_ℝ = 4`. -/
theorem unrepaired_stretch_discrepancy_dim3 :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ x
    let Du : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
    let eR : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e : EuclideanSpace ℝ (Fin 3) :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + Du) eR
    ContDiff ℝ ⊤ u ∧ (∀ x, HasFDerivAt u Du x) ∧
      LinearMap.det (LinearMap.id + Du.toLinearMap) = 8 ∧ ‖eR‖ = 1 ∧ e = (2 : ℝ) • eR ∧
      ‖e‖ / ‖eR‖ = 2 ∧ ⟪e, e⟫_ℝ = 4 ∧
      ‖e‖ / ‖eR‖ ≠ (1 + ⟪Du eR, eR⟫_ℝ + ⟪LinearMap.adjoint Du.toLinearMap eR, eR⟫_ℝ) +
        ⟪LinearMap.adjoint Du.toLinearMap (Du eR), eR⟫_ℝ := by
  intro u Du eR e
  have heR : ‖eR‖ = 1 := by simp [eR]
  have he : e = (2 : ℝ) • eR := by simp [e, Du, two_smul]
  have hdet : LinearMap.det (LinearMap.id + Du.toLinearMap) = 8 := by
    let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hlin : LinearMap.id + Du.toLinearMap =
        (2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      ext v i; simp [Du, two_smul]
    rw [hlin, ← LinearMap.det_toMatrix B, map_smul, LinearMap.toMatrix_id, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin]; norm_num
  have hratio : ‖e‖ / ‖eR‖ = 2 := by
    rw [he, heR, div_one, norm_smul, heR, Real.norm_of_nonneg (by positivity), mul_one]
  have hinner : ⟪e, e⟫_ℝ = 4 := by
    rw [real_inner_self_eq_norm_sq, he, norm_smul, heR, Real.norm_of_nonneg (by positivity)]
    norm_num
  have hsq := (fiberStretch_sq_eq_linear_add_nonlinear Du heR).2
  refine ⟨contDiff_id, fun x ↦ hasFDerivAt_id x, hdet, heR, he, hratio, hinner, ?_⟩
  rw [← hsq, hratio, hinner]; norm_num

/-- Nonlocal bond-stretch reparameterization: for any nonzero reference bond `ξ ≠ 0` and scalar
response `h : ℝ → ℝ → ℝ`, defining `hTilde s r := h (s * r) r` expresses
`h ‖ξ + η‖ ‖ξ‖ • (ξ + η)` in terms of `fiberStretchRatio ξ η` and `‖ξ‖`. -/
theorem smul_deformedBond_eq_fiberStretchRatio (h : ℝ → ℝ → ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (η : EuclideanSpace ℝ (Fin n)) :
    let hTilde : ℝ → ℝ → ℝ := fun s r ↦ h (s * r) r
    h ‖ξ + η‖ ‖ξ‖ • (ξ + η) = hTilde (fiberStretchRatio ξ η) ‖ξ‖ • (ξ + η) := by
  intro hTilde; dsimp only [hTilde]
  rw [fiberStretchRatio_def, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hξ)]

/-- A two-variable scalar response `h r₁ r₂` factors purely through the stretch ratio `r₁ / r₂` on
`r₂ > 0` if and only if `h` is positively homogeneous of degree zero in `(r₁, r₂)` on `r₂ > 0`. -/
theorem exists_ratio_profile_iff_pos_homog (h : ℝ → ℝ → ℝ) :
    (∃ hTilde : ℝ → ℝ, ∀ r₁ : ℝ, ∀ r₂ > 0, h r₁ r₂ = hTilde (r₁ / r₂)) ↔
      ∀ c > 0, ∀ r₁ : ℝ, ∀ r₂ > 0, h (c * r₁) (c * r₂) = h r₁ r₂ := by
  refine ⟨fun ⟨hTilde, hh⟩ c hc r₁ r₂ hr₂ ↦ ?_, fun hhom ↦ ⟨fun s ↦ h s 1, fun r₁ r₂ hr₂ ↦ ?_⟩⟩
  · rw [hh (c * r₁) (c * r₂) (mul_pos hc hr₂), hh r₁ r₂ hr₂, mul_div_mul_left r₁ r₂ hc.ne']
  · have h1 := hhom r₂ hr₂ (r₁ / r₂) 1 zero_lt_one
    rwa [mul_div_cancel₀ r₁ hr₂.ne', mul_one] at h1

/-- When `h : ℝ → ℝ → ℝ` is positively homogeneous of degree zero for `r₂ > 0`, the pairwise bond
force `h ‖ξ + η‖ ‖ξ‖ • (ξ + η)` depends on `(ξ, η)` (`ξ ≠ 0`) exclusively through
`fiberStretchRatio ξ η` via `hTilde s = h s 1`. -/
theorem smul_deformedBond_of_pos_homog {h : ℝ → ℝ → ℝ}
    (hhom : ∀ c > 0, ∀ r₁ : ℝ, ∀ r₂ > 0, h (c * r₁) (c * r₂) = h r₁ r₂)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (η : EuclideanSpace ℝ (Fin n)) :
    h ‖ξ + η‖ ‖ξ‖ • (ξ + η) = h (fiberStretchRatio ξ η) 1 • (ξ + η) := by
  have hr₂ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h1 := hhom ‖ξ‖ hr₂ (‖ξ + η‖ / ‖ξ‖) 1 zero_lt_one
  rw [mul_div_cancel₀ _ hr₂.ne', mul_one] at h1; rw [fiberStretchRatio_def, ← h1]

end FiberKinematics

/-! ### 2. Material Impenetrability and Singular versus Non-Singular Potentials -/

section Impenetrability

variable {n : ℕ}

/-- Classical orientation-preservation barrier: if a continuous family of linear deformation
gradients `F : ℝ → (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))` starts with
`det(F 0) = 1` and reaches `det(F T) < 0` at `T > 0`, then at some `τ ∈ (0, T)` the determinant
vanishes, `F τ` fails to be injective, and a nonzero fiber `v ≠ 0` collapses to `F τ v = 0`. -/
theorem exists_det_eq_zero_and_not_injective_of_det_neg
    {F : ℝ → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn (fun t ↦ LinearMap.det (F t)) (Set.Icc 0 T))
    (h0 : LinearMap.det (F 0) = 1) (h1 : LinearMap.det (F T) < 0) :
    ∃ τ ∈ Set.Ioo 0 T, LinearMap.det (F τ) = 0 ∧ ¬ Function.Injective (F τ) ∧
      ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ F τ v = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (LinearMap.det (F T)) (LinearMap.det (F 0)) := by
    rw [h0]; exact ⟨h1, zero_lt_one⟩
  rcases intermediate_value_Ioo' hT.le hcont hmem with ⟨τ, hτ, hdet⟩
  dsimp only at hdet
  have hnotinj : ¬ Function.Injective (F τ) := fun hinj ↦ by
    have hbij : Function.Bijective (F τ) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hmul : (F τ).comp (LinearEquiv.ofBijective (F τ) hbij).symm.toLinearMap =
        LinearMap.id := by ext x; simp
    have hd := congr_arg LinearMap.det hmul
    rw [LinearMap.det_comp, LinearMap.det_id, hdet, zero_mul] at hd; exact zero_ne_one hd
  rcases Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot ↦ hnotinj (LinearMap.ker_eq_bot.mp hbot)) with ⟨v, hvker, hv0⟩
  exact ⟨τ, hτ, hdet, hnotinj, v, hv0, LinearMap.mem_ker.mp hvker⟩

/-- Motion-map specialization of the classical Jacobian barrier: if `x ↦ motion u x t` is
spatially differentiable at `x₀` for all `t ∈ [0, T]`, starts at `u(·, 0) = 0`, has continuous
Jacobian determinant on `[0, T]`, and reverses orientation at `t = T > 0`, then at some
`τ ∈ (0, T)` the motion is spatially differentiable at `x₀` with vanishing Jacobian determinant and
a nonzero tangent fiber collapsing to zero. -/
theorem exists_fiber_collapse_of_motion_det_neg
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 < T) (hu0 : ∀ x, u x 0 = 0)
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun x ↦ motion u x t) x₀)
    (hcont : ContinuousOn
      (fun t ↦ LinearMap.det (fderiv ℝ (fun x ↦ motion u x t) x₀).toLinearMap) (Set.Icc 0 T))
    (hneg : LinearMap.det (fderiv ℝ (fun x ↦ motion u x T) x₀).toLinearMap < 0) :
    ∃ τ ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (fun x ↦ motion u x τ) x₀ ∧
      LinearMap.det (fderiv ℝ (fun x ↦ motion u x τ) x₀).toLinearMap = 0 ∧
      ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ fderiv ℝ (fun x ↦ motion u x τ) x₀ v = 0 := by
  have hm0 : (fun x ↦ motion u x 0) = id := by ext x i; rw [motion_def, hu0 x, add_zero, id_eq]
  have hdet0 : LinearMap.det (fderiv ℝ (fun x ↦ motion u x 0) x₀).toLinearMap = 1 := by
    rw [hm0, fderiv_id]; exact LinearMap.det_id
  rcases exists_det_eq_zero_and_not_injective_of_det_neg hT hcont hdet0 hneg with
    ⟨τ, hτ, hdet, _, v, hv0, hv⟩
  exact ⟨τ, hτ, hdiff τ (Set.Ioo_subset_Icc_self hτ), hdet, v, hv0, hv⟩

/-- Three-dimensional non-vacuity witness for `exists_fiber_collapse_of_motion_det_neg`: for the
uniaxial compression `u(x, t) = (-2 t x₀) e₀` on `EuclideanSpace ℝ (Fin 3)` over `t ∈ [0, 1]`,
`motion u · t` starts at `u(·, 0) = 0`, is spatially differentiable at `0` for all `t ∈ [0, 1]`,
has continuous Jacobian determinant `t ↦ 1 - 2 t` reaching `-1 < 0` at `t = 1`, yields fiber
collapse via `exists_fiber_collapse_of_motion_det_neg`, and collapses `e₀ ≠ 0` at `τ = 1 / 2`. -/
theorem fiber_collapse_3D_witness :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t ↦ (-2 * t) • EuclideanSpace.single 0 (x 0)
    (0 : ℝ) < 1 ∧ (∀ x, u x 0 = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun x ↦ motion u x t) 0) ∧
      ContinuousOn
        (fun t ↦ LinearMap.det (fderiv ℝ (fun x ↦ motion u x t) 0).toLinearMap)
        (Set.Icc 0 1) ∧
      LinearMap.det (fderiv ℝ (fun x ↦ motion u x 1) 0).toLinearMap = -1 ∧
      LinearMap.det (fderiv ℝ (fun x ↦ motion u x 1) 0).toLinearMap < 0 ∧
      (∃ τ ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun x ↦ motion u x τ) 0 ∧
        LinearMap.det (fderiv ℝ (fun x ↦ motion u x τ) 0).toLinearMap = 0 ∧
        ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧
          fderiv ℝ (fun x ↦ motion u x τ) 0 v = 0) ∧
      ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 ∧
        fderiv ℝ (fun x ↦ motion u x (1 / 2)) 0 (EuclideanSpace.single 0 1) = 0) := by
  intro u
  let P : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t ↦
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
      ((-2 * t) • EuclideanSpace.proj (0 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hP_apply : ∀ t x, P t x = motion u x t := fun t x ↦ by
    ext i; rw [motion_def]
    by_cases hi : i = 0 <;> simp [P, u, hi]
  have hm : ∀ t : ℝ, (fun x ↦ motion u x t) = ⇑(P t) :=
    fun t ↦ funext fun x ↦ (hP_apply t x).symm
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun x ↦ motion u x t) 0 :=
    fun t _ ↦ by rw [hm t]; exact (P t).differentiableAt
  have hfderiv : ∀ t : ℝ, fderiv ℝ (fun x ↦ motion u x t) 0 = P t := fun t ↦ by
    rw [hm t]; exact (P t).fderiv
  have hdet : ∀ t : ℝ,
      LinearMap.det (fderiv ℝ (fun x ↦ motion u x t) 0).toLinearMap = 1 - 2 * t := fun t ↦ by
    rw [hfderiv t, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, P]; ring
  have hu0 : ∀ x, u x 0 = 0 := fun x ↦ by simp [u]
  have hcont : ContinuousOn
      (fun t ↦ LinearMap.det (fderiv ℝ (fun x ↦ motion u x t) 0).toLinearMap)
      (Set.Icc 0 1) := by
    simp_rw [hdet]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hdet1 : LinearMap.det (fderiv ℝ (fun x ↦ motion u x 1) 0).toLinearMap = -1 := by
    rw [hdet 1]; norm_num
  have hneg : LinearMap.det (fderiv ℝ (fun x ↦ motion u x 1) 0).toLinearMap < 0 := by
    rw [hdet1]; norm_num
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv_ne : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h
    simp at h0
  have hv_zero : fderiv ℝ (fun x ↦ motion u x (1 / 2)) 0 (EuclideanSpace.single 0 1) = 0 := by
    rw [hfderiv (1 / 2)]; ext i; by_cases hi : i = 0 <;> simp [P, hi]
  exact ⟨zero_lt_one, hu0, hdiff, hcont, hdet1, hneg,
    exists_fiber_collapse_of_motion_det_neg zero_lt_one hu0 hdiff hcont hneg,
    hhalf_mem, hv_ne, hv_zero⟩

private lemma ennrealPotentialEnergy_lt_top_of_bound
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΩb : Bornology.IsBounded Ω₀) (hΩm : MeasurableSet Ω₀) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ x ∈ Ω₀, ∀ x' ∈ Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x) ≤ C) :
    ennrealPotentialEnergy Φ Ω₀ δ u < ⊤ := by
  rw [ennrealPotentialEnergy_def]
  have hvol : volume Ω₀ < ⊤ := hΩb.measure_lt_top
  have hinner : ∀ x ∈ Ω₀,
      (∫⁻ x' in Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x)) ≤ C * volume Ω₀ := by
    intro x hx
    have hS : MeasurableSet (Ω₀ ∩ Metric.closedBall x δ) :=
      hΩm.inter Metric.isClosed_closedBall.measurableSet
    exact (setLIntegral_mono' hS (hbound x hx)).trans <|
      (setLIntegral_const _ C).trans_le (by gcongr; exact inter_subset_left)
  exact (setLIntegral_mono' hΩm hinner).trans_lt <| (setLIntegral_const _ _).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top hvol) hvol

/-- On any bounded measurable domain `Ω₀`, the non-singular `antiPlaneShearPotential c` has finite
extended-real potential energy under every displacement `u` bounded on `Ω₀`. -/
theorem ennrealPotentialEnergy_antiPlaneShear_lt_top
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω₀)
    (hΩm : MeasurableSet Ω₀) (c δ : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ∃ M, ∀ x ∈ Ω₀, ‖u x‖ ≤ M) :
    ennrealPotentialEnergy (fun ξ η ↦ ENNReal.ofReal (antiPlaneShearPotential c ξ η)) Ω₀ δ u <
      ⊤ := by
  rcases hu with ⟨M, hM⟩; let M' : ℝ := max M 0
  refine ennrealPotentialEnergy_lt_top_of_bound hΩb hΩm
    (C := ENNReal.ofReal ((|c| / 2) * (2 * M') ^ 2)) ENNReal.ofReal_ne_top fun x hx x' hx' ↦ ?_
  apply ENNReal.ofReal_le_ofReal; rw [antiPlaneShearPotential_def]
  have hdiff : |‖(x' - x) + (u x' - u x)‖ - ‖x' - x‖| ≤ 2 * M' := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact (norm_sub_le _ _).trans <| (add_le_add ((hM x' hx'.1).trans (le_max_left M 0))
      ((hM x hx).trans (le_max_left M 0))).trans_eq (two_mul M').symm
  have hsq : (‖(x' - x) + (u x' - u x)‖ - ‖x' - x‖) ^ 2 ≤ (2 * M') ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self c) zero_le_two)
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (div_nonneg (abs_nonneg c) zero_le_two))

/-- On any bounded measurable domain `Ω₀`, the non-singular `quarticBondPotential α` with `α`
bounded above on `[0, δ]` has finite extended-real potential energy under every displacement `u`
bounded on `Ω₀`. -/
theorem ennrealPotentialEnergy_quarticBond_lt_top
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω₀)
    (hΩm : MeasurableSet Ω₀) {δ : ℝ} {α : ℝ → ℝ} (hα : ∃ A, ∀ r ∈ Set.Icc 0 δ, α r ≤ A)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ∃ M, ∀ x ∈ Ω₀, ‖u x‖ ≤ M) :
    ennrealPotentialEnergy (fun ξ η ↦ ENNReal.ofReal (quarticBondPotential α ξ η)) Ω₀ δ u < ⊤ := by
  rcases hα with ⟨A, hA⟩; rcases hu with ⟨M, hM⟩
  let A' : ℝ := max A 0; let M' : ℝ := max M 0; let δ' : ℝ := max δ 0
  let K : ℝ := (δ' + 2 * M') ^ 2 + δ' ^ 2
  refine ennrealPotentialEnergy_lt_top_of_bound hΩb hΩm
    (C := ENNReal.ofReal (A' * K ^ 2)) ENNReal.ofReal_ne_top fun x hx x' hx' ↦ ?_
  apply ENNReal.ofReal_le_ofReal; rw [quarticBondPotential_def]
  have hξδ : ‖x' - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'.2
  have hα_le : α ‖x' - x‖ ≤ A' := (hA ‖x' - x‖ ⟨norm_nonneg _, hξδ⟩).trans (le_max_left A 0)
  have hξδ' : ‖x' - x‖ ≤ δ' := hξδ.trans (le_max_left δ 0)
  have hsum : ‖(x' - x) + (u x' - u x)‖ ≤ δ' + 2 * M' := by
    refine (norm_add_le _ _).trans <| (add_le_add_right (norm_sub_le _ _) _).trans ?_
    exact (add_le_add hξδ' (add_le_add ((hM x' hx'.1).trans (le_max_left M 0))
      ((hM x hx).trans (le_max_left M 0)))).trans_eq (by ring)
  have hdiff : |‖(x' - x) + (u x' - u x)‖ ^ 2 - ‖x' - x‖ ^ 2| ≤ K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hsum 2)
      (pow_le_pow_left₀ (norm_nonneg _) hξδ' 2)
  have hsq : (‖(x' - x) + (u x' - u x)‖ ^ 2 - ‖x' - x‖ ^ 2) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  exact (mul_le_mul_of_nonneg_right hα_le (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hsq (le_max_right A 0))

/-- Under total compenetration `u(x) = -x` (`deformedPos u x = 0`), `antiPlaneShearPotential c`
reduces pointwise to `(c / 2) * ‖x' - x‖^2` and has finite extended-real potential energy on every
bounded measurable domain `Ω₀`. -/
theorem elasticPotentialEnergy_antiPlaneShear_compenetration
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω₀)
    (hΩm : MeasurableSet Ω₀) (c δ : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin n), deformedPos (fun y ↦ -y) x = 0) ∧
      elasticPotentialEnergy (antiPlaneShearPotential c) Ω₀ δ (fun x ↦ -x) =
        (1 / 2) * ∫ x in Ω₀, ∫ x' in Ω₀ ∩ Metric.closedBall x δ, (c / 2) * ‖x' - x‖ ^ 2 ∧
      ennrealPotentialEnergy (fun ξ η ↦ ENNReal.ofReal (antiPlaneShearPotential c ξ η)) Ω₀ δ
        (fun x ↦ -x) < ⊤ := by
  have hdef : ∀ x : EuclideanSpace ℝ (Fin n), deformedPos (fun y ↦ -y) x = 0 := fun x ↦ by
    rw [deformedPos_def, add_neg_cancel]
  have hpt : ∀ x x' : EuclideanSpace ℝ (Fin n),
      antiPlaneShearPotential c (x' - x) ((-x') - (-x)) = (c / 2) * ‖x' - x‖ ^ 2 := fun x x' ↦ by
    rw [antiPlaneShearPotential_def, show (x' - x) + (-x' - -x) = 0 from by abel, norm_zero,
      zero_sub, neg_sq]
  rcases hΩb.subset_closedBall 0 with ⟨R, hR⟩
  have hbd : ∃ M, ∀ x ∈ Ω₀, ‖-x‖ ≤ M :=
    ⟨R, fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx⟩
  refine ⟨hdef, ?_, ennrealPotentialEnergy_antiPlaneShear_lt_top hΩb hΩm c δ hbd⟩
  rw [elasticPotentialEnergy_def]; simp_rw [hpt]

/-- Under total compenetration `u(x) = -x`, `quarticBondPotential α` with `α` bounded above on
`[0, δ]` has finite extended-real potential energy on every bounded measurable domain `Ω₀`. -/
theorem ennrealPotentialEnergy_quarticBond_compenetration_lt_top
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω₀)
    (hΩm : MeasurableSet Ω₀) {δ : ℝ} {α : ℝ → ℝ} (hα : ∃ A, ∀ r ∈ Set.Icc 0 δ, α r ≤ A) :
    ennrealPotentialEnergy (fun ξ η ↦ ENNReal.ofReal (quarticBondPotential α ξ η)) Ω₀ δ
      (fun x ↦ -x) < ⊤ := by
  rcases hΩb.subset_closedBall 0 with ⟨R, hR⟩
  refine ennrealPotentialEnergy_quarticBond_lt_top hΩb hΩm hα ⟨R, fun x hx ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hR hx

/-- In one space dimension, the convolution power-law potential `oddPowerPotential1D C r` vanishes
identically under total compenetration `u(x) = -x`, yielding zero real and extended-real elastic
potential energy for every profile `C`, exponent `r`, domain `Ω₀`, and horizon `δ`. -/
theorem elasticPotentialEnergy_oddPower1D_compenetration
    (C : ℝ → ℝ) (r : ℕ) (Ω₀ : Set (EuclideanSpace ℝ (Fin 1))) (δ : ℝ) :
    let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ξ η ↦ oddPowerPotential1D C r (ξ 0) (η 0)
    elasticPotentialEnergy Φ Ω₀ δ (fun x ↦ -x) = 0 ∧
      ennrealPotentialEnergy (fun ξ η ↦ ENNReal.ofReal (Φ ξ η)) Ω₀ δ (fun x ↦ -x) = 0 := by
  intro Φ
  have hpt : ∀ x x' : EuclideanSpace ℝ (Fin 1), Φ (x' - x) ((-x') - (-x)) = 0 := fun x x' ↦ by
    dsimp only [Φ]
    have hsub : (-x' - -x) 0 = -((x' - x) 0) := by simp only [PiLp.sub_apply, PiLp.neg_apply]; ring
    rw [hsub, oddPowerPotential1D_neg_self]
  exact ⟨by rw [elasticPotentialEnergy_def]; simp_rw [hpt]; simp,
    by rw [ennrealPotentialEnergy_def]; simp_rw [hpt]; simp⟩

/-- Energetic impenetrability under a deformed-distance singular barrier: if `Φ(ξ, -ξ) = ⊤` for all
nonzero reference bonds `0 < ‖ξ‖ ≤ δ` (`[NeZero n]`, `0 < δ`) and `Ω₀` contains an open ball
`Metric.ball x₀ r` (`0 < r`), then any displacement `u` collapsing that ball to a single spatial
point `p₀` has infinite extended-real potential energy `ennrealPotentialEnergy Φ Ω₀ δ u = ⊤`. -/
theorem ennrealPotentialEnergy_eq_top_of_collapse_ball [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ r : ℝ}
    {x₀ p₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hδ : 0 < δ) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ Ω₀)
    (hΦ : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → ‖ξ‖ ≤ δ → Φ ξ (-ξ) = ⊤)
    (hu : ∀ x ∈ Metric.ball x₀ r, deformedPos u x = p₀) :
    ennrealPotentialEnergy Φ Ω₀ δ u = ⊤ := by
  let r' : ℝ := min r (δ / 2)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ r'
  have hBΩ : B ⊆ Ω₀ := (Metric.ball_subset_ball (min_le_left r (δ / 2))).trans hball
  have hvolB : volume B ≠ 0 := (Metric.measure_ball_pos volume x₀ (lt_min hr (half_pos hδ))).ne'
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, fun h ↦ by
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, NeZero.pos n⟩) h; simp at h0⟩
  have hinner : ∀ x ∈ B,
      (∫⁻ x' in Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x)) = ⊤ := fun x hx ↦ by
    have hsub : B \ {x} ⊆ Ω₀ ∩ Metric.closedBall x δ := fun x' hx' ↦
      ⟨hBΩ hx'.1, Metric.mem_closedBall.mpr <| by
        have htri : dist x' x ≤ dist x' x₀ + dist x x₀ := by
          rw [dist_comm x x₀]; exact dist_triangle x' x₀ x
        exact htri.trans <| (add_le_add (Metric.mem_ball.mp hx'.1).le
          (Metric.mem_ball.mp hx).le).trans <|
          (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (add_halves δ)⟩
    have hval : ∀ x' ∈ B \ {x}, Φ (x' - x) (u x' - u x) = ⊤ := fun x' hx' ↦ by
      have hdef_sub : deformedPos u x' - deformedPos u x = 0 := by
        rw [hu x' (Metric.ball_subset_ball (min_le_left r (δ / 2)) hx'.1),
          hu x (Metric.ball_subset_ball (min_le_left r (δ / 2)) hx), sub_self]
      rw [deformedPos_sub_deformedPos] at hdef_sub
      have hξδ : ‖x' - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hsub hx').2
      rw [eq_neg_of_add_eq_zero_right hdef_sub, hΦ (x' - x) (sub_ne_zero.mpr hx'.2) hξδ]
    have hmeas_diff : volume (B \ {x}) ≠ 0 := by
      rw [measure_sdiff_null (measure_singleton x)]; exact hvolB
    exact top_unique <| (ENNReal.top_mul hmeas_diff).symm.trans_le <|
      (setLIntegral_const (B \ {x}) ⊤).symm.trans_le <|
      (setLIntegral_congr_fun (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton x))
        fun x' hx' ↦ (hval x' hx').symm).trans_le (lintegral_mono_set hsub)
  rw [ennrealPotentialEnergy_def]
  exact top_unique <| (ENNReal.top_mul hvolB).symm.trans_le <|
    (setLIntegral_const B ⊤).symm.trans_le <|
    (setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
      fun x hx ↦ (hinner x hx).symm).trans_le (lintegral_mono_set hBΩ)

/-- Dynamic consequence of energetic impenetrability: along any motion `u` satisfying the finite
potential-energy bound `ennrealPotentialEnergy Φ Ω₀ δ (u · t) ≤ E₀ < ⊤`, no open sub-ball
`Metric.ball x₀ r ⊆ Ω₀` (`0 < r`) can collapse to a single spatial point at time `t`. -/
theorem not_collapse_ball_of_ennrealPotentialEnergy_le [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {E₀ : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ Ω₀)
    (hΦ : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → ‖ξ‖ ≤ δ → Φ ξ (-ξ) = ⊤)
    (hE : ennrealPotentialEnergy Φ Ω₀ δ (fun x ↦ u x t) ≤ E₀) (hfin : E₀ < ⊤) :
    ¬ ∃ p₀ : EuclideanSpace ℝ (Fin n), ∀ x ∈ Metric.ball x₀ r, motion u x t = p₀ := by
  rintro ⟨p₀, hp₀⟩
  have hdef : ∀ x ∈ Metric.ball x₀ r, deformedPos (fun y ↦ u y t) x = p₀ := fun x hx ↦ by
    rw [← motion_eq_deformedPos]; exact hp₀ x hx
  rw [ennrealPotentialEnergy_eq_top_of_collapse_ball hδ hr hball hΦ hdef] at hE
  exact (not_le_of_gt hfin) hE

/-- Any inverse-power repulsive deformed-distance barrier `c / ‖ξ + η‖^γ` (`c > 0`, `γ > 0`)
evaluates to `⊤` at bond collapse `η = -ξ`, instantiating the hypothesis of
`ennrealPotentialEnergy_eq_top_of_collapse_ball`. -/
theorem deformedDistBarrier_apply_neg_self {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal c / (ENNReal.ofReal ‖ξ + (-ξ)‖) ^ γ = ⊤ := by
  rw [add_neg_cancel, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hγ,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr hc).ne']

private lemma memLp_of_bound_finite {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [hfin : IsFiniteMeasure μ] {f : α → E} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f p μ :=
  MemLp.of_bound hf C hfC

/-- Three-dimensional compenetration witness for the unperturbed reference-singular power-law model
(`singularPowerPotential κ p α 0` and `singularPowerKernel κ p α 0` with `0 < ρ`, `0 < δ`,
`0 < κ`, `2 ≤ p`, `α ∈ (0, 1)` on `Metric.ball 0 1 ⊂ ℝ³`): `u(x, t) = -x` has `L^2` initial data,
solves `IsClassicalPeridynamicSolution`, has identically zero mechanical and extended-real
potential energy, yet collapses every point of `Metric.ball 0 1` to `0` (`motion u x t = 0`). -/
theorem compenetration_zero_energy_singularPower_dim3
    {ρ δ κ p α : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hκ : 0 < κ) (hp : 2 ≤ p)
    (hα : α ∈ Set.Ioo 0 1) :
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ -x
    let v₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x _ ↦ -x
    0 < ρ * δ * κ * α * (1 - α) ∧
      MemLp u₀ 2 (volume.restrict Ω₀) ∧ MemLp v₀ 2 (volume.restrict Ω₀) ∧
      IsClassicalPeridynamicSolution ρ δ Ω₀ (singularPowerKernel κ p α 0) 0 u₀ v₀ u ∧
      (∀ t : ℝ, peridynamicEnergy ρ (singularPowerPotential κ p α 0) Ω₀ δ u t = 0) ∧
      ennrealPotentialEnergy
        (fun ξ η ↦ ENNReal.ofReal (singularPowerPotential κ p α 0 ξ η)) Ω₀ δ u₀ = 0 ∧
      (∀ x ∈ Ω₀, ∀ t : ℝ, motion u x t = 0) := by
  intro Ω₀ u₀ v₀ u
  have hparam : 0 < ρ * δ * κ * α * (1 - α) :=
    mul_pos (mul_pos (mul_pos (mul_pos hρ hδ) hκ) hα.1) (sub_pos.mpr hα.2)
  have hfin : IsFiniteMeasure (volume.restrict Ω₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hu₀_lp : MemLp u₀ 2 (volume.restrict Ω₀) := by
    refine memLp_of_bound_finite (hfin := hfin) continuous_neg.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx; simpa [u₀] using hx.le
  have hp0 : p ≠ 0 := by linarith
  have hpot0 : ∀ x x' : EuclideanSpace ℝ (Fin 3),
      singularPowerPotential κ p α 0 (x' - x) ((-x') - (-x)) = 0 := fun x x' ↦ by
    rw [singularPowerPotential_def, Pi.zero_apply, Pi.zero_apply,
      show (x' - x) + (-x' - -x) = 0 from by abel, norm_zero, Real.zero_rpow hp0, zero_div,
      mul_zero, add_zero]
  have hker0 : ∀ x x' : EuclideanSpace ℝ (Fin 3),
      singularPowerKernel κ p α 0 (x' - x) ((-x') - (-x)) = 0 := fun x x' ↦ by
    rw [singularPowerKernel_def, Pi.zero_apply, Pi.zero_apply,
      show (x' - x) + (-x' - -x) = 0 from by abel, smul_zero, add_zero]
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin 3), deriv (u x) = fun _ ↦ 0 :=
    fun x ↦ funext fun t ↦ deriv_const t (-x)
  have hsol : IsClassicalPeridynamicSolution ρ δ Ω₀ (singularPowerKernel κ p α 0) 0 u₀ v₀ u := by
    rw [isClassicalPeridynamicSolution_iff]
    refine ⟨fun x _ t _ ↦ differentiableAt_const (-x),
      fun x _ t _ ↦ by rw [hderiv x]; exact differentiableAt_const 0,
      fun x _ t _ ↦ ?_, fun x _ ↦ rfl, fun x _ ↦ by rw [hderiv x]; rfl⟩
    rw [hderiv x, deriv_const t (0 : EuclideanSpace ℝ (Fin 3)), smul_zero,
      totalForceDensity_zero_bodyForce, peridynamicForceOp_def]
    dsimp only [u]; simp_rw [hker0]; simp
  have henergy : ∀ t : ℝ, peridynamicEnergy ρ (singularPowerPotential κ p α 0) Ω₀ δ u t = 0 := by
    intro t; rw [peridynamicEnergy_def, kineticEnergy_def, elasticPotentialEnergy_def]
    simp_rw [hderiv]; dsimp only [u]; simp_rw [hpot0]; simp
  have henn : ennrealPotentialEnergy
      (fun ξ η ↦ ENNReal.ofReal (singularPowerPotential κ p α 0 ξ η)) Ω₀ δ u₀ = 0 := by
    rw [ennrealPotentialEnergy_def]; dsimp only [u₀]; simp_rw [hpot0, ENNReal.ofReal_zero]; simp
  exact ⟨hparam, hu₀_lp, MemLp.zero, hsol, henergy, henn,
    fun x _ t ↦ by rw [motion_def]; exact add_neg_cancel x⟩

private lemma norm_fin1_eq_abs (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma lintegral_neg_rpow_eq_top {L q : ℝ} (hL : 0 < L) (hL1 : L ≤ 1 / 4) (hq : 1 ≤ q) :
    (∫⁻ s in Set.Ioo (-L) 0, ENNReal.ofReal ((-s) ^ (-q))) = ⊤ := by
  let S : ℕ → Set ℝ := fun k ↦ Set.Ioo (-(L / 2 ^ k)) (-(L / 2 ^ (k + 1)))
  have hS_sub : ∀ k : ℕ, S k ⊆ Set.Ioo (-L) 0 := fun k s hs ↦ by
    have hle : L / 2 ^ k ≤ L := div_le_self hL.le (one_le_pow₀ (by norm_num))
    have hpos : 0 < L / 2 ^ (k + 1) := div_pos hL (by positivity)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · refine Set.disjoint_left.mpr fun s hsi hsj ↦ ?_
      have hdiv : L / 2 ^ j ≤ L / 2 ^ (i + 1) :=
        div_le_div_of_nonneg_left hL.le (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
      linarith [hsi.2, hsj.1]
    · exact absurd rfl hij
    · refine Set.disjoint_left.mpr fun s hsi hsj ↦ ?_
      have hdiv : L / 2 ^ i ≤ L / 2 ^ (j + 1) :=
        div_le_div_of_nonneg_left hL.le (by positivity) (pow_le_pow_right₀ (by norm_num) hgt)
      linarith [hsj.2, hsi.1]
  have hshell : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ ∫⁻ s in S k, ENNReal.ofReal ((-s) ^ (-q)) := by
    intro k
    have hbd : ∀ s ∈ S k, ENNReal.ofReal (2 ^ k / L) ≤ ENNReal.ofReal ((-s) ^ (-q)) :=
      fun s hs ↦ ENNReal.ofReal_le_ofReal <| by
        have hs_pos : 0 < -s := by
          have : 0 < L / 2 ^ (k + 1) := div_pos hL (by positivity)
          linarith [hs.2]
        have hs_hi : -s ≤ L / 2 ^ k := by linarith [hs.1]
        have hs_le1 : -s ≤ 1 := by
          have hle : L / 2 ^ k ≤ L := div_le_self hL.le (one_le_pow₀ (by norm_num))
          linarith
        have hrpow_le : (-s) ^ q ≤ L / 2 ^ k :=
          (Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 hq).trans
            ((Real.rpow_one _).trans_le hs_hi)
        rw [Real.rpow_neg hs_pos.le, ← one_div]
        exact (by field_simp [hL.ne'] : 2 ^ k / L = 1 / (L / 2 ^ k)).trans_le
          (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hs_pos q) hrpow_le)
    have hvol : volume (S k) = ENNReal.ofReal (L / (2 * 2 ^ k)) := by
      rw [Real.volume_Ioo]; congr 1; rw [pow_succ']; field_simp; ring
    have hprod : ENNReal.ofReal (2 ^ k / L) * volume (S k) = ENNReal.ofReal (1 / 2) := by
      rw [hvol, ← ENNReal.ofReal_mul (div_nonneg (by positivity) hL.le)]; congr 1
      have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hL.ne', hpow_ne]
    exact hprod.symm.trans_le ((setLIntegral_const (S k) _).symm.trans_le
      (setLIntegral_mono' measurableSet_Ioo hbd))
  by_contra hne
  have hlt : (∫⁻ s in Set.Ioo (-L) 0, ENNReal.ofReal ((-s) ^ (-q))) < ⊤ := lt_top_iff_ne_top.mpr hne
  let X := ∫⁻ s in Set.Ioo (-L) 0, ENNReal.ofReal ((-s) ^ (-q))
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ X := fun N ↦ by
    have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
        ∑ k ∈ Finset.range N, ∫⁻ s in S k, ENNReal.ofReal ((-s) ^ (-q)) := by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hshell k
    exact hsum.trans <| ((lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj i j hij)
      (fun _ _ ↦ measurableSet_Ioo) _).symm).trans_le
      (lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ hS_sub k))
  rcases exists_nat_gt (2 * X.toReal) with ⟨N, hN_gt⟩
  have hle_real := ENNReal.toReal_mono hlt.ne (hN N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hle_real
  linarith

/-- Jump-discontinuity (crack) energy divergence for `singularPowerPotential`: in one space
dimension on `Ω₀ = {x | x 0 ∈ (-1, 1)}` with any positive horizon `δ > 0`, parameters `0 < κ`,
`2 ≤ p`, `α : ℝ` satisfying `1 ≤ α * p`, and step-crack displacement
`u(x) = a e_0` for `x 0 > 0` and `0` otherwise (`0 < a`), the extended-real potential energy
`ennrealPotentialEnergy` equals `⊤`. -/
theorem ennrealPotentialEnergy_stepCrack_eq_top_dim1
    {δ κ p α a : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hp : 2 ≤ p)
    (hαp : 1 ≤ α * p) (ha : 0 < a) :
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-1) 1}
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ if 0 < x 0 then EuclideanSpace.single 0 a else 0
    ennrealPotentialEnergy
      (fun ξ η ↦ ENNReal.ofReal (singularPowerPotential κ p α 0 ξ η)) Ω₀ δ u = ⊤ := by
  intro Ω₀ u
  let emb : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hemb_apply : ∀ t : ℝ, (emb t) 0 = t := fun _ ↦ rfl
  have hmp : MeasurePreserving emb volume volume :=
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _).trans (PiLp.volume_preserving_toLp (Fin 1))
  let L : ℝ := min (1 / 4) (δ / 2)
  have hL : 0 < L := lt_min (by positivity) (half_pos hδ)
  have hL_quarter : L ≤ 1 / 4 := min_le_left _ _
  have h2L_δ : 2 * L ≤ δ := by have hle : L ≤ δ / 2 := min_le_right _ _; linarith
  have hexp_pos : 0 < 1 + α * p := by linarith
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (κ * a ^ p / 2 ^ (1 + α * p))
  have hc₀_ne_zero : c₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (div_pos (mul_pos hκ (Real.rpow_pos_of_pos ha p)) (Real.rpow_pos_of_pos zero_lt_two _))
  have hsub_outer : emb '' Set.Ioo (-L) 0 ⊆ Ω₀ := by
    rintro _ ⟨s, hs, rfl⟩; change (emb s) 0 ∈ Set.Ioo (-1) 1; rw [hemb_apply]
    exact ⟨by linarith [hs.1, hL_quarter], by linarith [hs.2]⟩
  let Φe : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun ξ η ↦ ENNReal.ofReal (singularPowerPotential κ p α 0 ξ η)
  have hslice : ∀ s ∈ Set.Ioo (-L) 0,
      c₀ * ENNReal.ofReal ((-s) ^ (-(α * p))) ≤
        ∫⁻ x' in Ω₀ ∩ Metric.closedBall (emb s) δ, Φe (x' - emb s) (u x' - u (emb s)) := by
    intro s hs
    have hs_pos : 0 < -s := neg_pos.mpr hs.2
    have hsub_inner : emb '' Set.Ioo 0 (-s) ⊆ Ω₀ ∩ Metric.closedBall (emb s) δ := by
      rintro _ ⟨y, hy, rfl⟩; refine ⟨?_, Metric.mem_closedBall.mpr ?_⟩
      · change (emb y) 0 ∈ Set.Ioo (-1) 1; rw [hemb_apply]
        exact ⟨by linarith [hy.1], by linarith [hy.2, hs.1, hL_quarter]⟩
      · rw [dist_eq_norm, norm_fin1_eq_abs]; simp only [PiLp.sub_apply, hemb_apply]
        rw [abs_of_pos (by linarith [hy.1, hs.2])]; linarith [hy.2, hs.1, h2L_δ]
    have hpt_low : ∀ y ∈ Set.Ioo 0 (-s),
        ENNReal.ofReal (κ * a ^ p / (2 * (-s)) ^ (1 + α * p)) ≤
          Φe (emb y - emb s) (u (emb y) - u (emb s)) := fun y hy ↦ ENNReal.ofReal_le_ofReal <| by
      rw [singularPowerPotential_def, Pi.zero_apply, Pi.zero_apply, add_zero, Nat.cast_one]
      have huy : u (emb y) = EuclideanSpace.single 0 a := by simp [u, hemb_apply, hy.1]
      have hus : u (emb s) = 0 := by simp [u, hemb_apply, not_lt_of_ge hs.2.le]
      have hsingle : (EuclideanSpace.single (0 : Fin 1) a) 0 = a := by simp [EuclideanSpace.single]
      have hξ_norm : ‖emb y - emb s‖ = y - s := by
        rw [norm_fin1_eq_abs]; simp only [PiLp.sub_apply, hemb_apply]
        exact abs_of_pos (by linarith [hy.1, hs.2])
      have hdef_norm : ‖(emb y - emb s) + (u (emb y) - u (emb s))‖ = y - s + a := by
        rw [huy, hus, sub_zero, norm_fin1_eq_abs]
        simp only [PiLp.add_apply, PiLp.sub_apply, hemb_apply, hsingle]
        exact abs_of_pos (by linarith [hy.1, hs.2, ha])
      rw [hξ_norm, hdef_norm, mul_div_assoc']
      exact div_le_div₀ (mul_pos hκ (Real.rpow_pos_of_pos (by linarith [hy.1, hs.2, ha]) p)).le
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha.le (by linarith [hy.1, hs.2]) (by linarith)) hκ.le)
        (Real.rpow_pos_of_pos (by linarith [hy.1, hs.2]) _)
        (Real.rpow_le_rpow (by linarith [hy.1, hs.2]) (by linarith [hy.2]) hexp_pos.le)
    have halg : ENNReal.ofReal (κ * a ^ p / (2 * (-s)) ^ (1 + α * p)) * volume (Set.Ioo 0 (-s)) =
        c₀ * ENNReal.ofReal ((-s) ^ (-(α * p))) := by
      have h2s_nn : 0 ≤ 2 * (-s) := by linarith
      rw [Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg ha.le p))
          (Real.rpow_nonneg h2s_nn _)),
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg ha.le p))
          (Real.rpow_nonneg zero_le_two _))]
      congr 1; rw [Real.mul_rpow zero_le_two hs_pos.le]
      have ht_div : (-s) / (-s) ^ (1 + α * p) = (-s) ^ (-(α * p)) := by
        have h1 : (-s) ^ (1 : ℝ) / (-s) ^ (1 + α * p) = (-s) ^ (-(α * p)) := by
          rw [← Real.rpow_sub hs_pos, show 1 - (1 + α * p) = -(α * p) from by ring]
        rwa [Real.rpow_one] at h1
      calc κ * a ^ p / (2 ^ (1 + α * p) * (-s) ^ (1 + α * p)) * (-s)
        _ = (κ * a ^ p / 2 ^ (1 + α * p)) * ((-s) / (-s) ^ (1 + α * p)) := by ring
        _ = (κ * a ^ p / 2 ^ (1 + α * p)) * (-s) ^ (-(α * p)) := by rw [ht_div]
    exact (halg.symm.trans (setLIntegral_const _ _).symm).trans_le <|
      (setLIntegral_mono' measurableSet_Ioo hpt_low).trans <|
      (hmp.setLIntegral_comp_emb emb.measurableEmbedding
        (fun x' ↦ Φe (x' - emb s) (u x' - u (emb s))) (Set.Ioo 0 (-s))).trans_le
      (lintegral_mono_set hsub_inner)
  rw [ennrealPotentialEnergy_def]
  have htop_eq : (⊤ : ℝ≥0∞) = ∫⁻ s in Set.Ioo (-L) 0, c₀ * ENNReal.ofReal ((-s) ^ (-(α * p))) := by
    rw [lintegral_const_mul c₀ ((measurable_neg.pow_const _).ennreal_ofReal),
      lintegral_neg_rpow_eq_top hL hL_quarter hαp, ENNReal.mul_top hc₀_ne_zero]
  exact top_unique <| htop_eq.trans_le <| (setLIntegral_mono' measurableSet_Ioo hslice).trans <|
    (hmp.setLIntegral_comp_emb emb.measurableEmbedding
      (fun x ↦ ∫⁻ x' in Ω₀ ∩ Metric.closedBall x δ, Φe (x' - x) (u x' - u x))
      (Set.Ioo (-L) 0)).trans_le (lintegral_mono_set hsub_outer)

end Impenetrability

/-! ### 3. Regularized Bond Damage and Nonlinear Fracture Escalation -/

section FractureAndDamage

/-- Piecewise-linear bond-damage cutoff $\Theta_\varepsilon(r)$, equal to $1$ for $r \le 0$,
$1 - r / \varepsilon$ for $0 < r < \varepsilon$, and $0$ for $r \ge \varepsilon$ ($\varepsilon >
0$). -/
noncomputable def thetaEps (ε r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else if r < ε then 1 - r / ε else 0

theorem thetaEps_def (ε r : ℝ) :
    thetaEps ε r = if r ≤ 0 then 1 else if r < ε then 1 - r / ε else 0 := by rfl

/-- On $(-\infty, 0]$, the cutoff `thetaEps ε r` equals $1$. -/
theorem thetaEps_of_nonpos (ε : ℝ) {r : ℝ} (hr : r ≤ 0) :
    thetaEps ε r = 1 := by simp [thetaEps_def, hr]

/-- On $(0, \varepsilon)$, the cutoff `thetaEps ε r` equals $1 - r / \varepsilon$. -/
theorem thetaEps_of_mem_Ioo {ε r : ℝ} (hr : r ∈ Set.Ioo 0 ε) :
    thetaEps ε r = 1 - r / ε := by
  rw [thetaEps_def]; split_ifs with h1 h2 <;> first | rfl | linarith [hr.1, hr.2]

/-- On $[\varepsilon, \infty)$ for $\varepsilon > 0$, the cutoff `thetaEps ε r` vanishes. -/
theorem thetaEps_of_ge {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    thetaEps ε r = 0 := by
  rw [thetaEps_def]; split_ifs with h1 h2 <;> first | rfl | linarith

/-- Clamp representation `thetaEps ε r = max 0 (min 1 (1 - r / ε))` for every `ε > 0` and `r : ℝ`.
-/
theorem thetaEps_eq_max_min {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    thetaEps ε r = max 0 (min 1 (1 - r / ε)) := by
  rw [thetaEps_def]; split_ifs with h1 h2
  · have hdiv : r / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hε.le
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have hdiv_pos : 0 < r / ε := div_pos (lt_of_not_ge h1) hε
    have hdiv_lt : r / ε < 1 := (div_lt_one hε).mpr h2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · have hdiv_ge : 1 ≤ r / ε := (one_le_div hε).mpr (le_of_not_gt h2)
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Nonnegativity `0 ≤ thetaEps ε r` for all `ε, r : ℝ`. -/
theorem thetaEps_nonneg (ε r : ℝ) : 0 ≤ thetaEps ε r := by
  rw [thetaEps_def]; split_ifs with h1 h2
  · exact zero_le_one
  · have hr : 0 < r := lt_of_not_ge h1
    linarith [(div_lt_one (hr.trans h2)).mpr h2]
  · exact le_rfl

/-- Unit upper bound `thetaEps ε r ≤ 1` for all `ε, r : ℝ`. -/
theorem thetaEps_le_one (ε r : ℝ) : thetaEps ε r ≤ 1 := by
  rw [thetaEps_def]; split_ifs with h1 h2
  · exact le_rfl
  · have hr : 0 < r := lt_of_not_ge h1
    linarith [div_pos hr (hr.trans h2)]
  · exact zero_le_one

/-- For `ε > 0`, `thetaEps ε` is antitone on `ℝ`. -/
theorem antitone_thetaEps {ε : ℝ} (hε : 0 < ε) : Antitone (thetaEps ε) := by
  intro r₁ r₂ hr; rw [thetaEps_eq_max_min hε r₁, thetaEps_eq_max_min hε r₂]
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith [div_le_div_of_nonneg_right hr hε.le]))

/-- For `ε > 0`, `thetaEps ε` is globally Lipschitz with Lipschitz constant `|ε⁻¹|`. -/
theorem lipschitzWith_thetaEps {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.nnabs ε⁻¹) (thetaEps ε) := by
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rw [Real.coe_nnabs, thetaEps_eq_max_min hε r₁, thetaEps_eq_max_min hε r₂, Real.dist_eq,
    Real.dist_eq]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ abs_le.mpr <| by
    have h1 : max 0 b ≤ max 0 a + |a - b| := max_le
      (by linarith [le_max_left 0 a, abs_nonneg (a - b)])
      (by linarith [le_max_right 0 a, neg_abs_le (a - b)])
    have h2 : max 0 a ≤ max 0 b + |a - b| := max_le
      (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
      (by linarith [le_max_right 0 b, le_abs_self (a - b)])
    exact ⟨by linarith, by linarith⟩
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ abs_le.mpr <| by
    have h1 : min 1 b - |a - b| ≤ min 1 a := le_min
      (by linarith [min_le_left 1 b, abs_nonneg (a - b)])
      (by linarith [min_le_right 1 b, neg_abs_le (a - b)])
    have h2 : min 1 a - |a - b| ≤ min 1 b := le_min
      (by linarith [min_le_left 1 a, abs_nonneg (a - b)])
      (by linarith [min_le_right 1 a, le_abs_self (a - b)])
    exact ⟨by linarith, by linarith⟩
  exact ((hmax _ _).trans (hmin _ _)).trans_eq <| by
    rw [show (1 - r₁ / ε) - (1 - r₂ / ε) = -(ε⁻¹ * (r₁ - r₂)) from by ring, abs_neg, abs_mul]

/-- Continuity of `thetaEps ε` on `ℝ` for every `ε > 0`. -/
theorem continuous_thetaEps {ε : ℝ} (hε : 0 < ε) : Continuous (thetaEps ε) :=
  (lipschitzWith_thetaEps hε).continuous

/-- Emmrich–Puhst regularized history-dependent bond-damage weight
$\mu_\varepsilon(s_{\mathrm{hist}}, s_0, t) =
  \Theta_\varepsilon\!\left(\int_0^t \max(0, s_{\mathrm{hist}}(\tau) - s_0)\,d\tau\right)$. -/
noncomputable def regularizedDamage (ε : ℝ) (sHist : ℝ → ℝ) (s₀ t : ℝ) : ℝ :=
  thetaEps ε (∫ τ in (0 : ℝ)..t, max 0 (sHist τ - s₀))

theorem regularizedDamage_def (ε : ℝ) (sHist : ℝ → ℝ) (s₀ t : ℝ) :
    regularizedDamage ε sHist s₀ t =
      thetaEps ε (∫ τ in (0 : ℝ)..t, max 0 (sHist τ - s₀)) := by rfl

@[simp, grind =]
theorem regularizedDamage_zero (ε : ℝ) (sHist : ℝ → ℝ) (s₀ : ℝ) :
    regularizedDamage ε sHist s₀ 0 = 1 := by
  rw [regularizedDamage_def, intervalIntegral.integral_same]; exact thetaEps_of_nonpos ε le_rfl

/-- Nonnegativity `0 ≤ regularizedDamage ε sHist s₀ t`. -/
theorem regularizedDamage_nonneg (ε : ℝ) (sHist : ℝ → ℝ) (s₀ t : ℝ) :
    0 ≤ regularizedDamage ε sHist s₀ t := thetaEps_nonneg _ _

/-- Unit upper bound `regularizedDamage ε sHist s₀ t ≤ 1`. -/
theorem regularizedDamage_le_one (ε : ℝ) (sHist : ℝ → ℝ) (s₀ t : ℝ) :
    regularizedDamage ε sHist s₀ t ≤ 1 := thetaEps_le_one _ _

/-- Irreversibility (time-monotonicity) of `regularizedDamage`: for `ε > 0` and `0 ≤ t₁ ≤ t₂`, if
`τ ↦ max 0 (sHist τ - s₀)` is interval-integrable on `[0, t₂]`, then
`regularizedDamage ε sHist s₀ t₂ ≤ regularizedDamage ε sHist s₀ t₁`. -/
theorem regularizedDamage_antitone_time {ε : ℝ} (hε : 0 < ε) {sHist : ℝ → ℝ} {s₀ t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hint : IntervalIntegrable (fun τ ↦ max 0 (sHist τ - s₀)) volume 0 t₂) :
    regularizedDamage ε sHist s₀ t₂ ≤ regularizedDamage ε sHist s₀ t₁ := by
  rw [regularizedDamage_def, regularizedDamage_def]
  apply antitone_thetaEps hε
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hint01 : IntervalIntegrable (fun τ ↦ max 0 (sHist τ - s₀)) volume 0 t₁ :=
    hint.mono_set <| by
      rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le ht₂]; exact Set.Icc_subset_Icc_right ht₁₂
  have hint12 : IntervalIntegrable (fun τ ↦ max 0 (sHist τ - s₀)) volume t₁ t₂ :=
    hint.mono_set <| by
      rw [Set.uIcc_of_le ht₁₂, Set.uIcc_of_le ht₂]; exact Set.Icc_subset_Icc_left ht₁
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have hnn : 0 ≤ ∫ τ in t₁..t₂, max 0 (sHist τ - s₀) :=
    intervalIntegral.integral_nonneg ht₁₂ fun τ _ ↦ le_max_left 0 _
  linarith

/-- Irreversibility of `regularizedDamage` for any stretch history `sHist` continuous on
`[0, t₂]`. -/
theorem regularizedDamage_antitone_time_of_continuousOn {ε : ℝ} (hε : 0 < ε) {sHist : ℝ → ℝ}
    {s₀ t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hcont : ContinuousOn sHist (Set.Icc 0 t₂)) :
    regularizedDamage ε sHist s₀ t₂ ≤ regularizedDamage ε sHist s₀ t₁ :=
  regularizedDamage_antitone_time hε ht₁ ht₁₂
    ((continuousOn_const.sup (hcont.sub continuousOn_const)).intervalIntegrable_of_Icc
      (ht₁.trans ht₁₂))

/-- When the bond stretch history satisfies `sHist τ ≤ s₀` throughout `[0, t]` (`0 ≤ t`),
`regularizedDamage ε sHist s₀ t` equals `1` for every `ε : ℝ`. -/
theorem regularizedDamage_eq_one_of_forall_le (ε : ℝ) {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (ht : 0 ≤ t) (hs : ∀ τ ∈ Set.Icc 0 t, sHist τ ≤ s₀) :
    regularizedDamage ε sHist s₀ t = 1 := by
  rw [regularizedDamage_def]
  have hint0 : (∫ τ in (0 : ℝ)..t, max 0 (sHist τ - s₀)) = 0 := by
    refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ht] at hτ; exact max_eq_left (sub_nonpos.mpr (hs τ hτ))
  rw [hint0]; exact thetaEps_of_nonpos ε le_rfl

/-- Sub-threshold limit (`ε → 0⁺`): if `sHist τ ≤ s₀` on `[0, t]` (`0 ≤ t`), then
`regularizedDamage ε sHist s₀ t → 1` as `ε → 0⁺`. -/
theorem tendsto_regularizedDamage_nhdsWithin_eq_one {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (ht : 0 ≤ t) (hs : ∀ τ ∈ Set.Icc 0 t, sHist τ ≤ s₀) :
    Tendsto (fun ε ↦ regularizedDamage ε sHist s₀ t) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [regularizedDamage_eq_one_of_forall_le _ ht hs]; exact tendsto_const_nhds

/-- Exact sub-threshold convergence to `pmbDamage`: if `sHist τ < s₀` on `[0, t]` (`0 ≤ t`), then
`regularizedDamage ε sHist s₀ t → pmbDamage sHist s₀ t` as `ε → 0⁺`. -/
theorem tendsto_regularizedDamage_pmbDamage_of_forall_lt {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (ht : 0 ≤ t) (hs : ∀ τ ∈ Set.Icc 0 t, sHist τ < s₀) :
    Tendsto (fun ε ↦ regularizedDamage ε sHist s₀ t) (𝓝[>] 0) (𝓝 (pmbDamage sHist s₀ t)) := by
  rw [pmbDamage_of_forall_lt hs]
  exact tendsto_regularizedDamage_nhdsWithin_eq_one ht fun τ hτ ↦ (hs τ hτ).le

private lemma integral_excess_pos_of_exists_gt {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (ht : 0 < t) (hcont : ContinuousOn sHist (Set.Icc 0 t))
    (hex : ∃ τ ∈ Set.Icc 0 t, s₀ < sHist τ) :
    0 < ∫ τ in (0 : ℝ)..t, max 0 (sHist τ - s₀) := by
  rcases hex with ⟨τ₀, hτ₀, hgt⟩
  let g : ℝ → ℝ := fun τ ↦ max 0 (sHist τ - s₀)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    continuousOn_const.sup (hcont.sub continuousOn_const)
  let m : ℝ := g τ₀ / 2
  have hm_pos : 0 < m := half_pos (lt_max_of_lt_right (sub_pos.mpr hgt))
  rcases Metric.continuousWithinAt_iff.mp (hg_cont τ₀ hτ₀) m hm_pos with ⟨r, hr_pos, hr⟩
  let a : ℝ := max 0 (τ₀ - r / 2); let b : ℝ := min t (τ₀ + r / 2)
  have ha0 : 0 ≤ a := le_max_left _ _; have hbt : b ≤ t := min_le_left _ _
  have hab : a < b := max_lt (lt_min ht (by linarith [hτ₀.1, hr_pos]))
    (lt_min (by linarith [hτ₀.2, hr_pos]) (by linarith [hr_pos]))
  have hsub_ab : ∀ τ ∈ Set.Icc a b, m ≤ g τ := fun τ hτ ↦ by
    have hdist : dist τ τ₀ < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1, le_max_right 0 (τ₀ - r / 2)],
        by linarith [hτ.2, min_le_right t (τ₀ + r / 2)]⟩
    have hclose := hr ⟨ha0.trans hτ.1, hτ.2.trans hbt⟩ hdist
    rw [Real.dist_eq, abs_lt] at hclose; dsimp only [m] at *; linarith [hclose.1]
  have hint_all : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable_of_Icc ht.le
  have hint0a : IntervalIntegrable g volume 0 a := hint_all.mono_set <| by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le ht.le]; exact Set.Icc_subset_Icc_right (hab.le.trans hbt)
  have hintab : IntervalIntegrable g volume a b := hint_all.mono_set <| by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le ht.le]; exact Set.Icc_subset_Icc ha0 hbt
  have hintbt : IntervalIntegrable g volume b t := hint_all.mono_set <| by
    rw [Set.uIcc_of_le hbt, Set.uIcc_of_le ht.le]; exact Set.Icc_subset_Icc_left (ha0.trans hab.le)
  have hsplit : (∫ τ in (0 : ℝ)..t, g τ) =
      (∫ τ in (0 : ℝ)..a, g τ) + (∫ τ in a..b, g τ) + (∫ τ in b..t, g τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintbt,
      ← intervalIntegral.integral_add_adjacent_intervals hint0a hintab]
  have h0a_nn : 0 ≤ ∫ τ in (0 : ℝ)..a, g τ :=
    intervalIntegral.integral_nonneg ha0 fun τ _ ↦ le_max_left 0 _
  have hbt_nn : 0 ≤ ∫ τ in b..t, g τ :=
    intervalIntegral.integral_nonneg hbt fun τ _ ↦ le_max_left 0 _
  have hab_pos : 0 < ∫ τ in a..b, g τ :=
    (mul_pos (sub_pos.mpr hab) hm_pos).trans_le <|
      (by simp [smul_eq_mul] : (b - a) * m = ∫ _ in a..b, m).trans_le <|
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hintab hsub_ab
  change 0 < ∫ τ in (0 : ℝ)..t, g τ; linarith

/-- Super-threshold convergence (`ε → 0⁺`) to `pmbDamage`: if `0 < t`, `sHist` is continuous on
`[0, t]`, and `sHist` strictly exceeds `s₀` at some time in `[0, t]`, then
`regularizedDamage ε sHist s₀ t` vanishes for all sufficiently small `ε > 0` and converges to
`pmbDamage sHist s₀ t = 0` as `ε → 0⁺`. -/
theorem tendsto_regularizedDamage_pmbDamage_of_exists_gt {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (ht : 0 < t) (hcont : ContinuousOn sHist (Set.Icc 0 t))
    (hex : ∃ τ ∈ Set.Icc 0 t, s₀ < sHist τ) :
    (∀ᶠ ε in 𝓝[>] 0, regularizedDamage ε sHist s₀ t = 0) ∧
      Tendsto (fun ε ↦ regularizedDamage ε sHist s₀ t) (𝓝[>] 0) (𝓝 (pmbDamage sHist s₀ t)) := by
  have hI : 0 < ∫ τ in (0 : ℝ)..t, max 0 (sHist τ - s₀) :=
    integral_excess_pos_of_exists_gt ht hcont hex
  have hev : ∀ᶠ ε in 𝓝[>] 0, regularizedDamage ε sHist s₀ t = 0 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hI)] with ε hε
    rw [regularizedDamage_def]; exact thetaEps_of_ge hε.1 hε.2.le
  rcases hex with ⟨τ₀, hτ₀, hgt⟩; refine ⟨hev, ?_⟩
  rw [pmbDamage_of_exists_ge ⟨τ₀, hτ₀, hgt.le⟩]
  exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ hε.symm)

/-- For the prototype micro-elastic brittle kernel `pmbKernel`, the force-to-deformed-length ratio
`‖pmbKernel c δ μ ξ η‖ / ‖ξ + η‖` under bond extension (`0 < ‖ξ‖ ≤ ‖ξ + η‖`) is uniformly bounded by
`|c ξ δ| * |μ| / ‖ξ‖` (and equals `0` after breakage `μ = 0`). -/
theorem norm_pmbKernel_div_le {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ μ : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (hext : ‖ξ‖ ≤ ‖ξ + η‖) :
    ‖pmbKernel c δ μ ξ η‖ / ‖ξ + η‖ ≤ |c ξ δ| * |μ| / ‖ξ‖ ∧
      pmbKernel c δ 0 ξ η = 0 := by
  refine ⟨?_, pmbKernel_zero_damage c δ ξ η⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hdef_pos : 0 < ‖ξ + η‖ := hξ_pos.trans_le hext
  rw [pmbKernel_def, norm_smul, norm_deformedBondDir (norm_ne_zero_iff.mp hdef_pos.ne'), mul_one,
    Real.norm_eq_abs, abs_mul, abs_mul, bondStretch_def, abs_div, abs_norm,
    abs_of_nonneg (sub_nonneg.mpr hext),
    show |c ξ δ| * ((‖ξ + η‖ - ‖ξ‖) / ‖ξ‖) * |μ| / ‖ξ + η‖ =
      (|c ξ δ| * |μ| / ‖ξ‖) * ((‖ξ + η‖ - ‖ξ‖) / ‖ξ + η‖) from by ring]
  exact (mul_le_mul_of_nonneg_left ((div_le_one hdef_pos).mpr (sub_le_self _ hξ_pos.le))
    (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hξ_pos.le)).trans_eq (mul_one _)

/-- Exact Euclidean norm of the unperturbed nonlinear power-law kernel `singularPowerKernel κ p α 0`
for `0 ≤ κ`, `2 < p`, and `ξ ≠ 0`:
`‖singularPowerKernel κ p α 0 ξ η‖ = κ * p * (‖ξ + η‖ ^ (p - 1) / ‖ξ‖ ^ (n + α * p))`. -/
theorem norm_singularPowerKernel_zero_perturbation {n : ℕ}
    {κ p : ℝ} (hκ : 0 ≤ κ) (hp : 2 < p) (α : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (η : EuclideanSpace ℝ (Fin n)) :
    ‖singularPowerKernel κ p α 0 ξ η‖ =
      κ * p * (‖ξ + η‖ ^ (p - 1) / ‖ξ‖ ^ ((n : ℝ) + α * p)) := by
  rw [singularPowerKernel_def, Pi.zero_apply, Pi.zero_apply, add_zero]
  by_cases h0 : ξ + η = 0
  · rw [h0, smul_zero, norm_zero, Real.zero_rpow (by linarith), zero_div, mul_zero]
  · have hr_pos : 0 < ‖ξ + η‖ := norm_pos_iff.mpr h0
    have hcoeff_nn : 0 ≤ κ * p * (‖ξ + η‖ ^ (p - 2) / ‖ξ‖ ^ ((n : ℝ) + α * p)) :=
      mul_nonneg (mul_nonneg hκ (by linarith))
        (div_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg (norm_pos_iff.mpr hξ).le _))
    have h1 : ‖ξ + η‖ ^ (p - 2) * ‖ξ + η‖ ^ (1 : ℝ) = ‖ξ + η‖ ^ (p - 1) := by
      rw [← Real.rpow_add hr_pos, show p - 2 + 1 = p - 1 from by ring]
    rw [Real.rpow_one] at h1
    rw [norm_smul, Real.norm_of_nonneg hcoeff_nn,
      show κ * p * (‖ξ + η‖ ^ (p - 2) / ‖ξ‖ ^ ((n : ℝ) + α * p)) * ‖ξ + η‖ =
        κ * p * ((‖ξ + η‖ ^ (p - 2) * ‖ξ + η‖) / ‖ξ‖ ^ ((n : ℝ) + α * p)) from by ring, h1]

/-- Superlinear force-to-length escalation for `singularPowerKernel κ p α 0`: when `0 < κ`, `2 < p`,
and `ξ ≠ 0`, the effective secant stiffness `‖singularPowerKernel κ p α 0 ξ η‖ / ‖ξ + η‖` diverges
to `+∞` as `‖ξ + η‖ → +∞`, in sharp contrast to `norm_pmbKernel_div_le`. -/
theorem tendsto_norm_singularPowerKernel_div_atTop {n : ℕ}
    {κ p : ℝ} (hκ : 0 < κ) (hp : 2 < p) (α : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    Tendsto (fun η : EuclideanSpace ℝ (Fin n) ↦ ‖singularPowerKernel κ p α 0 ξ η‖ / ‖ξ + η‖)
      (Filter.comap (fun η : EuclideanSpace ℝ (Fin n) ↦ ‖ξ + η‖) Filter.atTop) Filter.atTop := by
  let C : ℝ := κ * p / ‖ξ‖ ^ ((n : ℝ) + α * p)
  have hC : 0 < C := div_pos (mul_pos hκ (by linarith))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) _)
  refine ((Filter.Tendsto.const_mul_atTop hC
    (tendsto_rpow_atTop (y := p - 2) (by linarith))).comp tendsto_comap).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with η hη
  change 0 < ‖ξ + η‖ at hη
  rw [norm_singularPowerKernel_zero_perturbation hκ.le hp α hξ η]
  have h1 : ‖ξ + η‖ ^ (p - 1) / ‖ξ + η‖ ^ (1 : ℝ) = ‖ξ + η‖ ^ (p - 2) := by
    rw [← Real.rpow_sub hη, show p - 1 - 1 = p - 2 from by ring]
  rw [Real.rpow_one] at h1
  dsimp only [Function.comp_apply, C]; rw [← h1]; ring

end FractureAndDamage

end Papers.arxiv_2207_06194

end
